import ThirdIntersection.LargePrimeProjection

namespace ThirdIntersection.EkedahlBhargavaCompleteSieve

open ThirdIntersection.LargePrimeGeometricSieve
open ThirdIntersection.LargePrimeProjection

/-- Non-vanishing leading-coefficient degree bound mod `p` for `MultiPoly m`. -/
def HasDegBoundModP (p : Nat) : {m : Nat} → Nat → MultiPoly m → Prop
  | 0, _, c => ¬ ((p : Int) ∣ c)
  | m + 1, D, f =>
    ∃ (r : Nat), f.length = r + 1 ∧ r ≤ D ∧ HasDegBoundModP p (D - r) (multiLead f)

/-- Iterated leading scalar coefficient `multiLead^m R : Int`. -/
def iteratedLead : {m : Nat} → MultiPoly m → Int
  | 0, c => c
  | _ + 1, f => iteratedLead (multiLead f)

/-- If `HasDegBound D R` and `¬ ((p : Int) ∣ iteratedLead R)`, then `HasDegBoundModP p D R`. -/
theorem hasDegBoundModP_of_hasDegBound {p : Nat} :
    ∀ {m D : Nat} (R : MultiPoly m),
      HasDegBound D R → ¬ ((p : Int) ∣ iteratedLead R) → HasDegBoundModP p D R
  | 0, _, _, _, hnd => hnd
  | _ + 1, D, f, ⟨r, hlen, hrD, hlead⟩, hnd =>
    ⟨r, hlen, hrD, hasDegBoundModP_of_hasDegBound (multiLead f) hlead hnd⟩

theorem iteratedLead_ne_zero :
    ∀ {m D : Nat} (R : MultiPoly m), HasDegBound D R → iteratedLead R ≠ 0
  | 0, _, _, h => h
  | _ + 1, _, f, ⟨_, _, _, hlead⟩ => iteratedLead_ne_zero (multiLead f) hlead

theorem schwartz_zippel_mod_prime (p m D : Nat) (R : MultiPoly m)
    (hp : IsPrime p) (hdeg : HasDegBoundModP p D R) :
    ((boxPoints m p).filter (fun r' => decide ((p : Int) ∣ evalMulti R r'))).length ≤ D * p ^ (m - 1) := by
  induction m generalizing D with
  | zero =>
    have hnd : ¬ ((p : Int) ∣ evalMulti (m := 0) R []) := hdeg
    simp [boxPoints, hnd]
  | succ m' ih =>
    rcases hdeg with ⟨r, hlen, hrD, hlead_deg⟩
    rw [filter_boxPoints_succ_eq_sum_fibers]
    have hfib : ∀ r' ∈ boxPoints m' p,
        ((List.range p).filter (fun x : Nat => decide ((p : Int) ∣ evalMulti R ((x : Int) :: r')))).length ≤
          (if (p : Int) ∣ evalMulti (multiLead R) r' then p else r) := by
      intro r' _
      by_cases hdvd : (p : Int) ∣ evalMulti (multiLead R) r'
      · simp only [hdvd, ite_true]
        have hle := List.length_filter_le (fun x : Nat => decide ((p : Int) ∣ evalMulti R ((x : Int) :: r'))) (List.range p)
        simpa [List.length_range] using hle
      · simp only [hdvd, ite_false]
        have hspec_len : (specializeOuter R r').length = r + 1 := by
          unfold specializeOuter; rw [List.length_map, hlen]
        have hspec_lead : ¬ ((p : Int) ∣ leadCoeff (specializeOuter R r')) := by
          rw [leadCoeff_specializeOuter R r' (by intro h; simp [h] at hlen)]; exact hdvd
        exact lagrange_roots_mod_prime_le_deg r p (specializeOuter R r') hp hspec_len hspec_lead
    have hsum1 := sum_map_le_sum_map (boxPoints m' p) _ _ hfib
    have hsplit_sum : ∀ (ys : List (List Int)),
        (ys.map (fun r' => if (p : Int) ∣ evalMulti (multiLead R) r' then p else r)).sum ≤
          p * (ys.filter (fun r' => decide ((p : Int) ∣ evalMulti (multiLead R) r'))).length + r * ys.length := by
      intro ys; induction ys with
      | nil => simp
      | cons y yr ihy =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
        by_cases hdvd : (p : Int) ∣ evalMulti (multiLead R) y
        · simp only [hdvd, ite_true, decide_true, List.length_cons]; grind
        · simp only [hdvd, ite_false]; grind
    have hsum2 := hsplit_sum (boxPoints m' p)
    have hih := ih (D - r) (multiLead R) hlead_deg
    rw [boxPoints_length] at hsum2
    cases m' with
    | zero =>
      have h0 : ((boxPoints 0 p).filter (fun r' => decide ((p : Int) ∣ evalMulti (multiLead R) r'))).length = 0 := by
        have hnd : ¬ ((p : Int) ∣ evalMulti (m := 0) (multiLead R) []) := hlead_deg
        simp [boxPoints, hnd]
      rw [h0] at hsum2
      simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_zero, Nat.zero_add, Nat.mul_one] at hsum2 ⊢
      exact Nat.le_trans hsum1 (Nat.le_trans hsum2 hrD)
    | succ m'' =>
      simp only [Nat.add_sub_cancel] at hih ⊢
      have hpmul : p * ((boxPoints (m'' + 1) p).filter (fun r' => decide ((p : Int) ∣ evalMulti (multiLead R) r'))).length
                   ≤ p * ((D - r) * p ^ m'') := Nat.mul_le_mul_left p hih
      have hpow : p * p ^ m'' = p ^ (m'' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hcomb : p * ((D - r) * p ^ m'') + r * p ^ (m'' + 1) = D * p ^ (m'' + 1) := by
        calc p * ((D - r) * p ^ m'') + r * p ^ (m'' + 1)
            = (D - r) * (p * p ^ m'') + r * p ^ (m'' + 1) := by grind
          _ = (D - r) * p ^ (m'' + 1) + r * p ^ (m'' + 1) := by rw [hpow]
          _ = ((D - r) + r) * p ^ (m'' + 1) := by rw [← Nat.add_mul]
          _ = D * p ^ (m'' + 1) := by congr 1; omega
      exact Nat.le_trans hsum1 (Nat.le_trans hsum2 (by omega))

/-- Reduce every nonnegative integer coordinate modulo `p`. -/
def vecModPrime (p : Nat) (xs : List Int) : List Int :=
  xs.map (fun z => ((z.toNat % p : Nat) : Int))

/-- Helper: univariate polynomial evaluation congruence when both coefficients and input are congruent mod `p`. -/
theorem evalPoly_congr_mod_prime (p : Nat) (f g : IntPoly) (x y : Int)
    (hlen : f.length = g.length)
    (hfg : ∀ i, i < f.length → (p : Int) ∣ coeffR f i - coeffR g i)
    (hxy : (p : Int) ∣ x - y) :
    (p : Int) ∣ evalPoly f x - evalPoly g y := by
  induction f generalizing g with
  | nil =>
    cases g with
    | nil => simp [evalPoly]
    | cons _ _ => simp at hlen
  | cons c cs ih =>
    cases g with
    | nil => simp at hlen
    | cons d ds =>
      have hlen' : cs.length = ds.length := by simp at hlen; omega
      have hc : (p : Int) ∣ c - d := hfg 0 (by simp)
      have htail : (p : Int) ∣ evalPoly cs x - evalPoly ds y :=
        ih ds hlen' (fun i hi => hfg (i + 1) (by simp; omega))

      rcases hc with ⟨k1, hk1⟩
      rcases hxy with ⟨k2, hk2⟩
      rcases htail with ⟨k3, hk3⟩
      refine ⟨k1 + k2 * evalPoly cs x + y * k3, ?_⟩
      simp only [evalPoly]
      have h1 : (c + x * evalPoly cs x) - (d + y * evalPoly ds y) =
                (c - d) + (x - y) * evalPoly cs x + y * (evalPoly cs x - evalPoly ds y) := by grind
      rw [h1, hk1, hk2, hk3]; grind

/-- Coordinate-wise congruence mod `p` for nonnegative vectors in `boxPoints m L` vs `vecModPrime p`. -/
theorem evalMulti_vecModPrime_dvd (p : Nat) :
    ∀ {m : Nat} (R : MultiPoly m) (xs : List Int),
      (∀ z ∈ xs, 0 ≤ z) → (p : Int) ∣ evalMulti R xs - evalMulti R (vecModPrime p xs)
  | 0, c, _, _ => by simp [evalMulti]
  | m + 1, f, [], _ => by simp [vecModPrime, evalMulti]
  | m + 1, f, x :: xr, hnn => by
    have hx0 : 0 ≤ x := hnn x (List.mem_cons_self ..)
    have hxr0 : ∀ z ∈ xr, 0 ≤ z := fun z hz => hnn z (List.mem_cons_of_mem x hz)
    have hxy : (p : Int) ∣ x - ((x.toNat % p : Nat) : Int) := by
      have hnat : p * (x.toNat / p) + x.toNat % p = x.toNat := Nat.div_add_mod x.toNat p
      refine ⟨(x.toNat / p : Nat), ?_⟩
      omega
    have hcoeff : ∀ (cs : List (MultiPoly m)) (i : Nat), i < cs.length →
        (p : Int) ∣ coeffR (cs.map (fun c => evalMulti c xr)) i -
                    coeffR (cs.map (fun c => evalMulti c (vecModPrime p xr))) i := by
      intro cs; induction cs with
      | nil => intro i hi; simp at hi
      | cons c rest ihc =>
        intro i hi
        cases i with
        | zero =>
          simp only [List.map_cons, coeffR]
          exact evalMulti_vecModPrime_dvd p c xr hxr0
        | succ i' =>
          simp only [List.map_cons, coeffR]
          exact ihc i' (by simp at hi; omega)
    simp only [vecModPrime, List.map_cons, evalMulti]
    exact evalPoly_congr_mod_prime p _ _ _ _ (by simp)
      (fun i hi => by rw [List.length_map] at hi; exact hcoeff f i hi) hxy

theorem evalMulti_vecModPrime_iff {m : Nat} (p : Nat) (R : MultiPoly m) (xs : List Int)
    (hnn : ∀ z ∈ xs, 0 ≤ z) :
    ((p : Int) ∣ evalMulti R xs) ↔ ((p : Int) ∣ evalMulti R (vecModPrime p xs)) := by
  have hd := evalMulti_vecModPrime_dvd p R xs hnn
  constructor
  · intro h1
    rcases h1 with ⟨k1, hk1⟩; rcases hd with ⟨k2, hk2⟩
    refine ⟨k1 - k2, ?_⟩; grind
  · intro h2
    rcases h2 with ⟨k1, hk1⟩; rcases hd with ⟨k2, hk2⟩
    refine ⟨k1 + k2, ?_⟩; grind

/-- Every point `xs ∈ boxPoints m L` has all coordinates nonnegative. -/
theorem boxPoints_nonneg (m L : Nat) : ∀ xs ∈ boxPoints m L, ∀ z ∈ xs, 0 ≤ z := by
  induction m with
  | zero =>
    intro xs hxs z hz; simp [boxPoints] at hxs; rw [hxs] at hz; simp at hz
  | succ m' ih =>
    intro xs hxs z hz
    simp only [boxPoints, List.mem_flatMap, List.mem_range, List.mem_map] at hxs
    rcases hxs with ⟨a, _, ⟨rest, hrest, rfl⟩⟩
    rcases List.mem_cons.mp hz with rfl | hz'
    · omega
    · exact ih rest hrest z hz'

/-- `vecModPrime p` maps `boxPoints m L` into `boxPoints m p` whenever `1 ≤ p`. -/
theorem vecModPrime_mem_boxPoints (m L p : Nat) (hp : 1 ≤ p) :
    ∀ xs ∈ boxPoints m L, vecModPrime p xs ∈ boxPoints m p := by
  induction m with
  | zero =>
    intro xs hxs; simp [boxPoints] at hxs ⊢; rw [hxs]; rfl
  | succ m' ih =>
    intro xs hxs
    simp only [boxPoints, List.mem_flatMap, List.mem_range, List.mem_map] at hxs ⊢
    rcases hxs with ⟨a, _, ⟨rest, hrest, rfl⟩⟩
    refine ⟨a % p, Nat.mod_lt a (by omega), ⟨vecModPrime p rest, ih rest hrest, ?_⟩⟩
    simp [vecModPrime]

theorem box_lift_single_residue_bound (m L p : Nat) (hp : 1 ≤ p) (r' : List Int) :
    ((boxPoints m L).filter (fun x' => vecModPrime p x' == r')).length ≤ (L / p + 1) ^ m := by
  induction m generalizing r' with
  | zero =>
    simp only [boxPoints, Nat.pow_zero, List.filter_cons, List.filter_nil]
    cases (vecModPrime p [] == r') <;> simp
  | succ m' ih =>
    rw [filter_boxPoints_succ_eq_sum_fibers]
    cases r' with
    | nil =>
      have h0 : ∀ x' ∈ boxPoints m' L,
          ((List.range L).filter (fun x : Nat => vecModPrime p ((x : Int) :: x') == [])).length = 0 := by
        intro x' _; simp [vecModPrime]
      have hsum := sum_map_le_sum_map (boxPoints m' L)
        (fun x' => ((List.range L).filter (fun x : Nat => vecModPrime p ((x : Int) :: x') == [])).length)
        (fun _ => 0) (fun x' hx' => by rw [h0 x' hx']; exact Nat.le_refl 0)
      have hz : ((boxPoints m' L).map (fun _ => 0)).sum = 0 := by
        induction (boxPoints m' L) with | nil => simp | cons _ _ ihl => simp [ihl]
      omega
    | cons r0 rr =>

      have hfib : ∀ x' ∈ boxPoints m' L,
          ((List.range L).filter (fun x : Nat => vecModPrime p ((x : Int) :: x') == r0 :: rr)).length ≤
            (if vecModPrime p x' == rr then L / p + 1 else 0) := by
        intro x' _
        by_cases hrr : (vecModPrime p x' == rr) = true
        · simp only [hrr, ite_true]
          by_cases hr0_nn : 0 ≤ r0
          · have hsub : ((List.range L).filter (fun x : Nat => vecModPrime p ((x : Int) :: x') == r0 :: rr)).length ≤
                        ((List.range L).filter (fun x : Nat => x % p == r0.toNat % p)).length := by
              have himp : ∀ x ∈ List.range L,
                  (vecModPrime p ((x : Int) :: x') == r0 :: rr) = true → (x % p == r0.toNat % p) = true := by
                intro x _ hx
                simp only [vecModPrime, List.map_cons, Int.toNat_natCast, beq_iff_eq, List.cons.injEq] at hx ⊢
                have hx0 : ((x % p : Nat) : Int) = r0 := hx.1
                have hnat : x % p = r0.toNat := by omega
                rw [← hnat, Nat.mod_mod]
              generalize List.range L = xs at himp ⊢
              induction xs with
              | nil => simp
              | cons a as iha =>
                have h1 := iha (fun y hy => himp y (List.mem_cons_of_mem a hy))
                simp only [List.filter_cons]
                cases ha : (vecModPrime p ((a : Int) :: x') == r0 :: rr)
                · cases (a % p == r0.toNat % p) <;> simp <;> omega
                · rw [himp a (List.mem_cons_self ..) ha]; simp; omega
            have hcnt := ThirdIntersection.CongruenceIntervals.congruence_interval_count_bound L p r0.toNat hp
            unfold ThirdIntersection.CongruenceIntervals.countModInRange at hcnt
            omega
          · have hempty : (List.range L).filter (fun x : Nat => vecModPrime p ((x : Int) :: x') == r0 :: rr) = [] := by
              rw [List.filter_eq_nil_iff]
              intro x _ hx
              simp only [vecModPrime, List.map_cons, Int.toNat_natCast, beq_iff_eq, List.cons.injEq] at hx
              omega
            rw [hempty]; simp
        · have hrrf : (vecModPrime p x' == rr) = false := Bool.eq_false_iff.mpr hrr
          simp only [hrrf, Bool.false_eq_true, ite_false]
          have hempty : (List.range L).filter (fun x : Nat => vecModPrime p ((x : Int) :: x') == r0 :: rr) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x _ hx
            simp only [vecModPrime, List.map_cons, beq_iff_eq, List.cons.injEq] at hx
            simp only [beq_iff_eq] at hrr
            exact hrr hx.2
          rw [hempty]; simp
      have hsum1 := sum_map_le_sum_map (boxPoints m' L) _ _ hfib
      have hsum_eq : ∀ (ys : List (List Int)),
          (ys.map (fun x' => if vecModPrime p x' == rr then L / p + 1 else 0)).sum =
            (ys.filter (fun x' => vecModPrime p x' == rr)).length * (L / p + 1) := by
        intro ys; induction ys with
        | nil => simp
        | cons y yr ihy =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons, ihy]
          cases (vecModPrime p y == rr) <;> simp <;> grind
      rw [hsum_eq] at hsum1
      have hih := ih rr
      have hmul := Nat.mul_le_mul_right (L / p + 1) hih
      rw [Nat.pow_succ]
      exact Nat.le_trans hsum1 hmul

theorem box_mod_prime_zero_locus_bound (p m D L : Nat) (R : MultiPoly m)
    (hp : IsPrime p) (hpL : p ≤ L) (hm : 1 ≤ m) (hdeg : HasDegBoundModP p D R) :
    p * ((boxPoints m L).filter (fun x' => decide ((p : Int) ∣ evalMulti R x'))).length ≤ D * 2 ^ m * L ^ m := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  let zeros := (boxPoints m p).filter (fun r' => decide ((p : Int) ∣ evalMulti R r'))
  have hcov : ∀ x' ∈ boxPoints m L, decide ((p : Int) ∣ evalMulti R x') = true → vecModPrime p x' ∈ zeros := by
    intro x' hx' htrue
    simp only [decide_eq_true_eq] at htrue
    dsimp only [zeros]
    rw [List.mem_filter]
    refine ⟨vecModPrime_mem_boxPoints m L p hp1 x' hx', ?_⟩
    simp only [decide_eq_true_eq]
    exact (evalMulti_vecModPrime_iff p R x' (boxPoints_nonneg m L x' hx')).mp htrue
  have hbuck := filter_length_le_sum_buckets (boxPoints m L) zeros (vecModPrime p)
    (fun x' => decide ((p : Int) ∣ evalMulti R x')) hcov
  have hle_b : ∀ b ∈ zeros.map (fun r' => ((boxPoints m L).filter (fun x' => @BEq.beq (List Int) instBEqOfDecidableEq (vecModPrime p x') r')).length),
      b ≤ (L / p + 1) ^ m := by
    intro b hb
    rw [List.mem_map] at hb
    rcases hb with ⟨r', _, rfl⟩
    have heq : (boxPoints m L).filter (fun x' => @BEq.beq (List Int) instBEqOfDecidableEq (vecModPrime p x') r') =
               (boxPoints m L).filter (fun x' => vecModPrime p x' == r') := by
      congr 1; funext x'
      by_cases h : vecModPrime p x' = r'
      · simp [h]
      · have h1 : (vecModPrime p x' == r') = false := beq_eq_false_iff_ne.mpr h
        rw [h1]
        exact decide_eq_false h
    rw [heq]
    exact box_lift_single_residue_bound m L p hp1 r'
  have hsum := foldl_add_le_mul _ ((L / p + 1) ^ m) hle_b
  rw [List.length_map] at hsum
  have hsz := schwartz_zippel_mod_prime p m D R hp hdeg
  have hcnt_le : ((boxPoints m L).filter (fun x' => decide ((p : Int) ∣ evalMulti R x'))).length ≤
                 D * p ^ (m - 1) * (L / p + 1) ^ m :=
    Nat.le_trans (Nat.le_trans hbuck hsum) (Nat.mul_le_mul_right _ hsz)
  have hmul_p : p * ((boxPoints m L).filter (fun x' => decide ((p : Int) ∣ evalMulti R x'))).length ≤
                D * (p * (L / p + 1)) ^ m := by
    have h1 := Nat.mul_le_mul_left p hcnt_le
    have hpm : p * p ^ (m - 1) = p ^ m := by
      cases m with
      | zero => omega
      | succ m' => simp only [Nat.add_sub_cancel]; rw [Nat.pow_succ, Nat.mul_comm]
    have hrew : p * (D * p ^ (m - 1) * (L / p + 1) ^ m) = D * (p * (L / p + 1)) ^ m := by
      rw [Nat.mul_pow]
      calc p * (D * p ^ (m - 1) * (L / p + 1) ^ m)
          = D * (p * p ^ (m - 1)) * (L / p + 1) ^ m := by grind
        _ = D * p ^ m * (L / p + 1) ^ m := by rw [hpm]
        _ = D * (p ^ m * (L / p + 1) ^ m) := by grind
    omega
  have h2L : p * (L / p + 1) ≤ 2 * L := by
    have hdiv : p * (L / p) ≤ L := Nat.mul_div_le L p
    have : p * (L / p + 1) = p * (L / p) + p := by grind
    omega
  have hpow2L : (p * (L / p + 1)) ^ m ≤ 2 ^ m * L ^ m := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left h2L m
  have hfinal := Nat.mul_le_mul_left D hpow2L
  have hassoc : D * (2 ^ m * L ^ m) = D * 2 ^ m * L ^ m := by grind
  omega

/-- Helper: univariate roots mod `p` lifted to `[0, L)`: `p * #{x ∈ [0, L) : p ∣ f(x)} ≤ 2 * d * L` for `p ≤ L`. -/
theorem poly_roots_in_box_small_prime (d p L : Nat) (f : IntPoly)
    (hp : IsPrime p) (hpL : p ≤ L) (hlen : f.length = d + 1) (hlead : ¬ ((p : Int) ∣ leadCoeff f)) :
    p * ((List.range L).filter (fun x : Nat => decide ((p : Int) ∣ evalPoly f (x : Int)))).length ≤ 2 * d * L := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  let roots := (List.range p).filter (fun r : Nat => decide ((p : Int) ∣ evalPoly f (r : Int)))
  have hcov : ∀ x ∈ List.range L, decide ((p : Int) ∣ evalPoly f (x : Int)) = true → x % p ∈ roots := by
    intro x _ hx
    simp only [decide_eq_true_eq] at hx
    dsimp only [roots]
    rw [List.mem_filter]
    refine ⟨List.mem_range.mpr (Nat.mod_lt x (by omega)), ?_⟩
    simp only [decide_eq_true_eq]
    exact (evalPoly_mod_prime_iff f p x).mp hx
  have hbuck := filter_length_le_sum_buckets (List.range L) roots (fun x : Nat => x % p)
    (fun x : Nat => decide ((p : Int) ∣ evalPoly f (x : Int))) hcov
  have hle_b : ∀ b ∈ roots.map (fun r : Nat => ((List.range L).filter (fun x : Nat => x % p == r)).length),
      b ≤ L / p + 1 := by
    intro b hb
    rw [List.mem_map] at hb
    rcases hb with ⟨r, hr_mem, rfl⟩
    have hr_lt : r < p := List.mem_range.mp (List.mem_filter.mp hr_mem).1
    have hrmod : r % p = r := Nat.mod_eq_of_lt hr_lt
    have hcnt : ((List.range L).filter (fun x : Nat => x % p == r)).length =
                ThirdIntersection.CongruenceIntervals.countModInRange L p r := by
      unfold ThirdIntersection.CongruenceIntervals.countModInRange; rw [hrmod]
    rw [hcnt]
    exact ThirdIntersection.CongruenceIntervals.congruence_interval_count_bound L p r hp1
  have hsum := foldl_add_le_mul _ (L / p + 1) hle_b
  rw [List.length_map] at hsum
  have hlag := lagrange_roots_mod_prime_le_deg d p f hp hlen hlead
  have hcnt_le : ((List.range L).filter (fun x : Nat => decide ((p : Int) ∣ evalPoly f (x : Int)))).length ≤
                 d * (L / p + 1) :=
    Nat.le_trans (Nat.le_trans hbuck hsum) (Nat.mul_le_mul_right _ hlag)
  have h2L : p * (L / p + 1) ≤ 2 * L := by
    have hdiv : p * (L / p) ≤ L := Nat.mul_div_le L p
    have : p * (L / p + 1) = p * (L / p) + p := by grind
    omega
  have h1 := Nat.mul_le_mul_left p hcnt_le
  have h2 := Nat.mul_le_mul_left d h2L
  have heq1 : p * (d * (L / p + 1)) = d * (p * (L / p + 1)) := by grind
  have heq2 : d * (2 * L) = 2 * d * L := by grind
  omega

theorem single_prime_codim2_box_bound
    (p m d1 D L : Nat) (c : Int) (f1 f2 : MultiPoly (m + 1))
    (hp : IsPrime p) (hpL : p ≤ L) (hm : 1 ≤ m)
    (hf1_len : f1.length = d1 + 1)
    (hf1_lead : ∀ x' : List Int, evalMulti (multiLead f1) x' = c)
    (hcp : ¬ ((p : Int) ∣ c))
    (hR_degp : HasDegBoundModP p D (multiPseudoElim f1 f2)) :
    p * p * ((boxPoints (m + 1) L).filter
      (fun v => decide ((p : Int) ∣ evalMulti f1 v) && decide ((p : Int) ∣ evalMulti f2 v))).length
    ≤ 2 ^ (m + 1) * d1 * D * L ^ (m + 1) := by
  let R := multiPseudoElim f1 f2
  rw [filter_boxPoints_succ_eq_sum_fibers]
  have hfib : ∀ x' ∈ boxPoints m L,
      p * ((List.range L).filter (fun x : Nat =>
        decide ((p : Int) ∣ evalMulti f1 ((x : Int) :: x')) &&
        decide ((p : Int) ∣ evalMulti f2 ((x : Int) :: x')))).length ≤
      (if (p : Int) ∣ evalMulti R x' then 2 * d1 * L else 0) := by
    intro x' _
    by_cases hpR : (p : Int) ∣ evalMulti R x'
    · simp only [hpR, ite_true]
      have hmono : ((List.range L).filter (fun x : Nat =>
          decide ((p : Int) ∣ evalMulti f1 ((x : Int) :: x')) &&
          decide ((p : Int) ∣ evalMulti f2 ((x : Int) :: x')))).length ≤
          ((List.range L).filter (fun x : Nat => decide ((p : Int) ∣ evalMulti f1 ((x : Int) :: x')))).length := by
        generalize List.range L = xs
        induction xs with
        | nil => simp
        | cons a as iha =>
          simp only [List.filter_cons]
          cases decide ((p : Int) ∣ evalMulti f1 ((a : Int) :: x')) <;>
            cases decide ((p : Int) ∣ evalMulti f2 ((a : Int) :: x')) <;> simp <;> omega
      have hspec_len : (specializeOuter f1 x').length = d1 + 1 := by
        unfold specializeOuter; rw [List.length_map, hf1_len]
      have hspec_lead : ¬ ((p : Int) ∣ leadCoeff (specializeOuter f1 x')) := by
        rw [leadCoeff_specializeOuter f1 x' (by intro h; simp [h] at hf1_len), hf1_lead x']; exact hcp
      have hroot := poly_roots_in_box_small_prime d1 p L (specializeOuter f1 x') hp hpL hspec_len hspec_lead
      have hmul := Nat.mul_le_mul_left p hmono
      exact Nat.le_trans hmul hroot
    · simp only [hpR, ite_false]
      have hempty : (List.range L).filter (fun x : Nat =>
          decide ((p : Int) ∣ evalMulti f1 ((x : Int) :: x')) &&
          decide ((p : Int) ∣ evalMulti f2 ((x : Int) :: x'))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x _ hboth
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hboth
        exact hpR (multiPseudoElim_divides f1 f2 x' (x : Int) p hboth.1 hboth.2)
      rw [hempty]; simp

  have hmul_sum : ∀ (ys : List (List Int)) (g : List Int → Nat),
      p * (ys.map g).sum = (ys.map (fun y => p * g y)).sum := by
    intro ys g; induction ys with
    | nil => simp
    | cons y yr ihy => simp only [List.map_cons, List.sum_cons, ← ihy]; grind
  have hsum1 := sum_map_le_sum_map (boxPoints m L) _ _ hfib
  have hsum_eq : ∀ (ys : List (List Int)),
      (ys.map (fun x' => if (p : Int) ∣ evalMulti R x' then 2 * d1 * L else 0)).sum =
        (ys.filter (fun x' => decide ((p : Int) ∣ evalMulti R x'))).length * (2 * d1 * L) := by
    intro ys; induction ys with
    | nil => simp
    | cons y yr ihy =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ihy]
      by_cases h : (p : Int) ∣ evalMulti R y
      · simp only [h, ite_true, decide_true, List.length_cons]; grind
      · simp only [h, ite_false]; grind
  rw [hsum_eq] at hsum1
  have hp1_le : p * ((boxPoints m L).map (fun x' =>
      ((List.range L).filter (fun x : Nat =>
        decide ((p : Int) ∣ evalMulti f1 ((x : Int) :: x')) &&
        decide ((p : Int) ∣ evalMulti f2 ((x : Int) :: x')))).length)).sum
      ≤ ((boxPoints m L).filter (fun x' => decide ((p : Int) ∣ evalMulti R x'))).length * (2 * d1 * L) := by
    rw [hmul_sum]; exact hsum1
  have hp2_le := Nat.mul_le_mul_left p hp1_le
  have hboxR := box_mod_prime_zero_locus_bound p m D L R hp hpL hm hR_degp
  have hmul_box := Nat.mul_le_mul_right (2 * d1 * L) hboxR
  have hrew_l : p * (((boxPoints m L).filter (fun x' => decide ((p : Int) ∣ evalMulti R x'))).length * (2 * d1 * L)) =
                (p * ((boxPoints m L).filter (fun x' => decide ((p : Int) ∣ evalMulti R x'))).length) * (2 * d1 * L) := by
    grind
  have hrew_r : D * 2 ^ m * L ^ m * (2 * d1 * L) = 2 ^ (m + 1) * d1 * D * L ^ (m + 1) := by
    have h2 : 2 ^ (m + 1) = 2 ^ m * 2 := by rw [Nat.pow_succ]
    have hL : L ^ (m + 1) = L ^ m * L := by rw [Nat.pow_succ]
    rw [h2, hL]; grind
  have hassoc_pp : p * p * ((boxPoints m L).map (fun x' =>
      ((List.range L).filter (fun x : Nat =>
        decide ((p : Int) ∣ evalMulti f1 ((x : Int) :: x')) &&
        decide ((p : Int) ∣ evalMulti f2 ((x : Int) :: x')))).length)).sum =
      p * (p * ((boxPoints m L).map (fun x' =>
      ((List.range L).filter (fun x : Nat =>
        decide ((p : Int) ∣ evalMulti f1 ((x : Int) :: x')) &&
        decide ((p : Int) ∣ evalMulti f2 ((x : Int) :: x')))).length)).sum) := by grind
  rw [hassoc_pp]; omega

theorem integer_inv_sq_telescoping_sum (M len C : Nat) (g : Nat → Nat) (hM : 1 ≤ M)
    (hbound : ∀ k, k < len → (M + 1 + k) * (M + 1 + k) * g (M + 1 + k) ≤ C) :
    M * ((List.range len).map (fun k => g (M + 1 + k))).sum ≤ C := by

  have hstrong : ∀ (b : Nat),
      (∀ k, k < b → (M + 1 + k) * (M + 1 + k) * g (M + 1 + k) ≤ C) →
      M * (M + b) * ((List.range b).map (fun k => g (M + 1 + k))).sum ≤ b * C := by
    intro b; induction b with
    | zero => intro _; simp
    | succ b' ih =>
      intro hb
      have hih := ih (fun k hk => hb k (by omega))
      have hnew := hb b' (by omega)

      have hsum_succ : ((List.range (b' + 1)).map (fun k => g (M + 1 + k))).sum =
                       ((List.range b').map (fun k => g (M + 1 + k))).sum + g (M + 1 + b') := by
        rw [List.range_succ, List.map_append, List.sum_append]; simp
      rw [hsum_succ]
      let S := ((List.range b').map (fun k => g (M + 1 + k))).sum
      let gn := g (M + 1 + b')

      have hgn_le : (M + b') * (M + b' + 1) * gn ≤ C := by
        have h1 : (M + b') * (M + b' + 1) ≤ (M + 1 + b') * (M + 1 + b') :=
          Nat.mul_le_mul (by omega) (by omega)
        exact Nat.le_trans (Nat.mul_le_mul_right gn h1) hnew

      have h1 : M * (M + b') * S * (M + b' + 1) ≤ b' * C * (M + b' + 1) :=
        Nat.mul_le_mul_right (M + b' + 1) hih
      have h2 := Nat.mul_le_mul_left M hgn_le
      have hlhs : M * (M + b') * S * (M + b' + 1) + M * ((M + b') * (M + b' + 1) * gn) =
                  (M + b') * (M * (M + (b' + 1)) * (S + gn)) := by grind
      have hrhs : b' * C * (M + b' + 1) + M * C = (M + b') * ((b' + 1) * C) := by grind
      have hcomb : (M + b') * (M * (M + (b' + 1)) * (S + gn)) ≤ (M + b') * ((b' + 1) * C) := by
        rw [← hlhs, ← hrhs]; exact Nat.add_le_add h1 h2
      exact Nat.le_of_mul_le_mul_left hcomb (by omega)
  have hst := hstrong len hbound
  cases len with
  | zero => simp
  | succ len' =>
    have hle1 : M * (len' + 1) * ((List.range (len' + 1)).map (fun k => g (M + 1 + k))).sum ≤
                M * (M + (len' + 1)) * ((List.range (len' + 1)).map (fun k => g (M + 1 + k))).sum :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left M (by omega))
    have hcomb : (len' + 1) * (M * ((List.range (len' + 1)).map (fun k => g (M + 1 + k))).sum) ≤ (len' + 1) * C := by
      have : (len' + 1) * (M * ((List.range (len' + 1)).map (fun k => g (M + 1 + k))).sum) =
             M * (len' + 1) * ((List.range (len' + 1)).map (fun k => g (M + 1 + k))).sum := by grind
      omega
    exact Nat.le_of_mul_le_mul_left hcomb (by omega)

theorem ekedahl_bhargava_complete_all_primes_sieve
    (m d1 D M X : Nat) (c : Int) (f1 f2 : MultiPoly (m + 1))
    (HitAll : List Int → Bool)
    (hm : 1 ≤ m) (hM : 1 ≤ M) (hX2 : 2 ≤ X) (hMX : M ≤ X)
    (hc_ne : c ≠ 0) (hc_le : c.natAbs ≤ M)
    (hR_deg : HasDegBound D (multiPseudoElim f1 f2))
    (hR_lead_le : (iteratedLead (multiPseudoElim f1 f2)).natAbs ≤ M)
    (hf1_len : f1.length = d1 + 1)
    (hf1_lead : ∀ x' : List Int, evalMulti (multiLead f1) x' = c)
    (hHit_sound : ∀ (x' : List Int) (xn : Int), HitAll (xn :: x') = true →
      ∃ p : Nat, M < p ∧ IsPrime p ∧ (p : Int) ∣ evalMulti f1 (xn :: x') ∧ (p : Int) ∣ evalMulti f2 (xn :: x')) :
    M * ((boxPoints (m + 1) (2 * X + 1)).filter HitAll).length ≤
      2 ^ (m + 1) * d1 * D * (2 * X + 1) ^ (m + 1) +
      M * (D + 2 * d1 * polyHeightExp (multiPseudoElim f1 f2)) * (2 * X + 1) ^ m := by
  let L := 2 * X + 1
  let R := multiPseudoElim f1 f2

  let medPrimes := (List.range (X - M)).map (fun k => M + 1 + k)
  let HitMed : List Int → Bool := fun v =>
    medPrimes.any (fun p => isPrimeBool p && decide ((p : Int) ∣ evalMulti f1 v) && decide ((p : Int) ∣ evalMulti f2 v))
  let HitBig : List Int → Bool := fun v => HitAll v && !(HitMed v)

  have hsplit : ((boxPoints (m + 1) L).filter HitAll).length ≤
                ((boxPoints (m + 1) L).filter HitMed).length + ((boxPoints (m + 1) L).filter HitBig).length := by
    generalize boxPoints (m + 1) L = vs
    induction vs with
    | nil => simp
    | cons v vr ih =>
      have hhead : HitBig v = (HitAll v && !(HitMed v)) := rfl
      rw [List.filter_cons, List.filter_cons, List.filter_cons, hhead]
      cases HitAll v <;> cases HitMed v <;> simp <;> omega

  have hBig_sound : ∀ (x' : List Int) (xn : Int), HitBig (xn :: x') = true →
      ∃ p : Nat, X < p ∧ IsPrime p ∧ (p : Int) ∣ evalMulti f1 (xn :: x') ∧ (p : Int) ∣ evalMulti f2 (xn :: x') := by
    intro x' xn hbig
    simp only [HitBig, Bool.and_eq_true, Bool.not_eq_true'] at hbig
    rcases hHit_sound x' xn hbig.1 with ⟨p, hMp, hp, hf1, hf2⟩
    by_cases hXp : X < p
    · exact ⟨p, hXp, hp, hf1, hf2⟩
    · exfalso

      have hp_mem : p ∈ medPrimes := by
        dsimp only [medPrimes]
        rw [List.mem_map]
        refine ⟨p - (M + 1), List.mem_range.mpr (by omega), by omega⟩
      have hmed : HitMed (xn :: x') = true := by
        dsimp only [HitMed]
        rw [List.any_eq_true]
        refine ⟨p, hp_mem, ?_⟩
        simp only [Bool.and_eq_true, isPrimeBool_eq_true_iff, decide_eq_true_eq]
        exact ⟨⟨hp, hf1⟩, hf2⟩
      rw [hmed] at hbig; cases hbig.2
  have hBig_le : ((boxPoints (m + 1) L).filter HitBig).length ≤ (D + 2 * d1 * polyHeightExp R) * L ^ m :=
    bhargava_large_prime_sieve_nonmonic_const_lead m d1 D X c f1 f2 HitBig
      hX2 hc_ne (by omega) hf1_len hf1_lead hR_deg hBig_sound

  have hMed_union : ((boxPoints (m + 1) L).filter HitMed).length ≤
      ((List.range (X - M)).map (fun k =>
        let p := M + 1 + k
        ((boxPoints (m + 1) L).filter (fun v =>
          isPrimeBool p && decide ((p : Int) ∣ evalMulti f1 v) && decide ((p : Int) ∣ evalMulti f2 v))).length)).sum := by
    have hu := filter_any_length_le_sum (boxPoints (m + 1) L) medPrimes
      (fun p v => isPrimeBool p && decide ((p : Int) ∣ evalMulti f1 v) && decide ((p : Int) ∣ evalMulti f2 v))
    dsimp only [HitMed, medPrimes] at hu ⊢
    rw [List.map_map] at hu
    exact hu
  have hMed_term : ∀ k, k < X - M →
      (M + 1 + k) * (M + 1 + k) *
        ((boxPoints (m + 1) L).filter (fun v =>
          isPrimeBool (M + 1 + k) && decide ((M + 1 + k : Int) ∣ evalMulti f1 v) &&
          decide ((M + 1 + k : Int) ∣ evalMulti f2 v))).length
      ≤ 2 ^ (m + 1) * d1 * D * L ^ (m + 1) := by
    intro k hk
    let p := M + 1 + k
    by_cases hpb : isPrimeBool p = true
    · have hp : IsPrime p := (isPrimeBool_eq_true_iff p).mp hpb
      have hpL : p ≤ L := by omega
      have hcp : ¬ ((p : Int) ∣ c) := by
        intro hdiv
        have hnat : p ∣ c.natAbs := Int.ofNat_dvd_left.mp hdiv
        have hpos : 0 < c.natAbs := Int.natAbs_pos.mpr hc_ne
        have hle : p ≤ c.natAbs := Nat.le_of_dvd hpos hnat
        omega
      have hR_lead_ne : iteratedLead R ≠ 0 := iteratedLead_ne_zero R hR_deg
      have hRp : ¬ ((p : Int) ∣ iteratedLead R) := by
        intro hdiv
        have hnat : p ∣ (iteratedLead R).natAbs := Int.ofNat_dvd_left.mp hdiv
        have hpos : 0 < (iteratedLead R).natAbs := Int.natAbs_pos.mpr hR_lead_ne
        have hle : p ≤ (iteratedLead R).natAbs := Nat.le_of_dvd hpos hnat
        dsimp only [R, p] at hle
        omega
      have hR_degp : HasDegBoundModP p D R := hasDegBoundModP_of_hasDegBound R hR_deg hRp
      have hsp := single_prime_codim2_box_bound p m d1 D L c f1 f2 hp hpL hm hf1_len hf1_lead hcp hR_degp
      have heq : (boxPoints (m + 1) L).filter (fun v =>
            isPrimeBool p && decide ((p : Int) ∣ evalMulti f1 v) && decide ((p : Int) ∣ evalMulti f2 v)) =
          (boxPoints (m + 1) L).filter (fun v =>
            decide ((p : Int) ∣ evalMulti f1 v) && decide ((p : Int) ∣ evalMulti f2 v)) := by
        congr 1; funext v; simp [hpb]
      change p * p * ((boxPoints (m + 1) L).filter (fun v =>
            isPrimeBool p && decide ((p : Int) ∣ evalMulti f1 v) && decide ((p : Int) ∣ evalMulti f2 v))).length ≤ _
      rw [heq]; exact hsp
    · have hpbf : isPrimeBool p = false := Bool.eq_false_iff.mpr hpb
      have hempty : (boxPoints (m + 1) L).filter (fun v =>
            isPrimeBool p && decide ((p : Int) ∣ evalMulti f1 v) && decide ((p : Int) ∣ evalMulti f2 v)) = [] := by
        rw [List.filter_eq_nil_iff]; intro v _; simp [hpbf]
      change p * p * ((boxPoints (m + 1) L).filter (fun v =>
            isPrimeBool p && decide ((p : Int) ∣ evalMulti f1 v) && decide ((p : Int) ∣ evalMulti f2 v))).length ≤ _
      rw [hempty]; simp
  have htele := integer_inv_sq_telescoping_sum M (X - M) (2 ^ (m + 1) * d1 * D * L ^ (m + 1))
    (fun p => ((boxPoints (m + 1) L).filter (fun v =>
      isPrimeBool p && decide ((p : Int) ∣ evalMulti f1 v) && decide ((p : Int) ∣ evalMulti f2 v))).length)
    hM hMed_term
  have hMed_le : M * ((boxPoints (m + 1) L).filter HitMed).length ≤ 2 ^ (m + 1) * d1 * D * L ^ (m + 1) :=
    Nat.le_trans (Nat.mul_le_mul_left M hMed_union) htele

  have hM_split := Nat.mul_le_mul_left M hsplit
  have hM_big := Nat.mul_le_mul_left M hBig_le
  have hdist : M * (((boxPoints (m + 1) L).filter HitMed).length + ((boxPoints (m + 1) L).filter HitBig).length) =
               M * ((boxPoints (m + 1) L).filter HitMed).length + M * ((boxPoints (m + 1) L).filter HitBig).length := by
    grind
  have hassoc_big : M * ((D + 2 * d1 * polyHeightExp R) * L ^ m) = M * (D + 2 * d1 * polyHeightExp R) * L ^ m := by
    grind
  change M * ((boxPoints (m + 1) L).filter HitAll).length ≤
         2 ^ (m + 1) * d1 * D * L ^ (m + 1) + M * (D + 2 * d1 * polyHeightExp R) * L ^ m
  omega

end ThirdIntersection.EkedahlBhargavaCompleteSieve
