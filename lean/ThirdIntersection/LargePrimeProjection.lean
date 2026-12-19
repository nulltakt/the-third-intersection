import ThirdIntersection.LargePrimeGeometricSieve

namespace ThirdIntersection.LargePrimeProjection

open ThirdIntersection.LargePrimeGeometricSieve

/-- Helper: if a filtered list has every element passing `P`, its length equals the original length. -/
theorem filter_length_eq_of_forall {α : Type} (l : List α) (P : α → Bool)
    (hall : ∀ x ∈ l, P x = true) : (l.filter P).length = l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ha : P a = true := hall a (List.mem_cons_self ..)
    have hsub := ih (fun x hx => hall x (List.mem_cons_of_mem a hx))
    simp only [List.filter_cons, ha, ite_true, List.length_cons, hsub]

theorem noether_shear_witness_exists (m d : Nat) (H : MultiPoly m)
    (hdeg : HasDegBound d H) :
    ∃ a ∈ boxPoints m (d + 1), evalMulti H a ≠ 0 := by
  by_cases hex : ∃ a ∈ boxPoints m (d + 1), evalMulti H a ≠ 0
  · exact hex
  · exfalso
    have hall : ∀ a ∈ boxPoints m (d + 1), decide (evalMulti H a = 0) = true := by
      intro a ha
      simp only [decide_eq_true_eq]
      by_cases hz : evalMulti H a = 0
      · exact hz
      · exact absurd ⟨a, ha, hz⟩ hex
    have heq := filter_length_eq_of_forall (boxPoints m (d + 1)) (fun x => decide (evalMulti H x = 0)) hall
    rw [boxPoints_length] at heq
    cases m with
    | zero =>
      have hne : evalMulti (m := 0) H [] ≠ 0 := hdeg
      exact hex ⟨[], by simp [boxPoints], hne⟩
    | succ m' =>
      have hsz := schwartz_zippel_box_bound (m' + 1) d (d + 1) H hdeg
      simp only [Nat.add_sub_cancel] at hsz
      rw [heq] at hsz
      have hpow : (d + 1) ^ (m' + 1) = (d + 1) * (d + 1) ^ m' := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpos : 0 < (d + 1) ^ m' := Nat.pow_pos (by omega)
      rw [hpow, Nat.add_mul, Nat.one_mul] at hsz
      omega

/-- Exact total degree of a list of coefficients with per-coefficient degree `deg`. -/
def polyDegWith {α : Type} (deg : α → Nat) : List α → Nat
  | [] => 0
  | [c] => deg c
  | c :: cs => max (deg c) (1 + polyDegWith deg cs)

/-- Exact total degree of a multivariate polynomial `P : MultiPoly m`. -/
def polyDeg : {m : Nat} → MultiPoly m → Nat
  | 0, _ => 0
  | m + 1, f => polyDegWith (polyDeg (m := m)) f

/-- Exact `l_1` sum of absolute values of all monomial coefficients of `P : MultiPoly m`. -/
def polyL1 : {m : Nat} → MultiPoly m → Nat
  | 0, c => c.natAbs
  | m + 1, f => (f.map (polyL1 (m := m))).sum

/-- Helper: univariate Horner evaluation bound with per-coefficient total degree + `l_1` norm. -/
theorem evalPoly_natAbs_le_deg_l1 {α : Type} (ev : α → Int) (deg l1 : α → Nat)
    (B : Nat) (hB : 1 ≤ B) (x : Int) (hx : x.natAbs ≤ B)
    (hcoeff : ∀ c : α, (ev c).natAbs ≤ l1 c * B ^ (deg c))
    (f : List α) :
    (evalPoly (f.map ev) x).natAbs ≤ (f.map l1).sum * B ^ (polyDegWith deg f) := by
  induction f with
  | nil => simp [evalPoly]
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [List.map_cons, List.map_nil, evalPoly, Int.mul_zero, Int.add_zero, List.sum_cons, List.sum_nil, Nat.add_zero, polyDegWith]
      exact hcoeff c
    | cons d ds =>
      let Dtail := polyDegWith deg (d :: ds)
      let D := max (deg c) (1 + Dtail)
      have hDc : deg c ≤ D := Nat.le_max_left _ _
      have hDt : 1 + Dtail ≤ D := Nat.le_max_right _ _
      have hpow_c : B ^ deg c ≤ B ^ D := Nat.pow_le_pow_right hB hDc
      have hpow_t : B ^ (1 + Dtail) ≤ B ^ D := Nat.pow_le_pow_right hB hDt
      have h1 : (ev c).natAbs ≤ l1 c * B ^ D :=
        Nat.le_trans (hcoeff c) (Nat.mul_le_mul_left (l1 c) hpow_c)
      have h2 : (x * evalPoly ((d :: ds).map ev) x).natAbs ≤ ((d :: ds).map l1).sum * B ^ D := by
        rw [Int.natAbs_mul]
        have hmul1 : x.natAbs * (evalPoly ((d :: ds).map ev) x).natAbs ≤ B * (((d :: ds).map l1).sum * B ^ Dtail) :=
          Nat.mul_le_mul hx ih
        have hmul2 : B * (((d :: ds).map l1).sum * B ^ Dtail) = ((d :: ds).map l1).sum * B ^ (1 + Dtail) := by
          have hpow1 : B * B ^ Dtail = B ^ (1 + Dtail) := by
            have : 1 + Dtail = Dtail + 1 := by omega
            rw [this, Nat.pow_succ, Nat.mul_comm]
          calc B * (((d :: ds).map l1).sum * B ^ Dtail)
              = ((d :: ds).map l1).sum * (B * B ^ Dtail) := by grind
            _ = ((d :: ds).map l1).sum * B ^ (1 + Dtail) := by rw [hpow1]
        have hmul3 : ((d :: ds).map l1).sum * B ^ (1 + Dtail) ≤ ((d :: ds).map l1).sum * B ^ D :=
          Nat.mul_le_mul_left _ hpow_t
        exact Nat.le_trans hmul1 (by rw [hmul2]; exact hmul3)
      have htri : (ev c + x * evalPoly ((d :: ds).map ev) x).natAbs ≤
                  (ev c).natAbs + (x * evalPoly ((d :: ds).map ev) x).natAbs :=
        Int.natAbs_add_le _ _
      have hsum : l1 c * B ^ D + ((d :: ds).map l1).sum * B ^ D = (l1 c + ((d :: ds).map l1).sum) * B ^ D := by
        rw [← Nat.add_mul]
      change (ev c + x * evalPoly ((d :: ds).map ev) x).natAbs ≤ (l1 c + ((d :: ds).map l1).sum) * B ^ D
      omega

theorem evalMulti_natAbs_le_of_coord_bound :
    ∀ {m : Nat} (P : MultiPoly m) (xs : List Int) (B : Nat),
      1 ≤ B → (∀ x ∈ xs, x.natAbs ≤ B) →
      (evalMulti P xs).natAbs ≤ polyL1 P * B ^ (polyDeg P)
  | 0, c, _, _, _, _ => by simp [evalMulti, polyL1, polyDeg]
  | m + 1, f, [], B, hB, _ => by
    have hcoeff : ∀ c : MultiPoly m, (evalMulti c []).natAbs ≤ polyL1 c * B ^ (polyDeg c) :=
      fun c => evalMulti_natAbs_le_of_coord_bound c [] B hB (fun _ h => by simp at h)
    have h0 : (0 : Int).natAbs ≤ B := by simp
    exact evalPoly_natAbs_le_deg_l1 (fun c => evalMulti c []) (polyDeg (m := m)) (polyL1 (m := m)) B hB 0 h0 hcoeff f
  | m + 1, f, x :: xr, B, hB, hall => by
    have hx : x.natAbs ≤ B := hall x (List.mem_cons_self ..)
    have hxr : ∀ z ∈ xr, z.natAbs ≤ B := fun z hz => hall z (List.mem_cons_of_mem x hz)
    have hcoeff : ∀ c : MultiPoly m, (evalMulti c xr).natAbs ≤ polyL1 c * B ^ (polyDeg c) :=
      fun c => evalMulti_natAbs_le_of_coord_bound c xr B hB hxr
    exact evalPoly_natAbs_le_deg_l1 (fun c => evalMulti c xr) (polyDeg (m := m)) (polyL1 (m := m)) B hB x hx hcoeff f

/-- Every coordinate of every point in `boxPoints m L` has `z.natAbs ≤ L`. -/
theorem boxPoints_coord_le (m L : Nat) :
    ∀ x' ∈ boxPoints m L, ∀ z ∈ x', z.natAbs ≤ L := by
  induction m with
  | zero =>
    intro x' hx' z hz
    simp [boxPoints] at hx'
    rw [hx'] at hz; simp at hz
  | succ m' ih =>
    intro x' hx' z hz
    simp only [boxPoints, List.mem_flatMap, List.mem_range, List.mem_map] at hx'
    rcases hx' with ⟨a, ha_lt, ⟨rest, hrest, rfl⟩⟩
    rcases List.mem_cons.mp hz with rfl | hz_rest
    · simp only [Int.natAbs_natCast]; omega
    · exact ih rest hrest z hz_rest

def polyHeightExp {m : Nat} (P : MultiPoly m) : Nat :=
  (Nat.log2 (polyL1 P) + 1) + 3 * polyDeg P

/-- Helper: `n < 2 ^ (Nat.log2 n + 1)` for every `n : Nat`. -/
theorem lt_two_pow_log2_succ (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := by
  cases n with
  | zero => decide
  | succ k => exact Nat.lt_log2_self

theorem automatic_poly_height_exp {m : Nat} (P : MultiPoly m) (X : Nat) (hX : 2 ≤ X) :
    ∀ x' ∈ boxPoints m (2 * X + 1), (evalMulti P x').natAbs ≤ X ^ (polyHeightExp P) := by
  intro x' hx'
  have h1 := evalMulti_natAbs_le_of_coord_bound P x' (2 * X + 1) (by omega)
    (boxPoints_coord_le m (2 * X + 1) x' hx')
  have hL1 : polyL1 P ≤ X ^ (Nat.log2 (polyL1 P) + 1) := by
    have hlt := lt_two_pow_log2_succ (polyL1 P)
    have hpow := Nat.pow_le_pow_left hX (Nat.log2 (polyL1 P) + 1)
    omega
  have hbase : 2 * X + 1 ≤ X ^ 3 := by
    have hx2 : 2 * X ≤ X * X := Nat.mul_le_mul_right X hX
    have hx3 : X * X * 2 ≤ X * X * X := Nat.mul_le_mul_left (X * X) hX
    have h3 : X ^ 3 = X * X * X := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    omega
  have hdeg : (2 * X + 1) ^ (polyDeg P) ≤ X ^ (3 * polyDeg P) := by
    have h1 := Nat.pow_le_pow_left hbase (polyDeg P)
    rwa [← Nat.pow_mul] at h1
  have hprod : polyL1 P * (2 * X + 1) ^ (polyDeg P) ≤
               X ^ (Nat.log2 (polyL1 P) + 1) * X ^ (3 * polyDeg P) :=
    Nat.mul_le_mul hL1 hdeg
  rw [← Nat.pow_add] at hprod
  exact Nat.le_trans h1 hprod

theorem bhargava_large_prime_sieve_nonmonic_const_lead
    (m d1 D X : Nat) (c : Int) (f1 f2 : MultiPoly (m + 1))
    (Hit : List Int → Bool)
    (hX : 2 ≤ X)
    (hc_ne : c ≠ 0)
    (hc_le : c.natAbs ≤ X)
    (hf1_len : f1.length = d1 + 1)
    (hf1_lead : ∀ x' : List Int, evalMulti (multiLead f1) x' = c)
    (hR_deg : HasDegBound D (multiPseudoElim f1 f2))
    (hHit_sound : ∀ (x' : List Int) (xn : Int), Hit (xn :: x') = true →
      ∃ p : Nat, X < p ∧ IsPrime p ∧ (p : Int) ∣ evalMulti f1 (xn :: x') ∧ (p : Int) ∣ evalMulti f2 (xn :: x')) :
    ((boxPoints (m + 1) (2 * X + 1)).filter Hit).length ≤
      (D + 2 * d1 * polyHeightExp (multiPseudoElim f1 f2)) * (2 * X + 1) ^ m := by
  let R := multiPseudoElim f1 f2
  let K := polyHeightExp R
  let L := 2 * X + 1
  have hR_size : ∀ x' ∈ boxPoints m L, (evalMulti R x').natAbs ≤ X ^ K :=
    automatic_poly_height_exp R X hX
  rw [filter_boxPoints_succ_eq_sum_fibers]
  have hfib : ∀ x' ∈ boxPoints m L,
      ((List.range L).filter (fun x : Nat => Hit ((x : Int) :: x'))).length ≤
        (if evalMulti R x' = 0 then L else 2 * d1 * K) := by
    intro x' hx'
    by_cases hz : evalMulti R x' = 0
    · simp only [hz, ite_true]
      have hle := List.length_filter_le (fun x : Nat => Hit ((x : Int) :: x')) (List.range L)
      simpa [List.length_range] using hle
    · simp only [hz, ite_false]
      let ps := largePrimesDividing X (evalMulti R x')
      have hmono : ((List.range L).filter (fun x : Nat => Hit ((x : Int) :: x'))).length ≤
                   ((List.range L).filter (fun x : Nat => ps.any (fun p => decide ((p : Int) ∣ evalMulti f1 ((x : Int) :: x'))))).length := by
        have hsub : ∀ x ∈ List.range L, Hit ((x : Int) :: x') = true →
            ps.any (fun p => decide ((p : Int) ∣ evalMulti f1 ((x : Int) :: x'))) = true := by
          intro x _ hhit
          rcases hHit_sound x' (x : Int) hhit with ⟨p, hXp, hp, hf1, hf2⟩
          have hpR : (p : Int) ∣ evalMulti R x' := multiPseudoElim_divides f1 f2 x' (x : Int) p hf1 hf2
          rw [List.any_eq_true]
          exact ⟨p, (mem_largePrimesDividing_iff hz).mpr ⟨hXp, hp, hpR⟩, by simp [hf1]⟩
        generalize List.range L = xs at hsub ⊢
        induction xs with
        | nil => simp
        | cons a as iha =>
          have h1 := iha (fun y hy => hsub y (List.mem_cons_of_mem a hy))
          simp only [List.filter_cons]
          cases hha : Hit ((a : Int) :: x')
          · cases ps.any (fun p => decide ((p : Int) ∣ evalMulti f1 ((a : Int) :: x'))) <;> simp <;> omega
          · rw [hsub a (List.mem_cons_self ..) hha]; simp; omega
      have hunion := filter_any_length_le_sum (List.range L) ps (fun p (x : Nat) => decide ((p : Int) ∣ evalMulti f1 ((x : Int) :: x')))
      have hper_p : ∀ p ∈ ps,
          ((List.range L).filter (fun x : Nat => decide ((p : Int) ∣ evalMulti f1 ((x : Int) :: x')))).length ≤ 2 * d1 := by
        intro p hp_mem
        rcases (mem_largePrimesDividing_iff hz).mp hp_mem with ⟨hXp, hp, _⟩
        have hspec_len : (specializeOuter f1 x').length = d1 + 1 := by
          unfold specializeOuter; rw [List.length_map, hf1_len]
        have hspec_lead : ¬ ((p : Int) ∣ leadCoeff (specializeOuter f1 x')) := by
          rw [leadCoeff_specializeOuter f1 x' (by intro h; simp [h] at hf1_len), hf1_lead x']
          intro hpc
          have hnat : p ∣ c.natAbs := Int.ofNat_dvd_left.mp hpc
          have hpos : 0 < c.natAbs := Int.natAbs_pos.mpr hc_ne
          have hle : p ≤ c.natAbs := Nat.le_of_dvd hpos hnat
          omega
        exact large_prime_poly_roots_in_box d1 p X (specializeOuter f1 x') hp (by omega) hXp hspec_len hspec_lead
      have hps_sum : (ps.map (fun p : Nat => ((List.range L).filter (fun x : Nat => decide ((p : Int) ∣ evalMulti f1 ((x : Int) :: x')))).length)).sum
                     ≤ ps.length * (2 * d1) := by
        have hsum_c : (ps.map (fun p : Nat => ((List.range L).filter (fun x : Nat => decide ((p : Int) ∣ evalMulti f1 ((x : Int) :: x')))).length)).sum
                      ≤ (ps.map (fun _ => 2 * d1)).sum := sum_map_le_sum_map ps _ _ hper_p
        have hrep : (ps.map (fun _ => 2 * d1)).sum = ps.length * (2 * d1) := by
          clear hsum_c hper_p hunion hmono
          induction ps with
          | nil => simp
          | cons _ qs ihq => simp [ihq]; grind
        omega
      have hps_len : ps.length ≤ K :=
        large_prime_divisors_count_le (by omega) hz (hR_size x' hx') (largePrimesDividing_nodup X (evalMulti R x'))
          (fun p hp => let h := (mem_largePrimesDividing_iff hz).mp hp; ⟨h.2.1, h.1⟩)
          (fun p hp => ((mem_largePrimesDividing_iff hz).mp hp).2.2)
      have hmul : ps.length * (2 * d1) ≤ K * (2 * d1) := Nat.mul_le_mul_right (2 * d1) hps_len
      have hcomm : K * (2 * d1) = 2 * d1 * K := by grind
      omega
  have hsum1 := sum_map_le_sum_map (boxPoints m L) _ _ hfib
  have hsplit_sum : ∀ (ys : List (List Int)),
      (ys.map (fun x' => if evalMulti R x' = 0 then L else 2 * d1 * K)).sum ≤
        L * (ys.filter (fun x' => decide (evalMulti R x' = 0))).length + (2 * d1 * K) * ys.length := by
    intro ys; induction ys with
    | nil => simp
    | cons y yr ihy =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
      by_cases hz : evalMulti R y = 0
      · simp only [hz, ite_true, decide_true, List.length_cons]; grind
      · simp only [hz, ite_false]; grind
  have hsum2 := hsplit_sum (boxPoints m L)
  rw [boxPoints_length] at hsum2
  cases m with
  | zero =>
    have h0 : ((boxPoints 0 L).filter (fun x' => decide (evalMulti R x' = 0))).length = 0 := by
      have hne : evalMulti (m := 0) R [] ≠ 0 := hR_deg
      simp [boxPoints, hne]
    rw [h0] at hsum2
    simp only [Nat.pow_zero, Nat.mul_zero, Nat.zero_add, Nat.mul_one] at hsum2 ⊢
    have hle : ((boxPoints 0 L).map (fun x' => ((List.range L).filter (fun x : Nat => Hit ((x : Int) :: x'))).length)).sum
               ≤ D + 2 * d1 * K :=
      Nat.le_trans hsum1 (Nat.le_trans hsum2 (by omega))
    exact hle
  | succ m' =>
    have hsz := schwartz_zippel_box_bound (m' + 1) D L R hR_deg
    simp only [Nat.add_sub_cancel] at hsz
    have hLmul : L * ((boxPoints (m' + 1) L).filter (fun x' => decide (evalMulti R x' = 0))).length
                 ≤ L * (D * L ^ m') := Nat.mul_le_mul_left L hsz
    have hpow : L * L ^ m' = L ^ (m' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hcomb : L * (D * L ^ m') + (2 * d1 * K) * L ^ (m' + 1) = (D + 2 * d1 * K) * L ^ (m' + 1) := by
      calc L * (D * L ^ m') + (2 * d1 * K) * L ^ (m' + 1)
          = D * (L * L ^ m') + (2 * d1 * K) * L ^ (m' + 1) := by grind
        _ = D * L ^ (m' + 1) + (2 * d1 * K) * L ^ (m' + 1) := by rw [hpow]
        _ = (D + 2 * d1 * K) * L ^ (m' + 1) := by rw [← Nat.add_mul]
    have hle : ((boxPoints (m' + 1) L).map (fun x' => ((List.range L).filter (fun x : Nat => Hit ((x : Int) :: x'))).length)).sum
               ≤ (D + 2 * d1 * K) * L ^ (m' + 1) :=
      Nat.le_trans hsum1 (Nat.le_trans hsum2 (by omega))
    exact hle

theorem bhargava_large_prime_sieve_arbitrary_lead_split
    (m d1 D X : Nat) (f1 f2 : MultiPoly (m + 1))
    (Hit DegHit : List Int → Bool)
    (hX : 2 ≤ X)
    (hf1_len : f1.length = d1 + 1)
    (hR_deg : HasDegBound D (multiPseudoElim f1 f2))
    (hHit_sound : ∀ (x' : List Int) (xn : Int), Hit (xn :: x') = true →
      ∃ p : Nat, X < p ∧ IsPrime p ∧ (p : Int) ∣ evalMulti f1 (xn :: x') ∧ (p : Int) ∣ evalMulti f2 (xn :: x'))
    (hDeg_complete : ∀ (x' : List Int) (p : Nat), X < p → IsPrime p →
      (p : Int) ∣ evalMulti (multiLead f1) x' → (p : Int) ∣ evalMulti (multiPseudoElim f1 f2) x' →
      DegHit x' = true) :
    ((boxPoints (m + 1) (2 * X + 1)).filter Hit).length ≤
      (D + 2 * d1 * polyHeightExp (multiPseudoElim f1 f2)) * (2 * X + 1) ^ m +
      (2 * X + 1) * ((boxPoints m (2 * X + 1)).filter DegHit).length := by
  let R := multiPseudoElim f1 f2
  let K := polyHeightExp R
  let L := 2 * X + 1
  have hR_size : ∀ x' ∈ boxPoints m L, (evalMulti R x').natAbs ≤ X ^ K :=
    automatic_poly_height_exp R X hX
  rw [filter_boxPoints_succ_eq_sum_fibers]

  have hfib : ∀ x' ∈ boxPoints m L,
      ((List.range L).filter (fun x : Nat => Hit ((x : Int) :: x'))).length ≤
        (if evalMulti R x' = 0 then L else 0) + (if DegHit x' = true then L else 0) + 2 * d1 * K := by
    intro x' hx'
    by_cases hz : evalMulti R x' = 0
    · simp only [hz, ite_true]
      have hle := List.length_filter_le (fun x : Nat => Hit ((x : Int) :: x')) (List.range L)
      simp only [List.length_range] at hle
      omega
    · by_cases hd : DegHit x' = true
      · simp only [hz, hd, ite_false, ite_true]
        have hle := List.length_filter_le (fun x : Nat => Hit ((x : Int) :: x')) (List.range L)
        simp only [List.length_range] at hle
        omega
      · simp only [hz, hd, ite_false]
        let ps := largePrimesDividing X (evalMulti R x')
        have hmono : ((List.range L).filter (fun x : Nat => Hit ((x : Int) :: x'))).length ≤
                     ((List.range L).filter (fun x : Nat => ps.any (fun p => decide ((p : Int) ∣ evalMulti f1 ((x : Int) :: x'))))).length := by
          have hsub : ∀ x ∈ List.range L, Hit ((x : Int) :: x') = true →
              ps.any (fun p => decide ((p : Int) ∣ evalMulti f1 ((x : Int) :: x'))) = true := by
            intro x _ hhit
            rcases hHit_sound x' (x : Int) hhit with ⟨p, hXp, hp, hf1, hf2⟩
            have hpR : (p : Int) ∣ evalMulti R x' := multiPseudoElim_divides f1 f2 x' (x : Int) p hf1 hf2
            rw [List.any_eq_true]
            exact ⟨p, (mem_largePrimesDividing_iff hz).mpr ⟨hXp, hp, hpR⟩, by simp [hf1]⟩
          generalize List.range L = xs at hsub ⊢
          induction xs with
          | nil => simp
          | cons a as iha =>
            have h1 := iha (fun y hy => hsub y (List.mem_cons_of_mem a hy))
            simp only [List.filter_cons]
            cases hha : Hit ((a : Int) :: x')
            · cases ps.any (fun p => decide ((p : Int) ∣ evalMulti f1 ((a : Int) :: x'))) <;> simp <;> omega
            · rw [hsub a (List.mem_cons_self ..) hha]; simp; omega
        have hunion := filter_any_length_le_sum (List.range L) ps (fun p (x : Nat) => decide ((p : Int) ∣ evalMulti f1 ((x : Int) :: x')))
        have hper_p : ∀ p ∈ ps,
            ((List.range L).filter (fun x : Nat => decide ((p : Int) ∣ evalMulti f1 ((x : Int) :: x')))).length ≤ 2 * d1 := by
          intro p hp_mem
          rcases (mem_largePrimesDividing_iff hz).mp hp_mem with ⟨hXp, hp, hpR⟩
          have hspec_len : (specializeOuter f1 x').length = d1 + 1 := by
            unfold specializeOuter; rw [List.length_map, hf1_len]
          have hspec_lead : ¬ ((p : Int) ∣ leadCoeff (specializeOuter f1 x')) := by
            rw [leadCoeff_specializeOuter f1 x' (by intro h; simp [h] at hf1_len)]
            intro hpL
            exact hd (hDeg_complete x' p hXp hp hpL hpR)
          exact large_prime_poly_roots_in_box d1 p X (specializeOuter f1 x') hp (by omega) hXp hspec_len hspec_lead
        have hps_sum : (ps.map (fun p : Nat => ((List.range L).filter (fun x : Nat => decide ((p : Int) ∣ evalMulti f1 ((x : Int) :: x')))).length)).sum
                       ≤ ps.length * (2 * d1) := by
          have hsum_c : (ps.map (fun p : Nat => ((List.range L).filter (fun x : Nat => decide ((p : Int) ∣ evalMulti f1 ((x : Int) :: x')))).length)).sum
                        ≤ (ps.map (fun _ => 2 * d1)).sum := sum_map_le_sum_map ps _ _ hper_p
          have hrep : (ps.map (fun _ => 2 * d1)).sum = ps.length * (2 * d1) := by
            clear hsum_c hper_p hunion hmono
            induction ps with
            | nil => simp
            | cons _ qs ihq => simp [ihq]; grind
          omega
        have hps_len : ps.length ≤ K :=
          large_prime_divisors_count_le (by omega) hz (hR_size x' hx') (largePrimesDividing_nodup X (evalMulti R x'))
            (fun p hp => let h := (mem_largePrimesDividing_iff hz).mp hp; ⟨h.2.1, h.1⟩)
            (fun p hp => ((mem_largePrimesDividing_iff hz).mp hp).2.2)
        have hmul : ps.length * (2 * d1) ≤ K * (2 * d1) := Nat.mul_le_mul_right (2 * d1) hps_len
        have hcomm : K * (2 * d1) = 2 * d1 * K := by grind
        omega
  have hsum1 := sum_map_le_sum_map (boxPoints m L) _ _ hfib
  have hsplit_sum : ∀ (ys : List (List Int)),
      (ys.map (fun x' => (if evalMulti R x' = 0 then L else 0) + (if DegHit x' = true then L else 0) + 2 * d1 * K)).sum =
        L * (ys.filter (fun x' => decide (evalMulti R x' = 0))).length +
        L * (ys.filter DegHit).length + (2 * d1 * K) * ys.length := by
    intro ys; induction ys with
    | nil => simp
    | cons y yr ihy =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons, ihy]
      by_cases hz : evalMulti R y = 0 <;> cases hd : DegHit y <;> simp [hz] <;> grind
  have hsum2 := hsplit_sum (boxPoints m L)
  rw [boxPoints_length] at hsum2
  cases m with
  | zero =>
    have h0 : ((boxPoints 0 L).filter (fun x' => decide (evalMulti R x' = 0))).length = 0 := by
      have hne : evalMulti (m := 0) R [] ≠ 0 := hR_deg
      simp [boxPoints, hne]
    rw [h0] at hsum2
    simp only [Nat.pow_zero, Nat.mul_zero, Nat.zero_add, Nat.mul_one] at hsum2 ⊢
    have hle : ((boxPoints 0 L).map (fun x' => ((List.range L).filter (fun x : Nat => Hit ((x : Int) :: x'))).length)).sum
               ≤ D + 2 * d1 * K + L * ((boxPoints 0 L).filter DegHit).length := by
      omega
    exact hle
  | succ m' =>
    have hsz := schwartz_zippel_box_bound (m' + 1) D L R hR_deg
    simp only [Nat.add_sub_cancel] at hsz
    have hLmul : L * ((boxPoints (m' + 1) L).filter (fun x' => decide (evalMulti R x' = 0))).length
                 ≤ L * (D * L ^ m') := Nat.mul_le_mul_left L hsz
    have hpow : L * L ^ m' = L ^ (m' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hcomb : L * (D * L ^ m') + (2 * d1 * K) * L ^ (m' + 1) = (D + 2 * d1 * K) * L ^ (m' + 1) := by
      calc L * (D * L ^ m') + (2 * d1 * K) * L ^ (m' + 1)
          = D * (L * L ^ m') + (2 * d1 * K) * L ^ (m' + 1) := by grind
        _ = D * L ^ (m' + 1) + (2 * d1 * K) * L ^ (m' + 1) := by rw [hpow]
        _ = (D + 2 * d1 * K) * L ^ (m' + 1) := by rw [← Nat.add_mul]
    have hle : ((boxPoints (m' + 1) L).map (fun x' => ((List.range L).filter (fun x : Nat => Hit ((x : Int) :: x'))).length)).sum
               ≤ (D + 2 * d1 * K) * L ^ (m' + 1) + L * ((boxPoints (m' + 1) L).filter DegHit).length := by
      omega
    exact hle

end ThirdIntersection.LargePrimeProjection
