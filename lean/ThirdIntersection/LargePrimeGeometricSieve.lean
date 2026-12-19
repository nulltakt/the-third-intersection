import ThirdIntersection.CongruenceIntervals

namespace ThirdIntersection.LargePrimeGeometricSieve

open Lean.Grind

/-- Standard mathematical definition of a prime natural number. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Helper: Bezout's identity for `Nat.gcd` via strong induction (`∃ u v : Int, u*a + v*b = gcd a b`). -/
theorem bezout_gcd (a b : Nat) :
    ∃ u v : Int, u * (a : Int) + v * (b : Int) = (Nat.gcd a b : Int) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha
      refine ⟨0, 1, ?_⟩
      simp [Nat.gcd_zero_left]
    · have hlt : b % a < a := Nat.mod_lt b (Nat.pos_of_ne_zero ha)
      rcases ih (b % a) hlt a with ⟨u', v', heq⟩

      refine ⟨v' - u' * ((b / a : Nat) : Int), u', ?_⟩
      have hdiv : ((b % a : Nat) : Int) = (b : Int) - ((b / a : Nat) : Int) * (a : Int) := by
        have hnat : (b / a) * a + b % a = b := by
          have := Nat.div_add_mod b a; grind
        omega
      have hgcd : Nat.gcd a b = Nat.gcd (b % a) a := by
        rw [Nat.gcd_rec]
      rw [hgcd, ← heq, hdiv]
      grind

/-- Euclid's Lemma over `Nat`: if `IsPrime p` and `p ∣ a * b`, then `p ∣ a ∨ p ∣ b`. -/
theorem euclid_lemma_nat {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hg : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hg with h1 | hp_eq
  · -- gcd(p, a) = 1 -> by Bezout, u*p + v*a = 1 -> u*p*b + v*(a*b) = b -> p | b
    right
    rcases bezout_gcd p a with ⟨u, v, huv⟩
    rw [h1] at huv
    change u * (p : Int) + v * (a : Int) = 1 at huv
    rcases hdvd with ⟨k, hk⟩

    have hZ : (b : Int) = (u * (b : Int) + v * (k : Int)) * (p : Int) := by
      have hkZ : (a : Int) * (b : Int) = (p : Int) * (k : Int) := by exact_mod_cast hk
      calc (b : Int) = 1 * (b : Int) := by grind
        _ = (u * (p : Int) + v * (a : Int)) * (b : Int) := by rw [← huv]
        _ = u * (b : Int) * (p : Int) + v * ((a : Int) * (b : Int)) := by grind
        _ = u * (b : Int) * (p : Int) + v * ((p : Int) * (k : Int)) := by rw [hkZ]
        _ = (u * (b : Int) + v * (k : Int)) * (p : Int) := by grind
    have hdZ : (p : Int) ∣ (b : Int) := ⟨u * (b : Int) + v * (k : Int), by grind⟩
    exact Int.ofNat_dvd.mp hdZ
  · left
    have hga : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
    rw [hp_eq] at hga
    exact hga

/-- Euclid's Lemma over `Int`: if `IsPrime p` and `(p : Int) ∣ a * b`, then `(p : Int) ∣ a ∨ (p : Int) ∣ b`. -/
theorem euclid_lemma_int {p : Nat} {a b : Int} (hp : IsPrime p) (hdvd : (p : Int) ∣ a * b) :
    (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have hnat : p ∣ a.natAbs * b.natAbs := by
    have h1 : p ∣ (a * b).natAbs := Int.ofNat_dvd_left.mp hdvd
    rwa [Int.natAbs_mul] at h1
  rcases euclid_lemma_nat hp hnat with ha | hb
  · exact Or.inl (Int.ofNat_dvd_left.mpr ha)
  · exact Or.inr (Int.ofNat_dvd_left.mpr hb)

/-- Product of a list of natural numbers. -/
def listProd : List Nat → Nat
  | [] => 1
  | p :: ps => p * listProd ps

/-- Distinct primes don't divide each other. -/
theorem prime_not_dvd_of_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    ¬ (p ∣ q) := by
  intro hd
  rcases hq.2 p hd with h1 | heq
  · have := hp.1; omega
  · exact hne heq

/-- If `IsPrime p` and every `q ∈ ps` is a prime distinct from `p`, then `¬ (p ∣ listProd ps)`. -/
theorem prime_not_dvd_listProd {p : Nat} {ps : List Nat} (hp : IsPrime p)
    (hall : ∀ q ∈ ps, IsPrime q ∧ p ≠ q) : ¬ (p ∣ listProd ps) := by
  induction ps with
  | nil =>
    intro h
    simp only [listProd] at h
    rcases h with ⟨k, hk⟩
    have := hp.1
    cases k with
    | zero => simp at hk
    | succ k' =>
      rw [Nat.mul_succ] at hk
      omega
  | cons q qs ih =>
    intro hdvd
    simp only [listProd] at hdvd
    rcases euclid_lemma_nat hp hdvd with hq | hqs
    · have hq_info := hall q (List.mem_cons_self ..)
      exact prime_not_dvd_of_ne hp hq_info.1 hq_info.2 hq
    · exact ih (fun r hr => hall r (List.mem_cons_of_mem q hr)) hqs

theorem listProd_dvd_of_distinct_primes {ps : List Nat} {N : Nat}
    (hnodup : ps.Nodup)
    (hprimes : ∀ p ∈ ps, IsPrime p)
    (hdvds : ∀ p ∈ ps, p ∣ N) :
    listProd ps ∣ N := by
  induction ps with
  | nil => simp [listProd]
  | cons p qs ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hp_not_in, hq_nodup⟩
    have hp : IsPrime p := hprimes p (List.mem_cons_self ..)
    have hq_primes : ∀ q ∈ qs, IsPrime q := fun q hq => hprimes q (List.mem_cons_of_mem p hq)
    have hq_dvds : ∀ q ∈ qs, q ∣ N := fun q hq => hdvds q (List.mem_cons_of_mem p hq)
    have hprod_dvd : listProd qs ∣ N := ih hq_nodup hq_primes hq_dvds
    rcases hprod_dvd with ⟨k, hk⟩

    have hpN : p ∣ listProd qs * k := by rw [← hk]; exact hdvds p (List.mem_cons_self ..)
    have hp_not_prod : ¬ (p ∣ listProd qs) :=
      prime_not_dvd_listProd hp (fun q hq => ⟨hq_primes q hq, fun heq => hp_not_in (heq ▸ hq)⟩)
    rcases euclid_lemma_nat hp hpN with hbad | hpk
    · exact absurd hbad hp_not_prod
    · rcases hpk with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      simp only [listProd]
      rw [hk, hm]
      grind

theorem large_prime_divisors_count_le {ps : List Nat} {R : Int} {X K : Nat}
    (hX : 1 ≤ X) (hR : R ≠ 0) (hbound : R.natAbs ≤ X ^ K)
    (hnodup : ps.Nodup)
    (hprimes : ∀ p ∈ ps, IsPrime p ∧ X < p)
    (hdvds : ∀ p ∈ ps, (p : Int) ∣ R) :
    ps.length ≤ K := by
  have hprod_dvd : listProd ps ∣ R.natAbs :=
    listProd_dvd_of_distinct_primes hnodup (fun p hp => (hprimes p hp).1)
      (fun p hp => Int.ofNat_dvd_left.mp (hdvds p hp))
  have hRpos : 0 < R.natAbs := Int.natAbs_pos.mpr hR
  have hprod_le : listProd ps ≤ R.natAbs := Nat.le_of_dvd hRpos hprod_dvd

  cases ps with
  | nil => simp
  | cons p qs =>
    have hgt : ∀ (l : List Nat), l ≠ [] → (∀ q ∈ l, X < q) → X ^ l.length < listProd l := by
      intro l
      induction l with
      | nil => intro h; exact absurd rfl h
      | cons a as iha =>
        intro _ hall
        have ha : X < a := hall a (List.mem_cons_self ..)
        cases as with
        | nil =>
          simp only [List.length_singleton, Nat.pow_one, listProd, Nat.mul_one]
          exact ha
        | cons b bs =>
          have hsub := iha (by simp) (fun q hq => hall q (List.mem_cons_of_mem a hq))
          simp only [List.length_cons, listProd] at hsub ⊢
          have hpow : X ^ (bs.length + 1 + 1) = X * X ^ (bs.length + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [hpow]
          have h1 : X * X ^ (bs.length + 1) < X * (b * listProd bs) :=
            Nat.mul_lt_mul_of_pos_left hsub (by omega)
          have h2 : X * (b * listProd bs) ≤ a * (b * listProd bs) :=
            Nat.mul_le_mul_right _ (Nat.le_of_lt ha)
          exact Nat.lt_of_lt_of_le h1 h2
    have hpow_lt : X ^ (p :: qs).length < X ^ K :=
      Nat.lt_of_lt_of_le (hgt (p :: qs) (by simp) (fun q hq => (hprimes q hq).2)) (Nat.le_trans hprod_le hbound)

    by_cases hle : (p :: qs).length ≤ K
    · exact hle
    · exfalso
      have hge : X ^ K ≤ X ^ (p :: qs).length := Nat.pow_le_pow_right hX (by omega)
      omega

/-- Univariate polynomial over `Int` as a list of coefficients `[c_0, c_1, ..., c_d]`. -/
abbrev IntPoly := List Int

/-- Horner evaluation `evalPoly [c_0, ..., c_d] x = c_0 + x*(c_1 + ...)` -/
def evalPoly : IntPoly → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evalPoly cs x

/-- Leading coefficient of a nonempty `IntPoly` (last element of the list). -/
def leadCoeff : IntPoly → Int
  | [] => 0
  | [c] => c
  | _ :: c :: cs => leadCoeff (c :: cs)

def divByLinear : IntPoly → Int → IntPoly
  | [], _ => []
  | [_], _ => []
  | _ :: c :: cs, r =>
    let q := divByLinear (c :: cs) r
    evalPoly (c :: cs) r :: q

theorem divByLinear_length (f : IntPoly) (r : Int) :
    (divByLinear f r).length = f.length - 1 := by
  induction f with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b bs =>
      simp only [divByLinear, List.length_cons]
      have h := ih
      simp only [List.length_cons, Nat.add_sub_cancel] at h
      omega

theorem divByLinear_leadCoeff (f : IntPoly) (r : Int) (hlen : 2 ≤ f.length) :
    leadCoeff (divByLinear f r) = leadCoeff f := by
  induction f with
  | nil => simp at hlen
  | cons a rest ih =>
    cases rest with
    | nil => simp at hlen
    | cons b bs =>
      cases bs with
      | nil =>
        simp [divByLinear, evalPoly, leadCoeff]
      | cons c cs =>
        have hih := ih (by simp)

        have hne : divByLinear (b :: c :: cs) r ≠ [] := by
          simp [divByLinear]
        cases hq : divByLinear (b :: c :: cs) r with
        | nil => exact absurd hq hne
        | cons q0 qs =>
          change leadCoeff (evalPoly (b :: c :: cs) r :: divByLinear (b :: c :: cs) r) = leadCoeff (b :: c :: cs)
          rw [hq]
          simp only [leadCoeff]
          rw [← hq, hih]
          rfl

theorem evalPoly_sub_eq_mul_divByLinear (f : IntPoly) (x r : Int) :
    evalPoly f x - evalPoly f r = (x - r) * evalPoly (divByLinear f r) x := by
  induction f with
  | nil => simp [evalPoly, divByLinear]
  | cons a rest ih =>
    cases rest with
    | nil => simp [evalPoly, divByLinear]
    | cons b bs =>
      change (a + x * evalPoly (b :: bs) x) - (a + r * evalPoly (b :: bs) r) =
             (x - r) * (evalPoly (b :: bs) r + x * evalPoly (divByLinear (b :: bs) r) x)
      have h1 : (a + x * evalPoly (b :: bs) x) - (a + r * evalPoly (b :: bs) r) =
                x * (evalPoly (b :: bs) x - evalPoly (b :: bs) r) + (x - r) * evalPoly (b :: bs) r := by grind
      rw [h1, ih]
      grind

theorem filter_length_le_succ_of_split {α : Type} [DecidableEq α] (l : List α) (r : α)
    (P Q : α → Bool) (hnd : l.Nodup)
    (himp : ∀ x ∈ l, Q x = true → x = r ∨ P x = true) :
    (l.filter Q).length ≤ (l.filter P).length + 1 := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    have hsub := ih hnd.2 (fun x hx hq => himp x (List.mem_cons_of_mem a hx) hq)
    by_cases hQa : Q a = true
    · rcases himp a (List.mem_cons_self ..) hQa with rfl | hPa
      · -- a = r, so r ∉ as -> for all x ∈ as, Q x → P x
        have hall : ∀ x ∈ as, Q x = true → P x = true := by
          intro x hx hqx
          rcases himp x (List.mem_cons_of_mem a hx) hqx with rfl | hpx
          · exact absurd hx hnd.1
          · exact hpx
        have hle_as : (as.filter Q).length ≤ (as.filter P).length := by
          clear ih hsub himp hnd hQa
          induction as with
          | nil => simp
          | cons y ys ihy =>
            have h1 := ihy (fun z hz hqz => hall z (List.mem_cons_of_mem y hz) hqz)
            simp only [List.filter_cons]
            cases hQy : Q y
            · cases P y <;> simp <;> omega
            · have hPy : P y = true := hall y (List.mem_cons_self ..) hQy
              rw [hPy]; simp; omega
        simp only [List.filter_cons, hQa, ite_true, List.length_cons]
        cases P a <;> simp <;> omega
      · simp only [List.filter_cons, hQa, hPa, ite_true, List.length_cons]
        omega
    · have hQf : Q a = false := by cases h : Q a <;> simp_all
      simp only [List.filter_cons, hQf]
      cases P a <;> simp <;> omega

theorem lagrange_roots_mod_prime_le_deg (d p : Nat) (f : IntPoly)
    (hp : IsPrime p) (hlen : f.length = d + 1) (hlead : ¬ ((p : Int) ∣ leadCoeff f)) :
    ((List.range p).filter (fun r : Nat => decide ((p : Int) ∣ evalPoly f (r : Int)))).length ≤ d := by
  induction d generalizing f with
  | zero =>
    cases f with
    | nil => simp at hlen
    | cons c cs =>
      cases cs with
      | nil =>

        have hempty : (List.range p).filter (fun r : Nat => decide ((p : Int) ∣ evalPoly [c] (r : Int))) = [] := by
          rw [List.filter_eq_nil_iff]
          intro r _
          simp only [evalPoly, Int.mul_zero, Int.add_zero, decide_eq_true_eq]
          exact hlead
        rw [hempty]; simp
      | cons _ _ => simp at hlen
  | succ d' ih =>

    by_cases hex : ∃ r0 ∈ List.range p, (p : Int) ∣ evalPoly f (r0 : Int)
    · rcases hex with ⟨r0, hr0_mem, hr0_dvd⟩
      have hr0_lt : r0 < p := List.mem_range.mp hr0_mem
      let q := divByLinear f (r0 : Int)
      have hq_len : q.length = d' + 1 := by
        dsimp only [q]; rw [divByLinear_length, hlen]; omega
      have hq_lead : ¬ ((p : Int) ∣ leadCoeff q) := by
        dsimp only [q]; rw [divByLinear_leadCoeff f (r0 : Int) (by omega)]; exact hlead
      have ih_q := ih q hq_len hq_lead
      have hsplit := filter_length_le_succ_of_split (List.range p) r0
        (fun r : Nat => decide ((p : Int) ∣ evalPoly q (r : Int)))
        (fun r : Nat => decide ((p : Int) ∣ evalPoly f (r : Int)))
        List.nodup_range
        (by
          intro r hr hfr
          simp only [decide_eq_true_eq] at hfr ⊢
          by_cases heq : r = r0
          · exact Or.inl heq
          · right
            have hr_lt : r < p := List.mem_range.mp hr
            have hsub := evalPoly_sub_eq_mul_divByLinear f (r : Int) (r0 : Int)
            have hdvd_diff : (p : Int) ∣ ((r : Int) - (r0 : Int)) * evalPoly q (r : Int) := by
              rw [← hsub]
              exact Int.dvd_sub hfr hr0_dvd
            rcases euclid_lemma_int hp hdvd_diff with hdiff | hqr
            · exfalso
              have hnat : p ∣ ((r : Int) - (r0 : Int)).natAbs := Int.ofNat_dvd_left.mp hdiff
              have hpos : 0 < ((r : Int) - (r0 : Int)).natAbs := by omega
              have hlt_abs : ((r : Int) - (r0 : Int)).natAbs < p := by omega
              have hle_abs : p ≤ ((r : Int) - (r0 : Int)).natAbs := Nat.le_of_dvd hpos hnat
              omega
            · exact hqr)
      omega
    · -- No root in List.range p -> filter is empty -> 0 ≤ d' + 1
      have hempty : (List.range p).filter (fun r : Nat => decide ((p : Int) ∣ evalPoly f (r : Int))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r hr htrue
        simp only [decide_eq_true_eq] at htrue
        exact hex ⟨r, hr, htrue⟩
      rw [hempty]; simp

theorem int_poly_roots_in_range_le_deg (d L : Nat) (f : IntPoly)
    (hlen : f.length = d + 1) (hlead : leadCoeff f ≠ 0) :
    ((List.range L).filter (fun x : Nat => decide (evalPoly f (x : Int) = 0))).length ≤ d := by
  induction d generalizing f with
  | zero =>
    cases f with
    | nil => simp at hlen
    | cons c cs =>
      cases cs with
      | nil =>
        have hempty : (List.range L).filter (fun x : Nat => decide (evalPoly [c] (x : Int) = 0)) = [] := by
          rw [List.filter_eq_nil_iff]; intro x _; simp [evalPoly]; exact hlead
        rw [hempty]; simp
      | cons _ _ => simp at hlen
  | succ d' ih =>
    by_cases hex : ∃ r0 ∈ List.range L, evalPoly f (r0 : Int) = 0
    · rcases hex with ⟨r0, _, hr0⟩
      let q := divByLinear f (r0 : Int)
      have hq_len : q.length = d' + 1 := by dsimp only [q]; rw [divByLinear_length, hlen]; omega
      have hq_lead : leadCoeff q ≠ 0 := by dsimp only [q]; rw [divByLinear_leadCoeff f (r0 : Int) (by omega)]; exact hlead
      have ih_q := ih q hq_len hq_lead
      have hsplit := filter_length_le_succ_of_split (List.range L) r0
        (fun x : Nat => decide (evalPoly q (x : Int) = 0))
        (fun x : Nat => decide (evalPoly f (x : Int) = 0))
        List.nodup_range
        (by
          intro x _ hfx
          simp only [decide_eq_true_eq] at hfx ⊢
          by_cases heq : x = r0
          · exact Or.inl heq
          · right
            have hsub := evalPoly_sub_eq_mul_divByLinear f (x : Int) (r0 : Int)
            rw [hfx, hr0, Int.sub_self] at hsub
            have hmul0 : ((x : Int) - (r0 : Int)) * evalPoly q (x : Int) = 0 := hsub.symm
            rcases Int.mul_eq_zero.mp hmul0 with hdiff | hqx
            · omega
            · exact hqx)
      omega
    · have hempty : (List.range L).filter (fun x : Nat => decide (evalPoly f (x : Int) = 0)) = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx htrue
        simp only [decide_eq_true_eq] at htrue; exact hex ⟨x, hx, htrue⟩
      rw [hempty]; simp

/-- Helper: `evalPoly f x ≡ evalPoly f (x % p) (mod p)`. -/
theorem evalPoly_mod_prime_iff (f : IntPoly) (p x : Nat) :
    ((p : Int) ∣ evalPoly f (x : Int)) ↔ ((p : Int) ∣ evalPoly f ((x % p : Nat) : Int)) := by
  have hsub := evalPoly_sub_eq_mul_divByLinear f (x : Int) ((x % p : Nat) : Int)
  have hdiv : (p : Int) ∣ ((x : Int) - ((x % p : Nat) : Int)) := by
    refine ⟨(x / p : Nat), ?_⟩
    have hnat : p * (x / p) + x % p = x := Nat.div_add_mod x p
    omega
  have hprod : (p : Int) ∣ ((x : Int) - ((x % p : Nat) : Int)) * evalPoly (divByLinear f ((x % p : Nat) : Int)) (x : Int) := by
    rcases hdiv with ⟨k, hk⟩
    refine ⟨k * evalPoly (divByLinear f ((x % p : Nat) : Int)) (x : Int), ?_⟩
    rw [hk]; grind
  rw [← hsub] at hprod
  constructor
  · intro h1
    have := Int.dvd_sub h1 hprod
    have heq : evalPoly f (x : Int) - (evalPoly f (x : Int) - evalPoly f ((x % p : Nat) : Int)) =
               evalPoly f ((x % p : Nat) : Int) := by grind
    rwa [heq] at this
  · intro h2
    have := Int.dvd_add hprod h2
    have heq : (evalPoly f (x : Int) - evalPoly f ((x % p : Nat) : Int)) + evalPoly f ((x % p : Nat) : Int) =
               evalPoly f (x : Int) := by grind
    rwa [heq] at this

theorem filter_length_le_sum_buckets {α β : Type} [DecidableEq β]
    (xs : List α) (bs : List β) (g : α → β) (P : α → Bool)
    (hcov : ∀ x ∈ xs, P x = true → g x ∈ bs) :
    (xs.filter P).length ≤ (bs.map (fun b => (xs.filter (fun x => g x == b)).length)).foldl (· + ·) 0 := by
  have hfold_add : ∀ (l : List Nat) (a : Nat), l.foldl (· + ·) a = a + l.foldl (· + ·) 0 := by
    intro l; induction l with
    | nil => intro a; simp
    | cons y ys ihy =>
      intro a; simp only [List.foldl_cons, Nat.zero_add]
      rw [ihy (a + y), ihy y]; omega
  induction xs with
  | nil => simp
  | cons a as ih =>
    have hsub := ih (fun x hx hp => hcov x (List.mem_cons_of_mem a hx) hp)
    by_cases hPa : P a = true
    · have hga : g a ∈ bs := hcov a (List.mem_cons_self ..) hPa
      have hlen_a : ((a :: as).filter P).length = (as.filter P).length + 1 := by
        simp [hPa]

      have hinc : ∀ (ys : List β), g a ∈ ys →
          (ys.map (fun b => (as.filter (fun x => g x == b)).length)).foldl (· + ·) 0 + 1 ≤
          (ys.map (fun b => ((a :: as).filter (fun x => g x == b)).length)).foldl (· + ·) 0 := by
        intro ys
        induction ys with
        | nil => intro h; simp at h
        | cons y yr ihy =>
          intro hmem
          simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
          rw [hfold_add _ ((as.filter (fun x => g x == y)).length),
              hfold_add _ (((a :: as).filter (fun x => g x == y)).length)]
          have hmon : ∀ (zs : List β),
              (zs.map (fun b => (as.filter (fun x => g x == b)).length)).foldl (· + ·) 0 ≤
              (zs.map (fun b => ((a :: as).filter (fun x => g x == b)).length)).foldl (· + ·) 0 := by
            intro zs; induction zs with
            | nil => simp
            | cons z zr ihz =>
              simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
              rw [hfold_add _ ((as.filter (fun x => g x == z)).length),
                  hfold_add _ (((a :: as).filter (fun x => g x == z)).length)]
              have hz_le : (as.filter (fun x => g x == z)).length ≤ ((a :: as).filter (fun x => g x == z)).length := by
                simp only [List.filter_cons]; cases (g a == z) <;> simp
              omega
          rcases List.mem_cons.mp hmem with rfl | hrest
          · have heq_y : ((a :: as).filter (fun x => g x == g a)).length = (as.filter (fun x => g x == g a)).length + 1 := by
              simp
            rw [heq_y]
            have hrest_le := hmon yr
            omega
          · have hrest_inc := ihy hrest
            have hy_le : (as.filter (fun x => g x == y)).length ≤ ((a :: as).filter (fun x => g x == y)).length := by
              simp only [List.filter_cons]; cases (g a == y) <;> simp
            omega
      have hstep := hinc bs hga
      rw [hlen_a]
      exact Nat.le_trans (Nat.add_le_add_right hsub 1) hstep
    · have hPf : P a = false := Bool.eq_false_iff.mpr hPa
      have hlen_a : ((a :: as).filter P).length = (as.filter P).length := by
        simp [hPf]
      rw [hlen_a]
      have hmon : ∀ (zs : List β),
          (zs.map (fun b => (as.filter (fun x => g x == b)).length)).foldl (· + ·) 0 ≤
          (zs.map (fun b => ((a :: as).filter (fun x => g x == b)).length)).foldl (· + ·) 0 := by
        intro zs; induction zs with
        | nil => simp
        | cons z zr ihz =>
          simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
          rw [hfold_add _ ((as.filter (fun x => g x == z)).length),
              hfold_add _ (((a :: as).filter (fun x => g x == z)).length)]
          have hz_le : (as.filter (fun x => g x == z)).length ≤ ((a :: as).filter (fun x => g x == z)).length := by
            simp only [List.filter_cons]; cases (g a == z) <;> simp
          omega
      exact Nat.le_trans hsub (hmon bs)

/-- Helper: sum of a list of numbers each `≤ B` is `≤ l.length * B`. -/
theorem foldl_add_le_mul (l : List Nat) (B : Nat) (h : ∀ x ∈ l, x ≤ B) :
    l.foldl (· + ·) 0 ≤ l.length * B := by
  have hfold_add : ∀ (xs : List Nat) (a : Nat), xs.foldl (· + ·) a = a + xs.foldl (· + ·) 0 := by
    intro xs; induction xs with
    | nil => intro a; simp
    | cons y ys ihy =>
      intro a; simp only [List.foldl_cons, Nat.zero_add]
      rw [ihy (a + y), ihy y]; omega
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
    rw [hfold_add]
    have ha := h a (List.mem_cons_self ..)
    have has := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    grind

theorem large_prime_poly_roots_in_box (d p X : Nat) (f : IntPoly)
    (hp : IsPrime p) (hX : 1 ≤ X) (hpX : X < p)
    (hlen : f.length = d + 1) (hlead : ¬ ((p : Int) ∣ leadCoeff f)) :
    ((List.range (2 * X + 1)).filter (fun x : Nat => decide ((p : Int) ∣ evalPoly f (x : Int)))).length ≤ 2 * d := by
  let roots := (List.range p).filter (fun r : Nat => decide ((p : Int) ∣ evalPoly f (r : Int)))
  have hcov : ∀ x ∈ List.range (2 * X + 1), decide ((p : Int) ∣ evalPoly f (x : Int)) = true → x % p ∈ roots := by
    intro x _ hx
    simp only [decide_eq_true_eq] at hx
    dsimp only [roots]
    rw [List.mem_filter]
    refine ⟨List.mem_range.mpr (Nat.mod_lt x (by omega)), ?_⟩
    simp only [decide_eq_true_eq]
    exact (evalPoly_mod_prime_iff f p x).mp hx
  have hbuck := filter_length_le_sum_buckets (List.range (2 * X + 1)) roots (fun x : Nat => x % p)
    (fun x : Nat => decide ((p : Int) ∣ evalPoly f (x : Int))) hcov
  have hle2 : ∀ b ∈ roots.map (fun r : Nat => ((List.range (2 * X + 1)).filter (fun x : Nat => x % p == r)).length), b ≤ 2 := by
    intro b hb
    rw [List.mem_map] at hb
    rcases hb with ⟨r, hr_mem, rfl⟩
    have hr_lt : r < p := List.mem_range.mp (List.mem_filter.mp hr_mem).1
    have hrmod : r % p = r := Nat.mod_eq_of_lt hr_lt
    have hcnt : ((List.range (2 * X + 1)).filter (fun x : Nat => x % p == r)).length =
                ThirdIntersection.CongruenceIntervals.countModInRange (2 * X + 1) p r := by
      unfold ThirdIntersection.CongruenceIntervals.countModInRange; rw [hrmod]
    rw [hcnt]
    have hbound := ThirdIntersection.CongruenceIntervals.congruence_interval_count_bound (2 * X + 1) p r (by omega)

    have hdiv1 : (2 * X + 1) / p ≤ 1 := by
      have : 2 * X + 1 < 2 * p := by omega
      exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
    omega
  have hsum := foldl_add_le_mul _ 2 hle2
  rw [List.length_map] at hsum
  have hlag : roots.length ≤ d := lagrange_roots_mod_prime_le_deg d p f hp hlen hlead
  omega

/-- Multivariate integer polynomial in `m` variables, represented recursively as `Z[x_1..x_{m-1}][x_m]`. -/
abbrev MultiPoly : Nat → Type
  | 0 => Int
  | m + 1 => List (MultiPoly m)

/-- Zero polynomial in `MultiPoly m`. -/
def multiZero : (m : Nat) → MultiPoly m
  | 0 => 0
  | _ + 1 => []

/-- Exact evaluation of `MultiPoly m` at a point `List Int` (padded with 0). -/
def evalMulti : {m : Nat} → MultiPoly m → List Int → Int
  | 0, c, _ => c
  | m + 1, f, [] => evalPoly (f.map (fun c => evalMulti (m := m) c [])) 0
  | m + 1, f, x :: xr => evalPoly (f.map (fun c => evalMulti (m := m) c xr)) x

/-- Leading coefficient polynomial in the outermost variable `x_{m+1}`. -/
def multiLead {m : Nat} : MultiPoly (m + 1) → MultiPoly m
  | [] => multiZero m
  | [c] => c
  | _ :: c :: cs => multiLead (c :: cs)

def HasDegBound : {m : Nat} → Nat → MultiPoly m → Prop
  | 0, _, c => c ≠ 0
  | m + 1, D, f =>
    ∃ (r : Nat), f.length = r + 1 ∧ r ≤ D ∧ HasDegBound (m := m) (D - r) (multiLead f)

/-- All points in the `m`-dimensional box `[0, L)^m`. -/
def boxPoints : Nat → Nat → List (List Int)
  | 0, _ => [[]]
  | m + 1, L => (List.range L).flatMap (fun x : Nat => (boxPoints m L).map (fun rest => (x : Int) :: rest))

theorem boxPoints_length (m L : Nat) : (boxPoints m L).length = L ^ m := by
  induction m with
  | zero => simp [boxPoints]
  | succ m' ih =>
    simp only [boxPoints, List.length_flatMap]
    have hmap : (List.range L).map (fun x : Nat => ((boxPoints m' L).map (fun rest => (x : Int) :: rest)).length) =
                List.replicate L (L ^ m') := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp [ih]
    rw [hmap]
    have hsum_rep : ∀ (a b : Nat), (List.replicate a b).sum = a * b := by
      intro a b; induction a with
      | zero => simp
      | succ a' iha => simp [List.replicate_succ, iha]; grind
    rw [hsum_rep, Nat.pow_succ, Nat.mul_comm]

/-- Convert `MultiPoly (m + 1)` evaluated at fixed `x' : List Int` to a univariate `IntPoly`. -/
def specializeOuter {m : Nat} (f : MultiPoly (m + 1)) (x' : List Int) : IntPoly :=
  f.map (fun c => evalMulti (m := m) c x')

theorem leadCoeff_specializeOuter {m : Nat} (f : MultiPoly (m + 1)) (x' : List Int) (hne : f ≠ []) :
    leadCoeff (specializeOuter f x') = evalMulti (m := m) (multiLead f) x' := by
  induction f with
  | nil => exact absurd rfl hne
  | cons c cs ih =>
    cases cs with
    | nil => simp [specializeOuter, leadCoeff, multiLead]
    | cons d ds =>
      change leadCoeff (evalMulti c x' :: specializeOuter (d :: ds) x') = evalMulti (multiLead (d :: ds)) x'
      have hspec_cons : specializeOuter (d :: ds) x' = evalMulti d x' :: specializeOuter ds x' := rfl
      rw [hspec_cons]
      simp only [leadCoeff]
      rw [← hspec_cons]
      exact ih (by simp)

/-- Helper: if `∀ a ∈ xs, f a ≤ g a` then `(xs.map f).sum ≤ (xs.map g).sum`. -/
theorem sum_map_le_sum_map {α : Type} (xs : List α) (f g : α → Nat) (h : ∀ a ∈ xs, f a ≤ g a) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

/-- Helper: swap order of Cartesian product `[0, L) × boxPoints m L` vs `boxPoints m L × [0, L)`. -/
theorem filter_boxPoints_succ_eq_sum_fibers (m L : Nat) (P : List Int → Bool) :
    ((boxPoints (m + 1) L).filter P).length =
      ((boxPoints m L).map (fun x' => ((List.range L).filter (fun x : Nat => P ((x : Int) :: x'))).length)).sum := by

  have hgen : ∀ (xs : List Nat) (ys : List (List Int)),
      ((xs.flatMap (fun x : Nat => ys.map (fun y => (x : Int) :: y))).filter P).length =
        (ys.map (fun y => (xs.filter (fun x : Nat => P ((x : Int) :: y))).length)).sum := by
    intro xs
    induction xs with
    | nil =>
      intro ys; simp only [List.flatMap_nil, List.filter_nil, List.length_nil]
      induction ys with
      | nil => simp
      | cons y yr ihy => simp only [List.map_cons, List.sum_cons, Nat.zero_add]; exact ihy
    | cons x xr ihx =>
      intro ys
      simp only [List.flatMap_cons, List.filter_append, List.length_append, ihx ys]
      clear ihx
      induction ys with
      | nil => simp
      | cons y yr ihy =>
        simp only [List.map_cons, List.sum_cons]
        have hhead1 : (List.filter P (((x : Int) :: y) :: yr.map (fun y => (x : Int) :: y))).length =
                      (if P ((x : Int) :: y) = true then 1 else 0) + (List.filter P (yr.map (fun y => (x : Int) :: y))).length := by
          simp only [List.filter_cons]; cases P ((x : Int) :: y) <;> simp <;> omega
        have hhead2 : ((x :: xr).filter (fun z : Nat => P ((z : Int) :: y))).length =
                      (if P ((x : Int) :: y) = true then 1 else 0) + (xr.filter (fun z : Nat => P ((z : Int) :: y))).length := by
          simp only [List.filter_cons]; cases P ((x : Int) :: y) <;> simp <;> omega
        rw [hhead1, hhead2]; omega
  exact hgen (List.range L) (boxPoints m L)

theorem schwartz_zippel_box_bound (m D L : Nat) (R : MultiPoly m)
    (hdeg : HasDegBound D R) :
    ((boxPoints m L).filter (fun x' => decide (evalMulti R x' = 0))).length ≤ D * L ^ (m - 1) := by
  induction m generalizing D with
  | zero =>
    have hne : evalMulti (m := 0) R [] ≠ 0 := hdeg
    simp [boxPoints, hne]
  | succ m' ih =>
    rcases hdeg with ⟨r, hlen, hrD, hlead_deg⟩
    rw [filter_boxPoints_succ_eq_sum_fibers]

    have hfib : ∀ x' ∈ boxPoints m' L,
        ((List.range L).filter (fun x : Nat => decide (evalMulti R ((x : Int) :: x') = 0))).length ≤
          (if evalMulti (multiLead R) x' = 0 then L else r) := by
      intro x' _
      by_cases hz : evalMulti (multiLead R) x' = 0
      · simp only [hz, ite_true]
        have hle := List.length_filter_le (fun x : Nat => decide (evalMulti R ((x : Int) :: x') = 0)) (List.range L)
        simpa [List.length_range] using hle
      · simp only [hz, ite_false]
        have hspec_len : (specializeOuter R x').length = r + 1 := by
          unfold specializeOuter; rw [List.length_map, hlen]
        have hspec_lead : leadCoeff (specializeOuter R x') ≠ 0 := by
          rw [leadCoeff_specializeOuter R x' (by intro h; simp [h] at hlen)]; exact hz
        exact int_poly_roots_in_range_le_deg r L (specializeOuter R x') hspec_len hspec_lead
    have hsum1 := sum_map_le_sum_map (boxPoints m' L) _ _ hfib

    have hsplit_sum : ∀ (ys : List (List Int)),
        (ys.map (fun x' => if evalMulti (multiLead R) x' = 0 then L else r)).sum ≤
          L * (ys.filter (fun x' => decide (evalMulti (multiLead R) x' = 0))).length + r * ys.length := by
      intro ys; induction ys with
      | nil => simp
      | cons y yr ihy =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
        by_cases hz : evalMulti (multiLead R) y = 0
        · simp only [hz, ite_true, decide_true, List.length_cons]; grind
        · simp only [hz, ite_false]; grind
    have hsum2 := hsplit_sum (boxPoints m' L)
    have hih := ih (D - r) (multiLead R) hlead_deg
    rw [boxPoints_length] at hsum2

    cases m' with
    | zero =>
      have h0 : ((boxPoints 0 L).filter (fun x' => decide (evalMulti (multiLead R) x' = 0))).length = 0 := by
        have hne : evalMulti (m := 0) (multiLead R) [] ≠ 0 := hlead_deg
        simp [boxPoints, hne]
      rw [h0] at hsum2
      simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_zero, Nat.zero_add, Nat.mul_one] at hsum2 ⊢
      exact Nat.le_trans hsum1 (Nat.le_trans hsum2 hrD)
    | succ m'' =>
      simp only [Nat.add_sub_cancel] at hih ⊢
      have hLmul : L * ((boxPoints (m'' + 1) L).filter (fun x' => decide (evalMulti (multiLead R) x' = 0))).length
                   ≤ L * ((D - r) * L ^ m'') := Nat.mul_le_mul_left L hih
      have hpow : L * L ^ m'' = L ^ (m'' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hcomb : L * ((D - r) * L ^ m'') + r * L ^ (m'' + 1) = D * L ^ (m'' + 1) := by
        calc L * ((D - r) * L ^ m'') + r * L ^ (m'' + 1)
            = (D - r) * (L * L ^ m'') + r * L ^ (m'' + 1) := by grind
          _ = (D - r) * L ^ (m'' + 1) + r * L ^ (m'' + 1) := by rw [hpow]
          _ = ((D - r) + r) * L ^ (m'' + 1) := by rw [← Nat.add_mul]
          _ = D * L ^ (m'' + 1) := by congr 1; omega
      exact Nat.le_trans hsum1 (Nat.le_trans hsum2 (by omega))

def isPrimeBool (p : Nat) : Bool :=
  decide (2 ≤ p) && ((List.range p).all (fun d => decide (d < 2) || decide (¬ (d ∣ p))))

theorem isPrimeBool_eq_true_iff (p : Nat) : isPrimeBool p = true ↔ IsPrime p := by
  unfold isPrimeBool IsPrime
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨h2, hall⟩
    refine ⟨h2, fun d hd => ?_⟩
    by_cases hdp : d = p
    · exact Or.inr hdp
    · have hle : d ≤ p := Nat.le_of_dvd (by omega) hd
      have hlt : d < p := by omega
      rcases hall d hlt with hd2 | hnd
      · have hd0 : d ≠ 0 := by intro h0; rw [h0] at hd; rcases hd with ⟨k, hk⟩; simp at hk; omega
        omega
      · exact absurd hd hnd
  · rintro ⟨h2, hprim⟩
    refine ⟨h2, fun d hdlt => ?_⟩
    by_cases hd2 : d < 2
    · exact Or.inl hd2
    · right; intro hd
      rcases hprim d hd with h1 | heq <;> omega

/-- Helper: filtering a `Nodup` list preserves `Nodup`. -/
theorem nodup_filter {α : Type} (P : α → Bool) {l : List α} (h : l.Nodup) : (l.filter P).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at h
    have hsub := ih h.2
    simp only [List.filter_cons]
    cases hP : P a
    · simp only [Bool.false_eq_true, ite_false]; exact hsub
    · simp only [ite_true]; rw [List.nodup_cons]
      refine ⟨fun hmem => h.1 (List.mem_filter.mp hmem).1, hsub⟩

/-- Explicit finite list of ALL primes `p > X` dividing a nonzero integer `R`. -/
def largePrimesDividing (X : Nat) (R : Int) : List Nat :=
  (List.range (R.natAbs + 1)).filter (fun p => decide (X < p) && isPrimeBool p && decide ((p : Int) ∣ R))

theorem largePrimesDividing_nodup (X : Nat) (R : Int) : (largePrimesDividing X R).Nodup :=
  nodup_filter _ List.nodup_range

theorem mem_largePrimesDividing_iff {X p : Nat} {R : Int} (hR : R ≠ 0) :
    p ∈ largePrimesDividing X R ↔ (X < p ∧ IsPrime p ∧ (p : Int) ∣ R) := by
  unfold largePrimesDividing
  rw [List.mem_filter, List.mem_range]
  simp only [Bool.and_eq_true, decide_eq_true_eq, isPrimeBool_eq_true_iff]
  constructor
  · rintro ⟨_, ⟨hXp, hp⟩, hdvd⟩; exact ⟨hXp, hp, hdvd⟩
  · rintro ⟨hXp, hp, hdvd⟩
    have hle : p ≤ R.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hR) (Int.ofNat_dvd_left.mp hdvd)
    exact ⟨by omega, ⟨hXp, hp⟩, hdvd⟩

/-- Helper: union-bound length of a list filtered by `∃ p ∈ ps, Q p x`. -/
theorem filter_any_length_le_sum {α β : Type} (xs : List α) (ps : List β) (Q : β → α → Bool) :
    (xs.filter (fun x => ps.any (fun p => Q p x))).length ≤
      (ps.map (fun p => (xs.filter (fun x => Q p x)).length)).sum := by
  induction ps with
  | nil => simp
  | cons p qs ih =>
    have hstep : (xs.filter (fun x => (p :: qs).any (fun q => Q q x))).length ≤
                 (xs.filter (fun x => Q p x)).length + (xs.filter (fun x => qs.any (fun q => Q q x))).length := by
      clear ih
      induction xs with
      | nil => simp
      | cons a as iha =>
        have hhead : (p :: qs).any (fun q => Q q a) = (Q p a || qs.any (fun q => Q q a)) := List.any_cons
        rw [List.filter_cons, List.filter_cons, List.filter_cons, hhead]
        cases h1 : Q p a <;> cases h2 : qs.any (fun q => Q q a) <;>
          simp only [Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons] <;> omega
    simp only [List.map_cons, List.sum_cons]
    omega

theorem bhargava_large_prime_geometric_sieve_p_gt_X
    (m d1 D K X : Nat) (f1 f2 : MultiPoly (m + 1)) (R : MultiPoly m)
    (Hit : List Int → Bool)
    (hX : 1 ≤ X)
    (hf1_len : f1.length = d1 + 1)
    (hf1_monic : ∀ x' : List Int, evalMulti (multiLead f1) x' = 1)
    (hR_deg : HasDegBound D R)
    (hR_size : ∀ x' ∈ boxPoints m (2 * X + 1), (evalMulti R x').natAbs ≤ X ^ K)
    (hR_elim : ∀ (x' : List Int) (xn : Int) (p : Nat), IsPrime p →
      (p : Int) ∣ evalMulti f1 (xn :: x') → (p : Int) ∣ evalMulti f2 (xn :: x') → (p : Int) ∣ evalMulti R x')
    (hHit_sound : ∀ (x' : List Int) (xn : Int), Hit (xn :: x') = true →
      ∃ p : Nat, X < p ∧ IsPrime p ∧ (p : Int) ∣ evalMulti f1 (xn :: x') ∧ (p : Int) ∣ evalMulti f2 (xn :: x')) :
    ((boxPoints (m + 1) (2 * X + 1)).filter Hit).length ≤ (D + 2 * d1 * K) * (2 * X + 1) ^ m := by
  let L := 2 * X + 1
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
          have hpR : (p : Int) ∣ evalMulti R x' := hR_elim x' (x : Int) p hp hf1 hf2
          rw [List.any_eq_true]
          exact ⟨p, (mem_largePrimesDividing_iff hz).mpr ⟨hXp, hp, hpR⟩, by simp [hf1]⟩
        generalize List.range L = xs at hsub ⊢
        induction xs with
        | nil => simp
        | cons a as iha =>
          have h1 := iha (fun y hy => hsub y (List.mem_cons_of_mem a hy))
          simp only [List.filter_cons]
          cases hha : Hit ((a : Int) :: x')
          · cases hpa : ps.any (fun p => decide ((p : Int) ∣ evalMulti f1 ((a : Int) :: x'))) <;> simp <;> omega
          · rw [hsub a (List.mem_cons_self ..) hha]; simp; omega
      have hunion := filter_any_length_le_sum (List.range L) ps (fun p (x : Nat) => decide ((p : Int) ∣ evalMulti f1 ((x : Int) :: x')))

      have hper_p : ∀ p ∈ ps,
          ((List.range L).filter (fun x : Nat => decide ((p : Int) ∣ evalMulti f1 ((x : Int) :: x')))).length ≤ 2 * d1 := by
        intro p hp_mem
        rcases (mem_largePrimesDividing_iff hz).mp hp_mem with ⟨hXp, hp, _⟩
        have hspec_len : (specializeOuter f1 x').length = d1 + 1 := by
          unfold specializeOuter; rw [List.length_map, hf1_len]
        have hspec_lead : ¬ ((p : Int) ∣ leadCoeff (specializeOuter f1 x')) := by
          rw [leadCoeff_specializeOuter f1 x' (by intro h; simp [h] at hf1_len), hf1_monic x']
          intro h1
          have hle1 : p ≤ 1 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp h1)
          have := hp.1; omega
        exact large_prime_poly_roots_in_box d1 p X (specializeOuter f1 x') hp hX hXp hspec_len hspec_lead
      have hps_sum : (ps.map (fun p : Nat => ((List.range L).filter (fun x : Nat => decide ((p : Int) ∣ evalMulti f1 ((x : Int) :: x')))).length)).sum
                     ≤ ps.length * (2 * d1) := by
        have hle_const : ∀ p ∈ ps, ((List.range L).filter (fun x : Nat => decide ((p : Int) ∣ evalMulti f1 ((x : Int) :: x')))).length ≤ 2 * d1 := hper_p
        have hsum_c : (ps.map (fun p : Nat => ((List.range L).filter (fun x : Nat => decide ((p : Int) ∣ evalMulti f1 ((x : Int) :: x')))).length)).sum
                      ≤ (ps.map (fun _ => 2 * d1)).sum := sum_map_le_sum_map ps _ _ hle_const
        have hrep : (ps.map (fun _ => 2 * d1)).sum = ps.length * (2 * d1) := by
          clear hsum_c hle_const hper_p hunion hmono
          induction ps with
          | nil => simp
          | cons _ qs ihq => simp [ihq]; grind
        omega

      have hps_len : ps.length ≤ K :=
        large_prime_divisors_count_le hX hz (hR_size x' hx') (largePrimesDividing_nodup X (evalMulti R x'))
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
               ≤ D + 2 * d1 * K := by
      exact Nat.le_trans hsum1 (Nat.le_trans hsum2 (by omega))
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

/-- Univariate polynomial Horner evaluation over an arbitrary `CommRing R`. -/
def evalPolyR {R : Type} [CommRing R] : List R → R → R
  | [], _ => 0
  | c :: cs, t => c + t * evalPolyR cs t

/-- Leading coefficient of a univariate polynomial over `CommRing R`. -/
def leadCoeffR {R : Type} [CommRing R] : List R → R
  | [] => 0
  | [c] => c
  | _ :: c :: cs => leadCoeffR (c :: cs)

/-- `i`-th coefficient of a univariate polynomial over `CommRing R` (`0` past degree). -/
def coeffR {R : Type} [CommRing R] : List R → Nat → R
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, i + 1 => coeffR cs i

def mkPoly {α : Type} : (n : Nat) → (Nat → α) → List α
  | 0, _ => []
  | n + 1, g => g 0 :: mkPoly n (fun i => g (i + 1))

theorem mkPoly_length {α : Type} (n : Nat) (g : Nat → α) : (mkPoly n g).length = n := by
  induction n generalizing g with
  | zero => rfl
  | succ n' ih => simp only [mkPoly, List.length_cons, ih]

theorem coeffR_mkPoly {R : Type} [CommRing R] (n : Nat) (g : Nat → R) (i : Nat) (hi : i < n) :
    coeffR (mkPoly n g) i = g i := by
  induction n generalizing g i with
  | zero => omega
  | succ n' ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih (fun j => g (j + 1)) i' (by omega)

/-- Finite sum `∑_{i < n} g i` in any `CommRing R`. -/
def sumRange {R : Type} [CommRing R] : Nat → (Nat → R) → R
  | 0, _ => 0
  | n + 1, g => sumRange n g + g n

theorem sumRange_congr {R : Type} [CommRing R] (n : Nat) (g h : Nat → R)
    (heq : ∀ i, i < n → g i = h i) : sumRange n g = sumRange n h := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    simp only [sumRange]
    rw [ih (fun i hi => heq i (by omega)), heq n' (by omega)]

theorem sumRange_succ_shift {R : Type} [CommRing R] (n : Nat) (g : Nat → R) :
    sumRange (n + 1) g = g 0 + sumRange n (fun i => g (i + 1)) := by
  induction n with
  | zero => simp only [sumRange]; grind
  | succ n' ih =>
    change sumRange (n' + 1) g + g (n' + 1) = g 0 + (sumRange n' (fun i => g (i + 1)) + g (n' + 1))
    rw [ih]; grind

theorem mul_sumRange {R : Type} [CommRing R] (a : R) (n : Nat) (g : Nat → R) :
    a * sumRange n g = sumRange n (fun i => a * g i) := by
  induction n with
  | zero => simp only [sumRange]; grind
  | succ n' ih => simp only [sumRange]; rw [← ih]; grind

theorem sumRange_sub {R : Type} [CommRing R] (n : Nat) (g h : Nat → R) :
    sumRange n g - sumRange n h = sumRange n (fun i => g i - h i) := by
  induction n with
  | zero => simp only [sumRange]; grind
  | succ n' ih => simp only [sumRange]; rw [← ih]; grind

theorem evalPolyR_eq_sumRange {R : Type} [CommRing R] (f : List R) (t : R) :
    evalPolyR f t = sumRange f.length (fun i => coeffR f i * t ^ i) := by
  induction f with
  | nil => simp [evalPolyR, sumRange]
  | cons c cs ih =>
    simp only [evalPolyR, List.length_cons]
    rw [ih, sumRange_succ_shift, mul_sumRange]
    have h0 : coeffR (c :: cs) 0 * t ^ 0 = c := by simp only [coeffR]; grind
    rw [h0]
    congr 1
    apply sumRange_congr
    intro i _
    simp only [coeffR]
    have hp : t ^ (i + 1) = t ^ i * t := by grind
    rw [hp]; grind

theorem leadCoeffR_eq_coeffR {R : Type} [CommRing R] (f : List R) (hne : f ≠ []) :
    leadCoeffR f = coeffR f (f.length - 1) := by
  induction f with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b bs =>
      simp only [leadCoeffR, List.length_cons, Nat.add_sub_cancel]
      have hsub := ih (by simp)
      simp only [List.length_cons, Nat.add_sub_cancel] at hsub
      exact hsub

def pseudoStepR {R : Type} [CommRing R] (A B : List R) : List R :=
  let shift := A.length - B.length
  mkPoly (A.length - 1) (fun i =>
    leadCoeffR B * coeffR A i - leadCoeffR A * (if i < shift then 0 else coeffR B (i - shift)))

theorem pseudoStepR_length {R : Type} [CommRing R] (A B : List R) :
    (pseudoStepR A B).length = A.length - 1 := by
  unfold pseudoStepR; exact mkPoly_length _ _

theorem evalPolyR_pseudoStepR {R : Type} [CommRing R] (A B : List R) (t : R)
    (hB : 1 ≤ B.length) (hle : B.length ≤ A.length) :
    evalPolyR (pseudoStepR A B) t =
      leadCoeffR B * evalPolyR A t - leadCoeffR A * t ^ (A.length - B.length) * evalPolyR B t := by
  have hAne : A ≠ [] := by intro h; rw [h] at hle; simp only [List.length_nil] at hle; omega
  have hBne : B ≠ [] := by intro h; rw [h] at hB; simp at hB
  let a := A.length - 1
  let b := B.length - 1
  let k := A.length - B.length
  have ha_eq : A.length = a + 1 := by omega
  have hb_eq : B.length = b + 1 := by omega
  have hkb : k + b = a := by omega

  have hA : evalPolyR A t = sumRange a (fun i => coeffR A i * t ^ i) + leadCoeffR A * t ^ a := by
    rw [evalPolyR_eq_sumRange, ha_eq, sumRange, leadCoeffR_eq_coeffR A hAne]
  have hB_ev : evalPolyR B t = sumRange b (fun j => coeffR B j * t ^ j) + leadCoeffR B * t ^ b := by
    rw [evalPolyR_eq_sumRange, hb_eq, sumRange, leadCoeffR_eq_coeffR B hBne]

  have hshift_sum : ∀ (m : Nat),
      sumRange (k + m) (fun i => (if i < k then 0 else coeffR B (i - k)) * t ^ i) =
      t ^ k * sumRange m (fun j => coeffR B j * t ^ j) := by
    intro m; induction m with
    | zero =>
      simp only [Nat.add_zero, sumRange]
      have hzero : ∀ (n : Nat), n ≤ k →
          sumRange n (fun i => (if i < k then (0 : R) else coeffR B (i - k)) * t ^ i) = 0 := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ n' ihn =>
          intro hnk
          have hlt : n' < k := by omega
          simp only [sumRange, hlt, ite_true]
          rw [ihn (by omega)]; grind
      rw [hzero k (Nat.le_refl k)]; grind
    | succ m' ihm =>
      have hadd : k + (m' + 1) = (k + m') + 1 := by omega
      rw [hadd, sumRange, ihm]
      simp only [sumRange]
      have hnotlt : ¬ (k + m' < k) := by omega
      simp only [hnotlt, ite_false, Nat.add_sub_cancel_left]
      have hpow : t ^ (k + m') = t ^ k * t ^ m' := by grind
      rw [hpow]; grind

  rw [evalPolyR_eq_sumRange, pseudoStepR_length]
  have hlhs : sumRange a (fun i => coeffR (pseudoStepR A B) i * t ^ i) =
      sumRange a (fun i => leadCoeffR B * (coeffR A i * t ^ i) -
                           (leadCoeffR A * ((if i < k then 0 else coeffR B (i - k)) * t ^ i))) := by
    apply sumRange_congr
    intro i hi
    have hc : coeffR (pseudoStepR A B) i =
        leadCoeffR B * coeffR A i - leadCoeffR A * (if i < k then 0 else coeffR B (i - k)) := by
      unfold pseudoStepR
      exact coeffR_mkPoly a _ i hi
    rw [hc]; grind
  rw [hlhs, ← sumRange_sub, ← mul_sumRange, ← mul_sumRange, ← hkb, hshift_sum b]
  rw [hA, hB_ev, ← hkb]
  have hpow_ab : t ^ k * t ^ b = t ^ (k + b) := by grind
  calc leadCoeffR B * sumRange (k + b) (fun i => coeffR A i * t ^ i) -
       leadCoeffR A * (t ^ k * sumRange b (fun j => coeffR B j * t ^ j))
      = leadCoeffR B * (sumRange (k + b) (fun i => coeffR A i * t ^ i) + leadCoeffR A * t ^ (k + b)) -
        leadCoeffR A * t ^ k * (sumRange b (fun j => coeffR B j * t ^ j) + leadCoeffR B * t ^ b) +
        leadCoeffR A * leadCoeffR B * (t ^ k * t ^ b - t ^ (k + b)) := by grind
    _ = leadCoeffR B * (sumRange (k + b) (fun i => coeffR A i * t ^ i) + leadCoeffR A * t ^ (k + b)) -
        leadCoeffR A * t ^ k * (sumRange b (fun j => coeffR B j * t ^ j) + leadCoeffR B * t ^ b) := by rw [hpow_ab]; grind

def pseudoElimR {R : Type} [CommRing R] (A B : List R) : R :=
  match A, B with
  | [], _ => 0
  | _, [] => 0
  | [c], _ => c
  | _, [c] => c
  | a0 :: a1 :: as, b0 :: b1 :: bs =>
    if (b0 :: b1 :: bs).length ≤ (a0 :: a1 :: as).length then
      pseudoElimR (pseudoStepR (a0 :: a1 :: as) (b0 :: b1 :: bs)) (b0 :: b1 :: bs)
    else
      pseudoElimR (a0 :: a1 :: as) (pseudoStepR (b0 :: b1 :: bs) (a0 :: a1 :: as))
termination_by A.length + B.length
decreasing_by
  · simp only [pseudoStepR_length, List.length_cons]; omega
  · simp only [pseudoStepR_length, List.length_cons]; omega

theorem pseudoElimR_bezout_specZ {R : Type} [CommRing R] (A B : List R) (t : R) :
    ∃ U V : R, U * evalPolyR A t + V * evalPolyR B t = pseudoElimR A B := by

  have hgen : ∀ (N : Nat) (A B : List R), A.length + B.length ≤ N →
      ∃ U V : R, U * evalPolyR A t + V * evalPolyR B t = pseudoElimR A B := by
    intro N
    induction N with
    | zero =>
      intro A B hN
      cases A with
      | nil => refine ⟨0, 0, ?_⟩; simp only [pseudoElimR, evalPolyR]; grind
      | cons _ _ => simp at hN
    | succ N' ih =>
      intro A B hN
      cases A with
      | nil => refine ⟨0, 0, ?_⟩; simp only [pseudoElimR, evalPolyR]; grind
      | cons a0 ar =>
        cases B with
        | nil => refine ⟨0, 0, ?_⟩; simp only [pseudoElimR, evalPolyR]; grind
        | cons b0 br =>
          cases ar with
          | nil =>
            refine ⟨1, 0, ?_⟩
            simp only [pseudoElimR, evalPolyR]; grind
          | cons a1 as =>
            cases br with
            | nil =>
              refine ⟨0, 1, ?_⟩
              simp only [pseudoElimR, evalPolyR]; grind
            | cons b1 bs =>
              let A' := a0 :: a1 :: as
              let B' := b0 :: b1 :: bs
              by_cases hle : B'.length ≤ A'.length
              · have hunf : pseudoElimR A' B' = pseudoElimR (pseudoStepR A' B') B' := by
                  rw [pseudoElimR]
                  simp only [A', B', hle, ite_true]
                rw [hunf]
                have hlt : (pseudoStepR A' B').length + B'.length ≤ N' := by
                  rw [pseudoStepR_length]; simp only [A', B', List.length_cons] at hN ⊢; omega
                rcases ih (pseudoStepR A' B') B' hlt with ⟨u, v, huv⟩
                have hstep := evalPolyR_pseudoStepR A' B' t (by simp [B']) hle
                rw [hstep] at huv
                refine ⟨u * leadCoeffR B', v - u * leadCoeffR A' * t ^ (A'.length - B'.length), ?_⟩
                rw [← huv]; grind
              · have hle2 : A'.length ≤ B'.length := by omega
                have hunf : pseudoElimR A' B' = pseudoElimR A' (pseudoStepR B' A') := by
                  rw [pseudoElimR]
                  simp only [A', B', hle, ite_false]
                rw [hunf]
                have hlt : A'.length + (pseudoStepR B' A').length ≤ N' := by
                  rw [pseudoStepR_length]; simp only [A', B', List.length_cons] at hN ⊢; omega
                rcases ih A' (pseudoStepR B' A') hlt with ⟨u, v, huv⟩
                have hstep := evalPolyR_pseudoStepR B' A' t (by simp [A']) hle2
                rw [hstep] at huv
                refine ⟨u - v * leadCoeffR B' * t ^ (B'.length - A'.length), v * leadCoeffR A', ?_⟩
                rw [← huv]; grind
  exact hgen (A.length + B.length) A B (Nat.le_refl _)

/-- Helper: `evalPolyR` over `Int` agrees identically with `evalPoly`. -/
theorem evalPolyR_int_eq_evalPoly (f : IntPoly) (t : Int) : evalPolyR f t = evalPoly f t := by
  induction f with
  | nil => rfl
  | cons c cs ih => simp only [evalPolyR, evalPoly, ih]

/-- Generic list-polynomial operations for structural ring recursion on `MultiPoly m`. -/
def polyAddWith {α : Type} (add : α → α → α) : List α → List α → List α
  | [], q => q
  | p, [] => p
  | c :: cs, d :: ds => add c d :: polyAddWith add cs ds

def polyScaleWith {α : Type} (mul : α → α → α) (a : α) : List α → List α
  | [] => []
  | c :: cs => mul a c :: polyScaleWith mul a cs

def polyMulWith {α : Type} (zero : α) (add mul : α → α → α) : List α → List α → List α
  | [], _ => []
  | c :: cs, q => polyAddWith add (polyScaleWith mul c q) (zero :: polyMulWith zero add mul cs q)

theorem evalPoly_polyAddWith {α : Type} (ev : α → Int) (add : α → α → α)
    (hadd : ∀ a b, ev (add a b) = ev a + ev b) (p q : List α) (x : Int) :
    evalPoly ((polyAddWith add p q).map ev) x = evalPoly (p.map ev) x + evalPoly (q.map ev) x := by
  induction p generalizing q with
  | nil => simp [polyAddWith, evalPoly]
  | cons c cs ih =>
    cases q with
    | nil => simp [polyAddWith, evalPoly]
    | cons d ds =>
      simp only [polyAddWith, List.map_cons, evalPoly, hadd, ih ds]; grind

theorem evalPoly_polyScaleWith {α : Type} (ev : α → Int) (mul : α → α → α)
    (hmul : ∀ a b, ev (mul a b) = ev a * ev b) (a : α) (q : List α) (x : Int) :
    evalPoly ((polyScaleWith mul a q).map ev) x = ev a * evalPoly (q.map ev) x := by
  induction q with
  | nil => simp [polyScaleWith, evalPoly]
  | cons c cs ih =>
    simp only [polyScaleWith, List.map_cons, evalPoly, hmul, ih]; grind

theorem evalPoly_polyMulWith {α : Type} (ev : α → Int) (zero : α) (add mul : α → α → α)
    (hzero : ev zero = 0) (hadd : ∀ a b, ev (add a b) = ev a + ev b)
    (hmul : ∀ a b, ev (mul a b) = ev a * ev b) (p q : List α) (x : Int) :
    evalPoly ((polyMulWith zero add mul p q).map ev) x = evalPoly (p.map ev) x * evalPoly (q.map ev) x := by
  induction p with
  | nil => simp [polyMulWith, evalPoly]
  | cons c cs ih =>
    simp only [polyMulWith]
    rw [evalPoly_polyAddWith ev add hadd, evalPoly_polyScaleWith ev mul hmul]
    simp only [List.map_cons, evalPoly, hzero, ih]; grind

def multiAdd : {m : Nat} → MultiPoly m → MultiPoly m → MultiPoly m
  | 0, a, b => a + b
  | m + 1, p, q => polyAddWith (multiAdd (m := m)) p q

def multiNeg : {m : Nat} → MultiPoly m → MultiPoly m
  | 0, a => -a
  | m + 1, p => p.map (multiNeg (m := m))

def multiSub {m : Nat} (p q : MultiPoly m) : MultiPoly m :=
  multiAdd p (multiNeg q)

def multiMul : {m : Nat} → MultiPoly m → MultiPoly m → MultiPoly m
  | 0, a, b => a * b
  | m + 1, p, q => polyMulWith (multiZero m) (multiAdd (m := m)) (multiMul (m := m)) p q

theorem evalMulti_multiZero (m : Nat) (xs : List Int) : evalMulti (multiZero m) xs = 0 := by
  cases m with
  | zero => rfl
  | succ m' => cases xs <;> rfl

theorem evalMulti_multiAdd : ∀ {m : Nat} (p q : MultiPoly m) (xs : List Int),
    evalMulti (multiAdd p q) xs = evalMulti p xs + evalMulti q xs
  | 0, _, _, _ => rfl
  | m + 1, p, q, [] =>
    evalPoly_polyAddWith (fun c => evalMulti (m := m) c []) (multiAdd (m := m))
      (fun a b => evalMulti_multiAdd a b []) p q 0
  | m + 1, p, q, x :: xr =>
    evalPoly_polyAddWith (fun c => evalMulti (m := m) c xr) (multiAdd (m := m))
      (fun a b => evalMulti_multiAdd a b xr) p q x

theorem evalPoly_map_neg {α : Type} (ev : α → Int) (neg : α → α)
    (hneg : ∀ a, ev (neg a) = -ev a) (p : List α) (x : Int) :
    evalPoly ((p.map neg).map ev) x = -evalPoly (p.map ev) x := by
  induction p with
  | nil => simp [evalPoly]
  | cons c cs ih => simp only [List.map_cons, evalPoly, hneg, ih]; grind

theorem evalMulti_multiNeg : ∀ {m : Nat} (p : MultiPoly m) (xs : List Int),
    evalMulti (multiNeg p) xs = -evalMulti p xs
  | 0, _, _ => rfl
  | m + 1, p, [] =>
    evalPoly_map_neg (fun c => evalMulti (m := m) c []) (multiNeg (m := m))
      (fun a => evalMulti_multiNeg a []) p 0
  | m + 1, p, x :: xr =>
    evalPoly_map_neg (fun c => evalMulti (m := m) c xr) (multiNeg (m := m))
      (fun a => evalMulti_multiNeg a xr) p x

theorem evalMulti_multiSub {m : Nat} (p q : MultiPoly m) (xs : List Int) :
    evalMulti (multiSub p q) xs = evalMulti p xs - evalMulti q xs := by
  unfold multiSub
  rw [evalMulti_multiAdd, evalMulti_multiNeg]; grind

theorem evalMulti_multiMul : ∀ {m : Nat} (p q : MultiPoly m) (xs : List Int),
    evalMulti (multiMul p q) xs = evalMulti p xs * evalMulti q xs
  | 0, _, _, _ => rfl
  | m + 1, p, q, [] =>
    evalPoly_polyMulWith (fun c => evalMulti (m := m) c []) (multiZero m)
      (multiAdd (m := m)) (multiMul (m := m))
      (evalMulti_multiZero m [])
      (fun a b => evalMulti_multiAdd a b [])
      (fun a b => evalMulti_multiMul a b []) p q 0
  | m + 1, p, q, x :: xr =>
    evalPoly_polyMulWith (fun c => evalMulti (m := m) c xr) (multiZero m)
      (multiAdd (m := m)) (multiMul (m := m))
      (evalMulti_multiZero m xr)
      (fun a b => evalMulti_multiAdd a b xr)
      (fun a b => evalMulti_multiMul a b xr) p q x

/-- `i`-th outer coefficient of `f : MultiPoly (m + 1)`. -/
def multiCoeff {m : Nat} : MultiPoly (m + 1) → Nat → MultiPoly m
  | [], _ => multiZero m
  | c :: _, 0 => c
  | _ :: cs, i + 1 => multiCoeff cs i

theorem evalMulti_multiCoeff {m : Nat} (f : MultiPoly (m + 1)) (i : Nat) (x' : List Int) :
    evalMulti (multiCoeff f i) x' = coeffR (specializeOuter f x') i := by
  induction f generalizing i with
  | nil => simp [multiCoeff, specializeOuter, coeffR, evalMulti_multiZero]
  | cons c cs ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i'

def multiPseudoStep {m : Nat} (A B : MultiPoly (m + 1)) : MultiPoly (m + 1) :=
  let shift := A.length - B.length
  mkPoly (A.length - 1) (fun i =>
    multiSub (multiMul (multiLead B) (multiCoeff A i))
             (multiMul (multiLead A) (if i < shift then multiZero m else multiCoeff B (i - shift))))

theorem multiPseudoStep_length {m : Nat} (A B : MultiPoly (m + 1)) :
    (multiPseudoStep A B).length = A.length - 1 := by
  unfold multiPseudoStep; exact mkPoly_length _ _

theorem specializeOuter_mkPoly {m : Nat} (n : Nat) (g : Nat → MultiPoly m) (x' : List Int) :
    specializeOuter (mkPoly n g) x' = mkPoly n (fun i => evalMulti (g i) x') := by
  induction n generalizing g with
  | zero => rfl
  | succ n' ih =>
    simp only [mkPoly, specializeOuter, List.map_cons]
    congr 1
    exact ih (fun i => g (i + 1))

theorem leadCoeffR_specializeOuter {m : Nat} (f : MultiPoly (m + 1)) (x' : List Int) :
    leadCoeffR (specializeOuter f x') = evalMulti (multiLead f) x' := by
  induction f with
  | nil => simp [specializeOuter, leadCoeffR, multiLead, evalMulti_multiZero]
  | cons c cs ih =>
    cases cs with
    | nil => rfl
    | cons d ds =>
      change leadCoeffR (evalMulti c x' :: evalMulti d x' :: specializeOuter ds x') = evalMulti (multiLead (d :: ds)) x'
      simp only [leadCoeffR]
      exact ih

theorem specializeOuter_multiPseudoStep {m : Nat} (A B : MultiPoly (m + 1)) (x' : List Int) :
    specializeOuter (multiPseudoStep A B) x' = pseudoStepR (specializeOuter A x') (specializeOuter B x') := by
  unfold multiPseudoStep pseudoStepR
  rw [specializeOuter_mkPoly]
  have hlenA : (specializeOuter A x').length = A.length := List.length_map ..
  have hlenB : (specializeOuter B x').length = B.length := List.length_map ..
  rw [hlenA, hlenB]
  congr 1
  funext i
  rw [evalMulti_multiSub, evalMulti_multiMul, evalMulti_multiMul,
      leadCoeffR_specializeOuter, leadCoeffR_specializeOuter, evalMulti_multiCoeff]
  split
  · rw [evalMulti_multiZero]
  · rw [evalMulti_multiCoeff]

def multiPseudoElim {m : Nat} (A B : MultiPoly (m + 1)) : MultiPoly m :=
  match A, B with
  | [], _ => multiZero m
  | _, [] => multiZero m
  | [c], _ => c
  | _, [c] => c
  | a0 :: a1 :: as, b0 :: b1 :: bs =>
    if (b0 :: b1 :: bs).length ≤ (a0 :: a1 :: as).length then
      multiPseudoElim (multiPseudoStep (a0 :: a1 :: as) (b0 :: b1 :: bs)) (b0 :: b1 :: bs)
    else
      multiPseudoElim (a0 :: a1 :: as) (multiPseudoStep (b0 :: b1 :: bs) (a0 :: a1 :: as))
termination_by A.length + B.length
decreasing_by
  · simp only [multiPseudoStep_length, List.length_cons]; omega
  · simp only [multiPseudoStep_length, List.length_cons]; omega

theorem evalMulti_multiPseudoElim {m : Nat} (A B : MultiPoly (m + 1)) (x' : List Int) :
    evalMulti (multiPseudoElim A B) x' = pseudoElimR (specializeOuter A x') (specializeOuter B x') := by
  have hgen : ∀ (N : Nat) (A B : MultiPoly (m + 1)), A.length + B.length ≤ N →
      evalMulti (multiPseudoElim A B) x' = pseudoElimR (specializeOuter A x') (specializeOuter B x') := by
    intro N; induction N with
    | zero =>
      intro A B hN
      cases A with
      | nil => simp [multiPseudoElim, specializeOuter, pseudoElimR, evalMulti_multiZero]
      | cons _ _ => simp at hN
    | succ N' ih =>
      intro A B hN
      cases A with
      | nil => simp [multiPseudoElim, specializeOuter, pseudoElimR, evalMulti_multiZero]
      | cons a0 ar =>
        cases B with
        | nil => simp [multiPseudoElim, specializeOuter, pseudoElimR, evalMulti_multiZero]
        | cons b0 br =>
          cases ar with
          | nil => simp [multiPseudoElim, specializeOuter, pseudoElimR]
          | cons a1 as =>
            cases br with
            | nil => simp [multiPseudoElim, specializeOuter, pseudoElimR]
            | cons b1 bs =>
              let A' := a0 :: a1 :: as
              let B' := b0 :: b1 :: bs
              have hlenA : (specializeOuter A' x').length = A'.length := List.length_map ..
              have hlenB : (specializeOuter B' x').length = B'.length := List.length_map ..
              by_cases hle : B'.length ≤ A'.length
              · have h1 : multiPseudoElim A' B' = multiPseudoElim (multiPseudoStep A' B') B' := by
                  rw [multiPseudoElim]
                  simp only [A', B', hle, ite_true]
                have h2 : pseudoElimR (specializeOuter A' x') (specializeOuter B' x') =
                          pseudoElimR (pseudoStepR (specializeOuter A' x') (specializeOuter B' x')) (specializeOuter B' x') := by
                  rw [pseudoElimR.eq_def]
                  simp only [A', B', specializeOuter, List.map_cons, List.length_cons, List.length_map] at hle ⊢
                  simp only [hle, ite_true]
                rw [h1, h2, ← specializeOuter_multiPseudoStep]
                apply ih
                rw [multiPseudoStep_length]; simp only [A', B', List.length_cons] at hN ⊢; omega
              · have h1 : multiPseudoElim A' B' = multiPseudoElim A' (multiPseudoStep B' A') := by
                  rw [multiPseudoElim]
                  simp only [A', B', hle, ite_false]
                have h2 : pseudoElimR (specializeOuter A' x') (specializeOuter B' x') =
                          pseudoElimR (specializeOuter A' x') (pseudoStepR (specializeOuter B' x') (specializeOuter A' x')) := by
                  rw [pseudoElimR.eq_def]
                  simp only [A', B', specializeOuter, List.map_cons, List.length_cons, List.length_map] at hle ⊢
                  simp only [hle, ite_false]
                rw [h1, h2, ← specializeOuter_multiPseudoStep]
                apply ih
                rw [multiPseudoStep_length]; simp only [A', B', List.length_cons] at hN ⊢; omega
  exact hgen (A.length + B.length) A B (Nat.le_refl _)

theorem multiPseudoElim_divides {m : Nat} (f1 f2 : MultiPoly (m + 1)) (x' : List Int) (xn : Int) (p : Nat)
    (h1 : (p : Int) ∣ evalMulti f1 (xn :: x')) (h2 : (p : Int) ∣ evalMulti f2 (xn :: x')) :
    (p : Int) ∣ evalMulti (multiPseudoElim f1 f2) x' := by
  rw [evalMulti_multiPseudoElim]
  rcases pseudoElimR_bezout_specZ (specializeOuter f1 x') (specializeOuter f2 x') xn with ⟨U, V, hUV⟩
  rw [evalPolyR_int_eq_evalPoly, evalPolyR_int_eq_evalPoly] at hUV
  rw [← hUV]
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  refine ⟨U * k1 + V * k2, ?_⟩
  change U * evalMulti f1 (xn :: x') + V * evalMulti f2 (xn :: x') = (p : Int) * (U * k1 + V * k2)
  rw [hk1, hk2]; grind

end ThirdIntersection.LargePrimeGeometricSieve
