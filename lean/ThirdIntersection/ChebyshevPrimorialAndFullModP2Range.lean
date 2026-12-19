import ThirdIntersection.EkedahlBhargavaCompleteSieveAllPrimes
import ThirdIntersection.Genus3ModP2NodeLinearSublatticeTail

namespace ThirdIntersection.ChebyshevModP2

open ThirdIntersection.LargePrimeGeometricSieve
open ThirdIntersection.EkedahlBhargavaCompleteSieve
open ThirdIntersection.Genus3ModP2NodeTail

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 1 ≤ fact n := by
  induction n with
  | zero => decide
  | succ n ih =>
    unfold fact
    exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_eq_zero_of_lt : ∀ (n k : Nat), n < k → binom n k = 0
  | 0, k + 1, _ => rfl
  | n + 1, k + 1, h => by
    unfold binom
    rw [binom_eq_zero_of_lt n k (by omega), binom_eq_zero_of_lt n (k + 1) (by omega)]
  | n, 0, h => by omega

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold binom
    rw [ih, binom_eq_zero_of_lt n (n + 1) (by omega)]

theorem binom_mul_fact : ∀ (n k : Nat), k ≤ n → binom n k * fact k * fact (n - k) = fact n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by omega
  | n + 1, 0, _ => by simp [binom, fact]
  | n + 1, k + 1, h => by
    by_cases hkn : k = n
    · subst hkn
      rw [binom_self, Nat.sub_self]
      simp [fact]
    · have hk1 : k + 1 ≤ n := by omega
      have hih1 := binom_mul_fact n k (by omega)
      have hih2 := binom_mul_fact n (k + 1) hk1
      have hsub1 : n + 1 - (k + 1) = n - k := by omega
      have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub1]
      unfold binom
      have hfk : fact (k + 1) = (k + 1) * fact k := rfl
      have hfnk : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
        rw [hsub2]; rfl
      have hfn1 : fact (n + 1) = (n + 1) * fact n := rfl
      rw [Nat.add_mul, Nat.add_mul]
      have t1 : binom n k * fact (k + 1) * fact (n - k) = (k + 1) * fact n := by
        rw [hfk, ← hih1]; grind
      have t2 : binom n (k + 1) * fact (k + 1) * fact (n - k) = (n - k) * fact n := by
        rw [hfnk, ← hih2]; grind
      rw [t1, t2, hfn1, ← Nat.add_mul]
      have hsum : (k + 1) + (n - k) = n + 1 := by omega
      rw [hsum]

theorem binom_odd_symm (m : Nat) : binom (2 * m + 1) m = binom (2 * m + 1) (m + 1) := by
  have h1 := binom_mul_fact (2 * m + 1) m (by omega)
  have h2 := binom_mul_fact (2 * m + 1) (m + 1) (by omega)
  have hs1 : 2 * m + 1 - m = m + 1 := by omega
  have hs2 : 2 * m + 1 - (m + 1) = m := by omega
  rw [hs1] at h1
  rw [hs2] at h2
  have hpos : 0 < fact m * fact (m + 1) := Nat.mul_pos (fact_pos m) (fact_pos (m + 1))
  have heq : binom (2 * m + 1) m * (fact m * fact (m + 1)) =
             binom (2 * m + 1) (m + 1) * (fact m * fact (m + 1)) := by
    have a1 : binom (2 * m + 1) m * (fact m * fact (m + 1)) = fact (2 * m + 1) := by
      rw [← Nat.mul_assoc]; exact h1
    have a2 : binom (2 * m + 1) (m + 1) * (fact m * fact (m + 1)) = fact (2 * m + 1) := by
      have : fact m * fact (m + 1) = fact (m + 1) * fact m := Nat.mul_comm _ _
      rw [this, ← Nat.mul_assoc]; exact h2
    rw [a1, a2]
  exact Nat.eq_of_mul_eq_mul_right hpos heq

theorem list_range_succ_eq_cons (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv => lhs; rw [List.range_succ, ih]
    conv => rhs; rw [List.range_succ]
    simp

theorem list_map_add_sum (l : List Nat) (f g : Nat → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

theorem sum_binom_eq_pow2 (n : Nat) :
    ((List.range (n + 1)).map (binom n)).sum = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [list_range_succ_eq_cons (n + 1), List.map_cons, List.sum_cons, List.map_map]
    have hcomp : (binom (n + 1) ∘ (· + 1)) = (fun k => binom n k + binom n (k + 1)) := by
      funext k; rfl
    rw [hcomp, list_map_add_sum, ih]
    have hshift : 1 + ((List.range (n + 1)).map (fun k => binom n (k + 1))).sum = 2 ^ n := by
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_singleton, List.sum_singleton]
      rw [binom_eq_zero_of_lt n (n + 1) (by omega), Nat.add_zero]
      have hr : 1 + ((List.range n).map (fun k => binom n (k + 1))).sum =
                ((List.range (n + 1)).map (binom n)).sum := by
        rw [list_range_succ_eq_cons n, List.map_cons, List.sum_cons, List.map_map]
        have hb0 : binom n 0 = 1 := by cases n <;> rfl
        rw [hb0]; rfl
      rw [hr, ih]
    have h0 : binom (n + 1) 0 = 1 := rfl
    rw [h0, Nat.pow_succ]
    omega

theorem two_terms_le_range_sum (n a b : Nat) (f : Nat → Nat) (hab : a < b) (hbn : b < n) :
    f a + f b ≤ ((List.range n).map f).sum := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    by_cases hb : b = n
    · subst hb
      have hsingle : ∀ (m x : Nat), x < m → f x ≤ ((List.range m).map f).sum := by
        intro m x hx
        induction m with
        | zero => omega
        | succ m ihm =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          by_cases hxm : x = m
          · subst hxm; omega
          · have := ihm (by omega); omega
      have ha := hsingle b a hab
      omega
    · have := ih (by omega)
      omega

theorem binom_odd_mid_le_pow4 (m : Nat) : binom (2 * m + 1) m ≤ 4 ^ m := by
  have hsum := sum_binom_eq_pow2 (2 * m + 1)
  have htwo := two_terms_le_range_sum (2 * m + 2) m (m + 1) (binom (2 * m + 1)) (by omega) (by omega)
  rw [hsum, ← binom_odd_symm m] at htwo
  have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [Nat.pow_succ, Nat.pow_mul]
    have h4 : 2 ^ 2 = 4 := rfl
    rw [h4]; omega
  rw [hpow] at htwo
  omega

theorem binom_odd_mid_pos (m : Nat) : 1 ≤ binom (2 * m + 1) m := by
  have h := binom_mul_fact (2 * m + 1) m (by omega)
  have hfp := fact_pos (2 * m + 1)
  cases hb : binom (2 * m + 1) m with
  | zero => rw [hb] at h; simp at h; omega
  | succ k => omega

def isPrimeB (p : Nat) : Bool :=
  decide (2 ≤ p) && (List.range p).all (fun d => decide (d < 2) || decide (p % d ≠ 0))

theorem isPrimeB_iff_IsPrime (p : Nat) : isPrimeB p = true ↔ IsPrime p := by
  unfold isPrimeB IsPrime
  constructor
  · intro h
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    refine ⟨h.1, fun d hd => ?_⟩
    by_cases hdp : d = p
    · right; exact hdp
    · left
      have hpos : 0 < p := by omega
      have hdle : d ≤ p := Nat.le_of_dvd hpos hd
      have hdlt : d < p := by omega
      have hdmem : d ∈ List.range p := List.mem_range.mpr hdlt
      have hall := h.2 d hdmem
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hall
      have hmod0 : p % d = 0 := Nat.mod_eq_zero_of_dvd hd
      rcases hall with hlt2 | hne0
      · by_cases hd0 : d = 0
        · subst hd0; rcases hd with ⟨k, hk⟩; simp at hk; omega
        · omega
      · exact absurd hmod0 hne0
  · intro ⟨hp2, hdiv⟩
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨hp2, fun d hdmem => ?_⟩
    have hdlt : d < p := List.mem_range.mp hdmem
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    by_cases hlt2 : d < 2
    · left; exact hlt2
    · right
      intro hmod0
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod0
      rcases hdiv d hdvd with h1 | hdp <;> omega

def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

theorem listProd_append (l1 l2 : List Nat) :
    listProd (l1 ++ l2) = listProd l1 * listProd l2 := by
  induction l1 with
  | nil => simp [listProd]
  | cons x xs ih => simp [listProd, ih, Nat.mul_assoc]

def StrictlyInc : List Nat → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x < y) ∧ StrictlyInc xs

theorem strictlyInc_append_singleton (l : List Nat) (a : Nat)
    (hl : StrictlyInc l) (hlt : ∀ x ∈ l, x < a) : StrictlyInc (l ++ [a]) := by
  induction l with
  | nil => simp [StrictlyInc]
  | cons x xs ih =>
    simp only [List.cons_append, StrictlyInc]
    refine ⟨fun y hy => ?_, ih hl.2 (fun z hz => hlt z (List.mem_cons_of_mem x hz))⟩
    rcases List.mem_append.mp hy with hxs | ha
    · exact hl.1 y hxs
    · simp only [List.mem_singleton] at ha; subst ha
      exact hlt x (List.mem_cons_self ..)

theorem strictlyInc_range (n : Nat) : StrictlyInc (List.range n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [List.range_succ]
    exact strictlyInc_append_singleton (List.range n) n ih (fun x hx => List.mem_range.mp hx)

theorem strictlyInc_filter (P : Nat → Bool) : ∀ {l : List Nat}, StrictlyInc l → StrictlyInc (l.filter P)
  | [], _ => trivial
  | x :: xs, ⟨h1, h2⟩ => by
    simp only [List.filter_cons]
    cases P x
    · exact strictlyInc_filter P h2
    · refine ⟨fun y hy => h1 y (List.mem_filter.mp hy).1, strictlyInc_filter P h2⟩

theorem prime_dvd_fact_iff (p n : Nat) (hp : IsPrime p) : p ∣ fact n ↔ p ≤ n := by
  induction n with
  | zero =>
    have := hp.1
    constructor
    · intro hd; change p ∣ 1 at hd; have := Nat.le_of_dvd (by decide) hd; omega
    · intro h; omega
  | succ n ih =>
    unfold fact
    constructor
    · intro hd
      rcases euclid_lemma_nat hp hd with h1 | h2
      · exact Nat.le_of_dvd (Nat.succ_pos n) h1
      · have := ih.mp h2; omega
    · intro hle
      by_cases heq : p = n + 1
      · subst heq; exact ⟨fact n, rfl⟩
      · rcases ih.mpr (by omega) with ⟨k, hk⟩
        exact ⟨(n + 1) * k, by rw [hk]; grind⟩

theorem prime_dvd_binom_odd_mid (m p : Nat) (hp : IsPrime p) (hlo : m + 1 < p) (hhi : p ≤ 2 * m + 1) :
    p ∣ binom (2 * m + 1) m := by
  have hmul := binom_mul_fact (2 * m + 1) m (by omega)
  have hsub : 2 * m + 1 - m = m + 1 := by omega
  rw [hsub] at hmul
  have hdvd : p ∣ fact (2 * m + 1) := (prime_dvd_fact_iff p (2 * m + 1) hp).mpr hhi
  rw [← hmul] at hdvd
  rcases euclid_lemma_nat hp hdvd with h1 | h2
  · rcases euclid_lemma_nat hp h1 with hbin | hfm
    · exact hbin
    · have := (prime_dvd_fact_iff p m hp).mp hfm; omega
  · have := (prime_dvd_fact_iff p (m + 1) hp).mp h2; omega

theorem prime_not_dvd_prod_gt (p : Nat) (hp : IsPrime p) :
    ∀ (l : List Nat), (∀ q ∈ l, IsPrime q ∧ p < q) → ¬ (p ∣ listProd l)
  | [], _ => by
    intro hd; change p ∣ 1 at hd; have := Nat.le_of_dvd (by decide) hd; have := hp.1; omega
  | q :: qs, hall => by
    intro hd
    have hq := hall q (List.mem_cons_self ..)
    rcases euclid_lemma_nat hp hd with hpq | hpqs
    · rcases hq.1.2 p hpq with h1 | heq
      · have := hp.1; omega
      · omega
    · exact prime_not_dvd_prod_gt p hp qs (fun r hr => hall r (List.mem_cons_of_mem q hr)) hpqs

theorem distinct_primes_prod_dvd (A : Nat) :
    ∀ (l : List Nat), StrictlyInc l → (∀ p ∈ l, IsPrime p ∧ p ∣ A) → listProd l ∣ A
  | [], _, _ => ⟨A, by simp [listProd]⟩
  | p :: ps, ⟨hlt, hinc⟩, hall => by
    have hp := hall p (List.mem_cons_self ..)
    have hps_dvd : listProd ps ∣ A :=
      distinct_primes_prod_dvd A ps hinc (fun q hq => hall q (List.mem_cons_of_mem p hq))
    rcases hps_dvd with ⟨k, hk⟩
    have hp_prod : p ∣ listProd ps * k := by rw [← hk]; exact hp.2
    rcases euclid_lemma_nat hp.1 hp_prod with hbad | hpk
    · exact absurd hbad (prime_not_dvd_prod_gt p hp.1 ps
        (fun q hq => ⟨(hall q (List.mem_cons_of_mem p hq)).1, hlt q hq⟩))
    · rcases hpk with ⟨j, rfl⟩
      refine ⟨j, ?_⟩
      simp only [listProd]
      rw [hk]; grind

def prodPrimes (lo hi : Nat) : Nat :=
  listProd ((List.range (hi + 1)).filter (fun p => decide (lo < p) && isPrimeB p))

def primorial (N : Nat) : Nat :=
  prodPrimes 0 N

theorem list_range_split (a b : Nat) (hab : a ≤ b) :
    List.range (b + 1) = List.range (a + 1) ++ ((List.range (b - a)).map (fun k => a + 1 + k)) := by
  have hlen : b + 1 = (a + 1) + (b - a) := by omega
  rw [hlen]
  generalize b - a = d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, List.range_succ, ih]
    conv => rhs; rw [List.range_succ (n := d), List.map_append]
    simp [List.append_assoc]

theorem prodPrimes_split (a b : Nat) (hab : a ≤ b) :
    primorial b = primorial a * prodPrimes a b := by
  unfold primorial prodPrimes
  have hrange := list_range_split a b hab
  rw [hrange, List.filter_append, listProd_append]
  congr 1
  rw [List.filter_append]
  have hleft_nil : ((List.range (a + 1)).filter (fun p => decide (a < p) && isPrimeB p)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    have hlt := List.mem_range.mp hp
    simp [show ¬ (a < p) by omega]
  rw [hleft_nil, List.nil_append]
  congr 1
  have hsame : ∀ (l : List Nat), (∀ p ∈ l, a < p) →
      l.filter (fun p => decide (0 < p) && isPrimeB p) =
      l.filter (fun p => decide (a < p) && isPrimeB p) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x xs ih =>
      have hx := hl x (List.mem_cons_self ..)
      simp only [List.filter_cons, show 0 < x by omega, show a < x by omega, decide_true, Bool.true_and]
      rw [ih (fun y hy => hl y (List.mem_cons_of_mem x hy))]
  exact hsame _ (fun p hp => by
    rcases List.mem_map.mp hp with ⟨k, _, rfl⟩; omega)

theorem prodPrimes_odd_mid_le_pow4 (m : Nat) : prodPrimes (m + 1) (2 * m + 1) ≤ 4 ^ m := by
  unfold prodPrimes
  let l := (List.range (2 * m + 2)).filter (fun p => decide (m + 1 < p) && isPrimeB p)
  change listProd l ≤ 4 ^ m
  have hinc : StrictlyInc l := strictlyInc_filter _ (strictlyInc_range (2 * m + 2))
  have hall : ∀ p ∈ l, IsPrime p ∧ p ∣ binom (2 * m + 1) m := by
    intro p hp
    have hmem := List.mem_filter.mp hp
    have hlt := List.mem_range.mp hmem.1
    rw [Bool.and_eq_true, decide_eq_true_eq] at hmem
    have hpr : IsPrime p := (isPrimeB_iff_IsPrime p).mp hmem.2.2
    exact ⟨hpr, prime_dvd_binom_odd_mid m p hpr hmem.2.1 (by omega)⟩
  have hdvd : listProd l ∣ binom (2 * m + 1) m := distinct_primes_prod_dvd _ l hinc hall
  have hle : listProd l ≤ binom (2 * m + 1) m := Nat.le_of_dvd (binom_odd_mid_pos m) hdvd
  exact Nat.le_trans hle (binom_odd_mid_le_pow4 m)

theorem primorial_even_eq_pred (m : Nat) (hm : 2 ≤ m) : primorial (2 * m) = primorial (2 * m - 1) := by
  unfold primorial prodPrimes
  have heq : 2 * m + 1 = (2 * m - 1 + 1) + 1 := by omega
  rw [heq, List.range_succ, List.filter_append]
  have hcomp : isPrimeB (2 * m) = false := by
    cases hb : isPrimeB (2 * m) with
    | false => rfl
    | true =>
      have hp := (isPrimeB_iff_IsPrime (2 * m)).mp hb
      rcases hp.2 2 ⟨m, rfl⟩ with h1 | h2 <;> omega
  have h1 : 2 * m - 1 + 1 = 2 * m := by omega
  rw [h1]
  simp [hcomp]

theorem primorial_le_pow4 (N : Nat) : primorial N ≤ 4 ^ N := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases h0 : N = 0
    · subst h0; decide
    · by_cases h1 : N = 1
      · subst h1; decide
      · by_cases h2 : N = 2
        · subst h2; decide
        · by_cases heven : N % 2 = 0
          · let m := N / 2
            have hm2 : 2 ≤ m := by omega
            have hN : N = 2 * m := by omega
            rw [hN, primorial_even_eq_pred m hm2]
            have hprev := ih (2 * m - 1) (by omega)
            have hstep : 4 ^ (2 * m - 1) ≤ 4 ^ (2 * m) := Nat.pow_le_pow_right (by decide) (by omega)
            exact Nat.le_trans hprev hstep
          · let m := N / 2
            have hm1 : 1 ≤ m := by omega
            have hN : N = 2 * m + 1 := by omega
            rw [hN, prodPrimes_split (m + 1) (2 * m + 1) (by omega)]
            have hleft := ih (m + 1) (by omega)
            have hright := prodPrimes_odd_mid_le_pow4 m
            have hmul := Nat.mul_le_mul hleft hright
            have hpow : 4 ^ (m + 1) * 4 ^ m = 4 ^ (2 * m + 1) := by
              rw [← Nat.pow_add]; congr 1; omega
            rw [hpow] at hmul
            exact hmul

def range2Primes (L : Nat) : List Nat :=
  (List.range (L + 1)).filter (fun p => decide (L < p ^ 2) && isPrimeB p)

def primesUpTo (L : Nat) : List Nat :=
  (List.range (L + 1)).filter (fun p => decide (0 < p) && isPrimeB p)

theorem pow_len_le_listProd_sq (L : Nat) :
    ∀ (l : List Nat), (∀ p ∈ l, L < p ^ 2) → L ^ l.length ≤ (listProd l) ^ 2
  | [], _ => by simp [listProd]
  | p :: ps, hall => by
    have hp := hall p (List.mem_cons_self ..)
    have hps := pow_len_le_listProd_sq L ps (fun q hq => hall q (List.mem_cons_of_mem p hq))
    simp only [List.length_cons, listProd, Nat.pow_succ, Nat.mul_pow]
    have h1 := Nat.mul_le_mul (Nat.le_of_lt hp) hps
    grind

theorem pow2_log2_le (n : Nat) (hn : 1 ≤ n) : 2 ^ Nat.log2 n ≤ n :=
  Nat.log2_self_le (by omega)

theorem pow2_le_iff (a b : Nat) : 2 ^ a ≤ 2 ^ b → a ≤ b := by
  intro h
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := by omega
    have hstrict : 2 ^ b < 2 ^ a := Nat.pow_lt_pow_right (by decide) hlt
    omega

theorem chebyshev_range2_prime_count (L : Nat) (hL : 2 ≤ L) :
    (range2Primes L).length * Nat.log2 L ≤ 4 * L := by
  have h1 : L ^ (range2Primes L).length ≤ (listProd (range2Primes L)) ^ 2 := by
    apply pow_len_le_listProd_sq
    intro p hp
    have hmem := List.mem_filter.mp hp
    rw [Bool.and_eq_true, decide_eq_true_eq] at hmem
    exact hmem.2.1
  have h2 : listProd (range2Primes L) ≤ primorial L := by
    unfold range2Primes primorial prodPrimes

    have hsub : ∀ (l : List Nat),
        listProd (l.filter (fun p => decide (L < p ^ 2) && isPrimeB p)) ≤
        listProd (l.filter (fun p => decide (0 < p) && isPrimeB p)) := by
      intro l
      induction l with
      | nil => simp [listProd]
      | cons x xs ih =>
        simp only [List.filter_cons]
        cases hpr : isPrimeB x with
        | false => simp [ih]
        | true =>
          have hx2 : 2 ≤ x := ((isPrimeB_iff_IsPrime x).mp hpr).1
          simp only [show 0 < x by omega, decide_true, Bool.and_true, ite_true]
          cases hdec : decide (L < x ^ 2) with
          | false =>
            simp only [ite_false, Bool.false_eq_true, listProd]
            exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ (by omega))
          | true =>
            simp only [ite_true, listProd]
            exact Nat.mul_le_mul_left x ih
    exact hsub (List.range (L + 1))
  have h3 : (listProd (range2Primes L)) ^ 2 ≤ (4 ^ L) ^ 2 :=
    Nat.pow_le_pow_left (Nat.le_trans h2 (primorial_le_pow4 L)) 2
  have h4 : (4 ^ L) ^ 2 = 2 ^ (4 * L) := by
    have h4eq : 4 = 2 ^ 2 := rfl
    rw [h4eq, ← Nat.pow_mul, ← Nat.pow_mul]
    congr 1; omega
  have hlog : 2 ^ ((range2Primes L).length * Nat.log2 L) ≤ L ^ (range2Primes L).length := by
    rw [Nat.mul_comm, Nat.pow_mul]
    exact Nat.pow_le_pow_left (pow2_log2_le L (by omega)) _
  have hchain : 2 ^ ((range2Primes L).length * Nat.log2 L) ≤ 2 ^ (4 * L) :=
    Nat.le_trans hlog (Nat.le_trans h1 (by rw [← h4]; exact h3))
  exact pow2_le_iff _ _ hchain

/-- Helper: `(s + 1)^2 ≤ 2^(4 * s)` for all `s ≥ 1`. -/
theorem sq_succ_le_pow2_4mul (s : Nat) (hs : 1 ≤ s) : (s + 1) ^ 2 ≤ 2 ^ (4 * s) := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases hs0 : s = 0
    · subst hs0; decide
    · have hih := ih (by omega)
      have hpow : 2 ^ (4 * (s + 1)) = 16 * 2 ^ (4 * s) := by
        have e1 : 4 * (s + 1) = 4 * s + 4 := by omega
        rw [e1, Nat.pow_add]; grind
      rw [hpow]
      have hsq : (s + 2) ^ 2 ≤ 16 * (s + 1) ^ 2 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind
      exact Nat.le_trans hsq (Nat.mul_le_mul_left 16 hih)

theorem chebyshev_pi_upper_bound (L : Nat) (hL : 2 ≤ L) :
    (primesUpTo L).length * Nat.log2 L ≤ 8 * L := by
  let r1 := (List.range (L + 1)).filter (fun p => decide (0 < p) && decide (p ^ 2 ≤ L) && isPrimeB p)
  have hsplit : (primesUpTo L).length ≤ r1.length + (range2Primes L).length := by
    unfold primesUpTo range2Primes
    dsimp only [r1]
    generalize List.range (L + 1) = xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons]
      by_cases hp : isPrimeB x = true
      · by_cases h0 : 0 < x
        · by_cases hsq : x ^ 2 ≤ L
          · have hnot : ¬ (L < x ^ 2) := by omega
            simp [hp, h0, hsq, hnot]; omega
          · have hgt : L < x ^ 2 := by omega
            simp [hp, h0, hsq, hgt]; omega
        · have hx2 := ((isPrimeB_iff_IsPrime x).mp hp).1; omega
      · have hpf : isPrimeB x = false := by cases h : isPrimeB x <;> simp_all
        simp [hpf]; exact ih

  let s := Nat.sqrt L
  have hr1_le_s : r1.length ≤ s := by
    have hsle : s ≤ L := by
      have hsq := Nat.sqrt_le L
      cases hs0 : s with
      | zero => omega
      | succ k =>
        have : (k + 1) ≤ (k + 1) * (k + 1) := Nat.le_mul_of_pos_right _ (by omega)
        dsimp only [s] at hs0
        rw [hs0] at hsq
        omega
    have hsplit_range := list_range_split s L hsle
    have hnil : (((List.range (L - s)).map (fun k => s + 1 + k)).filter
        (fun p => decide (0 < p) && decide (p ^ 2 ≤ L) && isPrimeB p)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      rcases List.mem_map.mp hp with ⟨k, _, rfl⟩
      have hgt : L < (s + 1) * (s + 1) := Nat.lt_succ_sqrt L
      have hsq_gt : ¬ ((s + 1 + k) ^ 2 ≤ L) := by
        have h1 : (s + 1) * (s + 1) ≤ (s + 1 + k) ^ 2 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; grind
        omega
      simp [hsq_gt]
    dsimp only [r1]
    rw [hsplit_range, List.filter_append, hnil, List.append_nil]
    rw [list_range_succ_eq_cons s, List.filter_cons]
    simp only [Nat.lt_irrefl, decide_false, Bool.false_and]
    have hle := List.length_filter_le (fun p => decide (0 < p) && decide (p ^ 2 ≤ L) && isPrimeB p) ((List.range s).map (· + 1))
    rw [List.length_map, List.length_range] at hle
    exact hle

  have hs_pos : 1 ≤ s := by
    have : 1 ≤ Nat.sqrt L := by
      have hlt := Nat.lt_succ_sqrt L
      cases hs0 : Nat.sqrt L with
      | zero => rw [hs0] at hlt; omega
      | succ k => omega
    exact this
  have hlog_le : Nat.log2 L ≤ 4 * s := by
    have h1 : 2 ^ Nat.log2 L ≤ L := pow2_log2_le L (by omega)
    have h2 : L < (s + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt L
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; omega
    have h3 : (s + 1) ^ 2 ≤ 2 ^ (4 * s) := sq_succ_le_pow2_4mul s hs_pos
    exact pow2_le_iff _ _ (Nat.le_trans h1 (Nat.le_trans (Nat.le_of_lt h2) h3))
  have hr1_log : r1.length * Nat.log2 L ≤ 4 * L := by
    have h1 : r1.length * Nat.log2 L ≤ s * (4 * s) := Nat.mul_le_mul hr1_le_s hlog_le
    have h2 : s * s ≤ L := Nat.sqrt_le L
    have h3 : s * (4 * s) = 4 * (s * s) := by grind
    omega
  have hr2_log := chebyshev_range2_prime_count L hL
  have hmul : (primesUpTo L).length * Nat.log2 L ≤ (r1.length + (range2Primes L).length) * Nat.log2 L :=
    Nat.mul_le_mul_right _ hsplit
  rw [Nat.add_mul] at hmul
  omega

theorem modp2_node_full_unconditional_tail_up_to_L
    (M0 L : Nat) (cnt : Nat → Nat)
    (hM0 : 1 ≤ M0) (hL : 4 ≤ L) (hML : M0 ≤ L)
    (hcnt : ∀ p, M0 < p → p ≤ L → IsPrime p →
      cnt p ≤ (p ^ 2 + p + 1) * (p ^ 3 + p ^ 2 + p + 1) * (L ^ 24 * (L / p + 1) ^ 5 * (L / p ^ 2 + 1))) :
    M0 * Nat.log2 L *
      (((List.range (L + 1)).filter (fun p => decide (M0 < p) && isPrimeB p)).map cnt).sum
    ≤ (256 * Nat.log2 L + 1024 * M0) * L ^ 30 := by

  let P_all := (List.range (L + 1)).filter (fun p => decide (M0 < p) && isPrimeB p)
  let cnt1 : Nat → Nat := fun p => if isPrimeB p && decide (p ^ 2 ≤ L) then cnt p else 0
  let cnt2 : Nat → Nat := fun p => if isPrimeB p && decide (L < p ^ 2) then cnt p else 0
  have hsplit_sum : (P_all.map cnt).sum = (P_all.map cnt1).sum + (P_all.map cnt2).sum := by
    have hpt : ∀ p ∈ P_all, cnt p = cnt1 p + cnt2 p := by
      intro p hp
      have hmem := List.mem_filter.mp hp
      rw [Bool.and_eq_true] at hmem
      have hpr := hmem.2.2
      dsimp only [cnt1, cnt2]
      by_cases hsq : p ^ 2 ≤ L
      · have hnot : ¬ (L < p ^ 2) := by omega
        simp [hpr, hsq, hnot]
      · have hgt : L < p ^ 2 := by omega
        simp [hpr, hsq, hgt]
    clear hcnt
    have hgen : ∀ (qs : List Nat), (∀ p ∈ qs, cnt p = cnt1 p + cnt2 p) →
        (qs.map cnt).sum = (qs.map cnt1).sum + (qs.map cnt2).sum := by
      intro qs hq
      induction qs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        have hx := hq x (List.mem_cons_self ..)
        have hxs := ih (fun y hy => hq y (List.mem_cons_of_mem x hy))
        omega
    exact hgen P_all hpt

  have hr1_le_range : (P_all.map cnt1).sum ≤ ((List.range (L - M0)).map (fun k => cnt1 (M0 + 1 + k))).sum := by
    have hrange := list_range_split M0 L hML
    have hnil : ((List.range (M0 + 1)).filter (fun p => decide (M0 < p) && isPrimeB p)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      have hlt := List.mem_range.mp hp
      simp [show ¬ (M0 < p) by omega]
    dsimp only [P_all]
    rw [hrange, List.filter_append, hnil, List.nil_append]
    have hfilt_le : ∀ (xs : List Nat) (Q : Nat → Bool),
        ((xs.filter Q).map cnt1).sum ≤ (xs.map cnt1).sum := by
      intro xs Q
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        cases Q x <;> simp <;> omega
    have h1 := hfilt_le ((List.range (L - M0)).map (fun k => M0 + 1 + k)) (fun p => decide (M0 < p) && isPrimeB p)
    rw [List.map_map] at h1
    exact h1
  have hr1_term : ∀ k, k < L - M0 → (M0 + 1 + k) * (M0 + 1 + k) * cnt1 (M0 + 1 + k) ≤ 256 * L ^ 30 := by
    intro k hk
    dsimp only [cnt1]
    cases hpr : isPrimeB (M0 + 1 + k) with
    | false => simp
    | true =>
      by_cases hsq : (M0 + 1 + k) ^ 2 ≤ L
      · simp only [Bool.true_and, hsq, decide_true, ite_true]
        have hisp := (isPrimeB_iff_IsPrime (M0 + 1 + k)).mp hpr
        have hb := hcnt (M0 + 1 + k) (by omega) (by omega) hisp
        exact (modp2_node_three_range_bounds (M0 + 1 + k) L (cnt (M0 + 1 + k)) hisp.1 hb).1 hsq
      · simp [hsq]
  have hr1_sum : M0 * (P_all.map cnt1).sum ≤ 256 * L ^ 30 :=
    Nat.le_trans (Nat.mul_le_mul_left M0 hr1_le_range)
      (integer_inv_sq_telescoping_sum M0 (L - M0) (256 * L ^ 30) cnt1 hM0 hr1_term)

  have hr2_sum : (P_all.map cnt2).sum ≤ (range2Primes L).length * (256 * L ^ 29) := by

    have hsub2 : ∀ (xs : List Nat),
        ((xs.filter (fun p => decide (M0 < p) && isPrimeB p)).map cnt2).sum ≤
        ((xs.filter (fun p => decide (L < p ^ 2) && isPrimeB p)).map cnt2).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.filter_cons]
        cases hpr : isPrimeB x with
        | false => simp [ih]
        | true =>
          by_cases hgt : L < x ^ 2
          · by_cases hM : M0 < x
            · simp [hM, hgt]; omega
            · simp [hM, hgt]; omega
          · have hzero : cnt2 x = 0 := by simp [cnt2, hgt]
            by_cases hM : M0 < x
            · simp [hM, hgt, hzero]; exact ih
            · simp [hM, hgt]; exact ih
    have h1 := hsub2 (List.range (L + 1))

    have h2 : (P_all.map cnt2).sum ≤
        (P_all.filter (fun p => decide (L < p ^ 2))).length * (256 * L ^ 29) := by
      have hterm2 : ∀ p ∈ P_all, cnt2 p ≤ (if L < p ^ 2 then 256 * L ^ 29 else 0) := by
        intro p hp
        have hmem := List.mem_filter.mp hp
        have hlt := List.mem_range.mp hmem.1
        rw [Bool.and_eq_true, decide_eq_true_eq] at hmem
        have hisp := (isPrimeB_iff_IsPrime p).mp hmem.2.2
        dsimp only [cnt2]
        by_cases hgt : L < p ^ 2
        · simp only [hmem.2.2, hgt, decide_true, Bool.and_true, ite_true]
          have hb := hcnt p hmem.2.1 (by omega) hisp
          exact (modp2_node_three_range_bounds p L (cnt p) hisp.1 hb).2.1 (by omega) hgt
        · simp [hgt]
      have hle := sum_map_le_sum_map P_all cnt2 (fun p => if L < p ^ 2 then 256 * L ^ 29 else 0) hterm2
      have hite_sum : ∀ (xs : List Nat) (C : Nat),
          (xs.map (fun p => if L < p ^ 2 then C else 0)).sum =
          (xs.filter (fun p => decide (L < p ^ 2))).length * C := by
        intro xs C
        induction xs with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
          by_cases hgt : L < x ^ 2 <;> simp [hgt] <;> grind
      rw [hite_sum] at hle
      exact hle
    have hlen_le : (P_all.filter (fun p => decide (L < p ^ 2))).length ≤ (range2Primes L).length := by
      dsimp only [P_all, range2Primes]
      rw [List.filter_filter]
      generalize List.range (L + 1) = xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.filter_cons]
        cases hpr : isPrimeB x <;> cases hgt : decide (L < x ^ 2) <;> cases hM : decide (M0 < x) <;> simp <;> omega
    exact Nat.le_trans h2 (Nat.mul_le_mul_right _ hlen_le)

  have hcheb := chebyshev_range2_prime_count L (by omega)
  have h1_scaled : M0 * Nat.log2 L * (P_all.map cnt1).sum ≤ 256 * Nat.log2 L * L ^ 30 := by
    have := Nat.mul_le_mul_left (Nat.log2 L) hr1_sum
    grind
  have h2_scaled : M0 * Nat.log2 L * (P_all.map cnt2).sum ≤ 1024 * M0 * L ^ 30 := by
    have hm1 := Nat.mul_le_mul_left (M0 * Nat.log2 L) hr2_sum
    have hrew1 : M0 * Nat.log2 L * ((range2Primes L).length * (256 * L ^ 29)) =
                 M0 * ((range2Primes L).length * Nat.log2 L) * (256 * L ^ 29) := by grind
    have hm2 : M0 * ((range2Primes L).length * Nat.log2 L) * (256 * L ^ 29) ≤
               M0 * (4 * L) * (256 * L ^ 29) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left M0 hcheb)
    have hrew2 : M0 * (4 * L) * (256 * L ^ 29) = 1024 * M0 * L ^ 30 := by
      have h30 : L ^ 30 = L ^ 29 * L := by rw [Nat.pow_succ]
      rw [h30]; grind
    omega
  rw [hsplit_sum, Nat.mul_add]
  have htot : (256 * Nat.log2 L + 1024 * M0) * L ^ 30 = 256 * Nat.log2 L * L ^ 30 + 1024 * M0 * L ^ 30 := by
    rw [Nat.add_mul]
  rw [htot]
  exact Nat.add_le_add h1_scaled h2_scaled

end ThirdIntersection.ChebyshevModP2
