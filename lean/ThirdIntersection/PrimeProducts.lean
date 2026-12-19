import ThirdIntersection.LargePrimeGeometricSieve

namespace ThirdIntersection.PrimeProducts
open ThirdIntersection.LargePrimeGeometricSieve

theorem listProd_sq_dvd_of_distinct_primes {ps : List Nat} {N : Nat}
    (hnodup : ps.Nodup)
    (hprimes : ∀ p ∈ ps, IsPrime p)
    (hdvds : ∀ p ∈ ps, p ^ 2 ∣ N) :
    (listProd ps) ^ 2 ∣ N := by
  induction ps with
  | nil => simp [listProd]
  | cons p qs ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hp_not_in, hq_nodup⟩
    have hp : IsPrime p := hprimes p (List.mem_cons_self ..)
    have hp_pos : 0 < p := by have := hp.1; omega
    have hq_primes : ∀ q ∈ qs, IsPrime q := fun q hq => hprimes q (List.mem_cons_of_mem p hq)
    have hq_dvds : ∀ q ∈ qs, q ^ 2 ∣ N := fun q hq => hdvds q (List.mem_cons_of_mem p hq)
    have hprod_sq_dvd : (listProd qs) ^ 2 ∣ N := ih hq_nodup hq_primes hq_dvds
    rcases hprod_sq_dvd with ⟨r, hr⟩
    have hp_not_prod : ¬ (p ∣ listProd qs) :=
      prime_not_dvd_listProd hp (fun q hq => ⟨hq_primes q hq, fun heq => hp_not_in (heq ▸ hq)⟩)
    have hp_not_prod_sq : ¬ (p ∣ (listProd qs) ^ 2) := by
      intro hdiv
      rw [Nat.pow_two] at hdiv
      rcases euclid_lemma_nat hp hdiv with h | h <;> exact hp_not_prod h
    have hp2N : p ^ 2 ∣ (listProd qs) ^ 2 * r := by rw [← hr]; exact hdvds p (List.mem_cons_self ..)
    have hpN : p ∣ (listProd qs) ^ 2 * r := by
      rcases hp2N with ⟨t, ht⟩
      refine ⟨p * t, ?_⟩
      rw [Nat.pow_two] at ht; grind
    have hpr : p ∣ r := (euclid_lemma_nat hp hpN).resolve_left hp_not_prod_sq
    rcases hpr with ⟨r1, hr1⟩
    have hp_mul_dvd : p * p ∣ p * ((listProd qs) ^ 2 * r1) := by
      rw [← Nat.pow_two]
      have e : p * ((listProd qs) ^ 2 * r1) = (listProd qs) ^ 2 * r := by rw [hr1]; grind
      rwa [e]
    have hp_r1_prod : p ∣ (listProd qs) ^ 2 * r1 := Nat.dvd_of_mul_dvd_mul_left hp_pos hp_mul_dvd
    have hpr1 : p ∣ r1 := (euclid_lemma_nat hp hp_r1_prod).resolve_left hp_not_prod_sq
    rcases hpr1 with ⟨r2, hr2⟩
    refine ⟨r2, ?_⟩
    simp only [listProd, Nat.mul_pow]
    rw [hr, hr1, hr2, Nat.pow_two]; grind

private theorem sandwich (a : Nat) (l : List Nat) :
    ((∀ x ∈ l, x ≤ a) → listProd l ≤ a^l.length) ∧
    ((∀ x ∈ l, a ≤ x) → a^l.length ≤ listProd l) := by
  induction l with
  | nil => simp [listProd]
  | cons x l ih =>
    simp only [listProd,List.length_cons,Nat.pow_succ,Nat.mul_comm _ a]
    constructor
    · intro h
      exact Nat.mul_le_mul (h _ (by simp)) (ih.1 fun y hy => h y (List.mem_cons_of_mem _ hy))
    · intro h
      exact Nat.mul_le_mul (h _ (by simp)) (ih.2 fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem append_product (x y : List Nat) :
    listProd (x ++ y) = listProd x * listProd y := by
  induction x with
  | nil => simp [listProd]
  | cons a x ih => simp [listProd,ih,Nat.mul_assoc]

theorem small_product (x y : List Nat) (a r L N : Nat) (ha : 1 ≤ a)
    (hlo : ∀ p ∈ x, p ≤ a) (hhi : ∀ p ∈ y, a ≤ p)
    (hlen : x.length * r ≤ y.length)
    (hnd : (x ++ y).Nodup) (hp : ∀ p ∈ x ++ y, IsPrime p)
    (hd : ∀ p ∈ x ++ y, p^2 ∣ N) (hN : 0 < N) (hb : N ≤ L^(r+1)) :
    (listProd x)^2 ≤ L := by
  have hxy : (listProd x)^r ≤ listProd y := by
    have hh := Nat.pow_le_pow_left ((sandwich a x).1 hlo) r
    rw [← Nat.pow_mul] at hh
    exact Nat.le_trans hh (Nat.le_trans (Nat.pow_le_pow_right ha hlen) ((sandwich a y).2 hhi))
  have hprod : (listProd x)^(r+1) ≤ listProd (x ++ y) := by
    rw [Nat.pow_succ, append_product, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hxy
  have hbound := Nat.le_of_dvd hN (listProd_sq_dvd_of_distinct_primes hnd hp hd)
  apply (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero r)).mp
  rw [← Nat.pow_mul,Nat.mul_comm 2, Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_left hprod 2) (Nat.le_trans hbound hb)

theorem critical_value (p u v w a b c d : Int) :
    p^2 ∣ (p^2*u)*a+(p*v)^2*b+(p*v)*(p*w)*c+(p*w)^2*d :=
  ⟨u*a+v^2*b+v*w*c+w^2*d,by grind⟩

end ThirdIntersection.PrimeProducts
