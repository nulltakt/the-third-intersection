import ThirdIntersection.Genus3SL3SL4CuspCuttingSpecZ
import ThirdIntersection.LargePrimeGeometricSieve

namespace ThirdIntersection.Factors
open ThirdIntersection.Genus3SL3SL4CuspCuttingSpecZ
open ThirdIntersection.LargePrimeGeometricSieve

theorem two_parameters (t : Int) :
    symDet4 (1-t) 0 t 0 1 0 0 0 t 0 = t^2*(t-1) ∧
    symDet4 (t-1) 0 0 0 1 0 0 1 0 1 = t-1 := by
  unfold symDet4 det3
  grind

theorem digit_test (p : Nat) (hp : IsPrime p) (u d r : Int) :
    ((p : Int)^2 ∣ p*u*d + (p : Int)^2*r) ↔
    (p : Int) ∣ u ∨ (p : Int) ∣ d := by
  constructor
  · rintro ⟨k,h⟩
    have hn : (p : Int) ≠ 0 := by have := hp.1; omega
    apply euclid_lemma_int hp
    exact ⟨k-r,Int.eq_of_mul_eq_mul_left hn (by grind)⟩
  · rintro (⟨a,rfl⟩|⟨a,rfl⟩)
    · exact ⟨a*d+r,by grind⟩
    · exact ⟨u*a+r,by grind⟩

theorem corner_pairing (a b c d e f u v w : Int) :
    let i := b*f-c*e
    let j := c*d-a*f
    let k := a*e-b*d
    let h := i*u+j*v+k*w
    k*u = a*(e*u-d*v)+d*(a*v-b*u) ∧
    k*v = b*(e*u-d*v)+e*(a*v-b*u) ∧
    k*w = c*(e*u-d*v)+f*(a*v-b*u)+h := by
  grind

theorem binary_evaluation (a b c u v w : Int) :
    a*(a*u+2*b*v+c*w) - (a^2*u+2*a*b*v+b^2*w) = (a*c-b^2)*w := by
  grind

private theorem unit_square (p : Nat) (hp : IsPrime p) (x y : Int)
    (hy : ¬ (p : Int) ∣ y) (hd : (p : Int)^2 ∣ x*y) : (p : Int)^2 ∣ x := by
  obtain ⟨a,rfl⟩ := (euclid_lemma_int hp
    (Int.dvd_trans (show (p : Int) ∣ (p : Int)^2 from ⟨p,by grind⟩) hd)).resolve_right hy
  obtain ⟨k,hk⟩ := hd
  have hn : (p : Int) ≠ 0 := by have := hp.1; omega
  obtain ⟨b,rfl⟩ := (euclid_lemma_int hp
    (show (p : Int) ∣ a*y from ⟨k,Int.eq_of_mul_eq_mul_left hn (by grind)⟩)).resolve_right hy
  exact ⟨b,by grind⟩

theorem reduced_square (p : Nat) (hp : IsPrime p) (x y : Int) :
    ((p : Int)^2 ∣ x*y) ↔ (p : Int)^2 ∣ x ∨ (p : Int)^2 ∣ y ∨
       ((p : Int) ∣ x ∧ (p : Int) ∣ y) := by
  constructor
  · intro h
    by_cases hx : (p : Int) ∣ x
    · by_cases hy : (p : Int) ∣ y
      · exact .inr (.inr ⟨hx,hy⟩)
      exact .inl (unit_square p hp x y hy h)
    rw [Int.mul_comm] at h
    exact .inr (.inl (unit_square p hp y x hx h))
  · rintro (⟨a,rfl⟩|⟨a,rfl⟩|⟨⟨a,rfl⟩,⟨b,rfl⟩⟩)
    · exact ⟨a*y,by grind⟩
    · exact ⟨a*x,by grind⟩
    · exact ⟨a*b,by grind⟩

theorem full_square (p : Nat) (hp : IsPrime p) (x y : Int) :
    ((p : Int)^2 ∣ x*y^2) ↔ (p : Int)^2 ∣ x ∨ (p : Int) ∣ y := by
  constructor
  · intro h
    by_cases hy : (p : Int) ∣ y
    · exact .inr hy
    have hn : ¬ (p : Int) ∣ y^2 := by
      rw [show y^2 = y*y by grind]
      intro hd
      exact (euclid_lemma_int hp hd).elim hy hy
    exact .inl (unit_square p hp x _ hn h)
  · rintro (⟨a,rfl⟩|⟨a,rfl⟩)
    · exact ⟨a*y^2,by grind⟩
    · exact ⟨x*a^2,by grind⟩

theorem tall_primes (l : List Nat) (d k L N : Nat)
    (hL : 1 < L) (hnd : l.Nodup) (hp : ∀ p ∈ l, IsPrime p)
    (hsize : ∀ p ∈ l, L ≤ p^k) (hdiv : ∀ p ∈ l, p ∣ N)
    (hN : 0 < N) (hb : N ≤ L^d) : l.length ≤ d*k := by
  have bound : L^l.length ≤ (listProd l)^k := by
    induction l with
    | nil => simp [listProd]
    | cons p ps ih =>
      simp only [List.nodup_cons, List.mem_cons, forall_eq_or_imp] at *
      rw [List.length_cons,Nat.pow_succ,Nat.mul_comm, listProd,Nat.mul_pow]
      exact Nat.mul_le_mul hsize.1 (ih hnd.2 hp.2 hsize.2 hdiv.2)
  have hd := Nat.le_of_dvd hN (listProd_dvd_of_distinct_primes hnd hp hdiv)
  apply (Nat.pow_le_pow_iff_right hL).mp
  rw [Nat.pow_mul]
  exact Nat.le_trans bound (Nat.pow_le_pow_left (Nat.le_trans hd hb) k)

theorem marked_variance (n x y z a b : Int) :
    let m := a*x+b*y
    (n-x-y+z)*(-m)^2 + (x-z)*(n*a-m)^2 + (y-z)*(n*b-m)^2 +
      z*(n*(a+b)-m)^2 = n*(n*(a^2*x+b^2*y+2*a*b*z)-m^2) := by
  grind

theorem next_digit (p : Nat) (hp : IsPrime p) (r : Nat) (u a z h : Int) :
    ((p : Int)^(r+1) ∣ (p : Int)^r*(u+a*z)+(p : Int)^(r+1)*h) ↔
    (p : Int) ∣ u+a*z := by
  have hn : (p : Int) ≠ 0 := by have := hp.1; omega
  rw [Int.pow_succ]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k-h,Int.eq_of_mul_eq_mul_left (show (p : Int)^r ≠ 0 from Int.pow_ne_zero hn) (by grind)⟩
  · rintro ⟨k,hk⟩
    exact ⟨k+h,by grind⟩

theorem parameter_order (p : Nat) (hp : IsPrime p) (r : Nat) (a b h : Int)
    (ha : ¬ (p : Int) ∣ a) (hb : ¬ (p : Int) ∣ b) :
    let s := (p : Int)^(r+1)*a
    (p : Int)^(r+1) ∣ s*(b+s*h) ∧ ¬ (p : Int)^(r+2) ∣ s*(b+s*h) := by
  intro s
  refine ⟨⟨a*(b+s*h),by unfold s; grind⟩,?_⟩
  intro hd
  have h1 := (next_digit p hp (r+1) 0 a (b+s*h) 0).mp (by simpa [s,Int.mul_assoc] using hd)
  have h2 := (euclid_lemma_int hp (show (p : Int) ∣ a*(b+s*h) by simpa using h1)).resolve_left ha
  apply hb
  have h3 : (p : Int) ∣ s*h := ⟨(p : Int)^r*a*h,by unfold s; rw [Int.pow_succ]; grind⟩
  simpa using Int.dvd_sub h2 h3

theorem torus_point (y : Int) :
    let t := 28*y^6
    let z := 2*y^3
    let r := 16*y^7-1
    t*y*z-z-y^3-z^3*y = 3*y^3*r ∧
    2*t*y*z-3*z-y^3 = 7*y^3*r ∧
    t*z-3*y^2-z^3 = 3*y^2*r ∧
    t*y-1-3*z^2*y = r := by
  grind

theorem ten_ratios :
    let s : List Nat := [1,2,4,8]
    let t := s ++ s.flatMap fun i => (s.filter (i < ·)).map (i + ·)
    t.length = 10 ∧ t.Nodup := by decide

theorem branch_jacobian (a b u v c d y : Int) :
    (2*a*u - 2*b*v*c - b^2*d) + b*((u+v*y)*(2*y)+b*d) =
       2*u*(a+b*y)+2*b*v*(y^2-c) := by
  grind

end ThirdIntersection.Factors
