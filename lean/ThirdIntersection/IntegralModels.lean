import ThirdIntersection.IntegralLattices

namespace ThirdIntersection.IntegralModels

open ThirdIntersection.IntegralLattices

theorem common_basis (x y z : Int) (hu : ¬ (3 : Int) ∣ exampleQuartic x y z) :
    ∃ t : Int, x + y = 3 * t ∧ ∀ a b c d : Int,
      x * exampleQ1 (3*a) (a+3*b) (3*c) (3*d) +
      y * exampleQ2 (3*a) (a+3*b) (3*c) (3*d) +
      z * exampleQ3 (3*a) (a+3*b) (3*c) (3*d) =
      27 * ((t+2*z)*a^2 + 2*(3*z+y)*a*b + 2*x*a*c +
        3*y*b^2 + 6*x*b*c + z*c^2 + 6*y*c*d + (x-y)*d^2) := by
  obtain ⟨_, _, _, ⟨hx, hy, _, hxy, _⟩, _⟩ := smooth_all_unit_fibers_tridiagonal_hw_plus1 x y z hu
  obtain ⟨t, ht⟩ : (3 : Int) ∣ x + y := by
    have hx' : x % 3 = 1 ∨ x % 3 = 2 := by omega
    have hy' : y % 3 = 1 ∨ y % 3 = 2 := by omega
    rcases hx' with h | h <;> rcases hy' with g | g <;> omega
  refine ⟨t, ht, ?_⟩
  intro a b c d
  have he : x = 3*t - y := by omega
  rw [he]
  unfold exampleQ1 exampleQ2 exampleQ3
  grind

theorem volume_and_parity (k v r l : Int) (e : Int) (he : e = 0 ∨ e = 1)
    (h : 4 * (2*k + e) + 2*v = 0) (hl : 4*r + l = 4*k + v) :
    4*r + l = -2*e ∧ (l % 4 = 0 ↔ e = 0) ∧ (l % 4 = 2 ↔ e = 1) ∧
    (l = 0 → r = 0 ∧ e = 0) := by omega

private theorem slabs (t L q : Nat) (ht : t ≤ L) (hl : L ≤ t + q) (n : Nat) :
    L^(n+1) ≤ t^(n+1) + (n+1)*q*L^n := by
  induction n with
  | zero => simpa using hl
  | succ n ih =>
    have h₁ := Nat.mul_le_mul_right L ih
    have h₂ := Nat.mul_le_mul_left (t^(n+1)) hl
    have h₃ := Nat.mul_le_mul_right q (Nat.pow_le_pow_left ht (n+1))
    calc
      L^(n+1+1) = L^(n+1)*L := Nat.pow_succ ..
      _ ≤ t^(n+1)*L + (n+1)*q*L^n*L := by simpa [Nat.add_mul] using h₁
      _ ≤ t^(n+1)*t + L^(n+1)*q + (n+1)*q*L^n*L := by
        rw [Nat.mul_add] at h₂
        omega
      _ = t^(n+1+1) + (n+1+1)*q*L^(n+1) := by simp only [Nat.pow_succ]; grind

theorem periodic_box (n L q m A C : Nat) (ht : q*m ≤ L) (hl : L ≤ q*m + q)
    (ha : A ≤ q^(n+1)) (hc : A*m^(n+1) ≤ C)
    (hr : C + (q*m)^(n+1) ≤ A*m^(n+1) + L^(n+1)) :
    let err := q^(n+1) * ((n+1)*q*L^n)
    C*q^(n+1) ≤ A*L^(n+1) + err ∧ A*L^(n+1) ≤ C*q^(n+1) + err := by
  have hs := slabs (q*m) L q ht hl n
  have hp := Nat.pow_le_pow_left ht (n+1)
  have h₁ := Nat.mul_le_mul_left A hp
  have h₂ := Nat.mul_le_mul_left A hs
  have h₃ := Nat.mul_le_mul_right ((n+1)*q*L^n) ha
  have h₄ := Nat.mul_le_mul_right (q^(n+1)) hc
  have h₅ := Nat.mul_le_mul_right (q^(n+1))
    (show C ≤ A*m^(n+1) + (n+1)*q*L^n by omega)
  simp only [Nat.mul_pow, Nat.mul_add, Nat.add_mul, Nat.mul_assoc,
    Nat.mul_comm, Nat.mul_left_comm] at h₁ h₂ h₃ h₄ h₅ ⊢
  omega

end ThirdIntersection.IntegralModels
