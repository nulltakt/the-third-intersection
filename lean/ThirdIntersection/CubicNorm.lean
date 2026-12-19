import ThirdIntersection.LargePrimeGeometricSieve

namespace ThirdIntersection.CubicNorm
open Lean.Grind ThirdIntersection.LargePrimeGeometricSieve

def cubicNorm (p : Nat) (x y z : Int) : Int :=
  x ^ 3 + (p : Int) * y ^ 3 + (p : Int) ^ 2 * z ^ 3 - 3 * (p : Int) * x * y * z

theorem prime_dvd_of_dvd_cube {p : Nat} {a : Int} (hp : IsPrime p) (h : (p : Int) ∣ a ^ 3) :
    (p : Int) ∣ a := by
  have h1 : (p : Int) ∣ a * (a * a) := by
    have : a ^ 3 = a * (a * a) := by grind
    rwa [← this]
  rcases euclid_lemma_int hp h1 with ha | haa
  · exact ha
  · rcases euclid_lemma_int hp haa with ha1 | ha2
    · exact ha1
    · exact ha2

theorem prime_cubic_norm_eq_zero_imp {p : Nat} (hp : IsPrime p) :
    ∀ (x y z : Int), cubicNorm p x y z = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
  have hp2 : 2 ≤ p := hp.1
  have hp_ne : (p : Int) ≠ 0 := by omega
  have hgen : ∀ (N : Nat) (x y z : Int),
      x.natAbs + y.natAbs + z.natAbs ≤ N → cubicNorm p x y z = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
    intro N
    induction N with
    | zero =>
      intro x y z hN _
      omega
    | succ N' ih =>
      intro x y z hN hzero
      by_cases hall0 : x = 0 ∧ y = 0 ∧ z = 0
      · exact hall0
      · -- Step 1: p ∣ x^3 => p ∣ x, write x = p * x1
        have hx3 : (p : Int) ∣ x ^ 3 := by
          refine ⟨-(y ^ 3 + (p : Int) * z ^ 3 - 3 * x * y * z), ?_⟩
          unfold cubicNorm at hzero; grind
        rcases prime_dvd_of_dvd_cube hp hx3 with ⟨x1, hx1⟩
        have hstep1 : (p : Int) ^ 2 * x1 ^ 3 + y ^ 3 + (p : Int) * z ^ 3 - 3 * (p : Int) * x1 * y * z = 0 := by
          have hmul : (p : Int) * ((p : Int) ^ 2 * x1 ^ 3 + y ^ 3 + (p : Int) * z ^ 3 - 3 * (p : Int) * x1 * y * z) = (p : Int) * 0 := by
            unfold cubicNorm at hzero; rw [hx1] at hzero; grind
          exact Int.eq_of_mul_eq_mul_left hp_ne hmul
        have hy3 : (p : Int) ∣ y ^ 3 := by
          refine ⟨-((p : Int) * x1 ^ 3 + z ^ 3 - 3 * x1 * y * z), ?_⟩; grind
        rcases prime_dvd_of_dvd_cube hp hy3 with ⟨y1, hy1⟩
        have hstep2 : (p : Int) * x1 ^ 3 + (p : Int) ^ 2 * y1 ^ 3 + z ^ 3 - 3 * (p : Int) * x1 * y1 * z = 0 := by
          have hmul : (p : Int) * ((p : Int) * x1 ^ 3 + (p : Int) ^ 2 * y1 ^ 3 + z ^ 3 - 3 * (p : Int) * x1 * y1 * z) = (p : Int) * 0 := by
            rw [hy1] at hstep1; grind
          exact Int.eq_of_mul_eq_mul_left hp_ne hmul
        have hz3 : (p : Int) ∣ z ^ 3 := by
          refine ⟨-(x1 ^ 3 + (p : Int) * y1 ^ 3 - 3 * x1 * y1 * z), ?_⟩; grind
        rcases prime_dvd_of_dvd_cube hp hz3 with ⟨z1, hz1⟩
        have hrec : cubicNorm p x1 y1 z1 = 0 := by
          have hmul : (p : Int) * cubicNorm p x1 y1 z1 = (p : Int) * 0 := by
            unfold cubicNorm; rw [hz1] at hstep2; grind
          exact Int.eq_of_mul_eq_mul_left hp_ne hmul
        have hlt : x1.natAbs + y1.natAbs + z1.natAbs ≤ N' := by
          have hxabs : x.natAbs = p * x1.natAbs := by rw [hx1, Int.natAbs_mul]; simp
          have hyabs : y.natAbs = p * y1.natAbs := by rw [hy1, Int.natAbs_mul]; simp
          have hzabs : z.natAbs = p * z1.natAbs := by rw [hz1, Int.natAbs_mul]; simp
          have hpos : 0 < x1.natAbs + y1.natAbs + z1.natAbs := by
            by_cases h0 : x1.natAbs + y1.natAbs + z1.natAbs = 0
            · exfalso
              have : x1 = 0 ∧ y1 = 0 ∧ z1 = 0 := by omega
              rcases this with ⟨rfl, rfl, rfl⟩
              simp at hx1 hy1 hz1
              exact hall0 ⟨hx1, hy1, hz1⟩
            · omega
          have hmul2 : 2 * (x1.natAbs + y1.natAbs + z1.natAbs) ≤ p * (x1.natAbs + y1.natAbs + z1.natAbs) :=
            Nat.mul_le_mul_right _ hp2
          have hsum_eq : x.natAbs + y.natAbs + z.natAbs = p * (x1.natAbs + y1.natAbs + z1.natAbs) := by
            rw [hxabs, hyabs, hzabs]; grind
          omega
        rcases ih x1 y1 z1 hlt hrec with ⟨rfl, rfl, rfl⟩
        simp at hx1 hy1 hz1
        exact ⟨hx1, hy1, hz1⟩
  intro x y z hzero
  exact hgen (x.natAbs + y.natAbs + z.natAbs) x y z (Nat.le_refl _) hzero

theorem prime_cubic_norm_ge_one {p : Nat} (hp : IsPrime p) {x y z : Int}
    (hne : ¬ (x = 0 ∧ y = 0 ∧ z = 0)) :
    1 ≤ (cubicNorm p x y z).natAbs := by
  have h0 : cubicNorm p x y z ≠ 0 := fun h => hne (prime_cubic_norm_eq_zero_imp hp x y z h)
  have hpos : 0 < (cubicNorm p x y z).natAbs := Int.natAbs_pos.mpr h0
  omega

theorem multiplication_determinant (p : Nat) (x y z : Int) :
    x * (x*x - p*z*y) - p*z * (y*x - p*z*z) + p*y * (y*y - x*z) =
      cubicNorm p x y z := by
  unfold cubicNorm
  grind

end ThirdIntersection.CubicNorm
