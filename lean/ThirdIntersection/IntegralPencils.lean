import ThirdIntersection.QuaternionAndMonodromy

namespace ThirdIntersection.IntegralPencils

open Lean.Grind
open ThirdIntersection.LargePrimeGeometricSieve
open ThirdIntersection.QuaternionAndMonodromy

/-- `2` is a quadratic non-residue mod `3` (`3 ∣ x^2 - 2*y^2 → 3 ∣ x ∧ 3 ∣ y`). -/
theorem mod3_u2_anisotropic (x y : Int) (h : (3 : Int) ∣ x ^ 2 - 2 * y ^ 2) :
    (3 : Int) ∣ x ∧ (3 : Int) ∣ y := by
  have h1 : (3 : Int) ∣ x ^ 2 - (-1 : Int) * y ^ 2 := by
    rcases h with ⟨q, hq⟩
    refine ⟨q + y ^ 2, ?_⟩; grind
  exact mod3_sum_sq_anisotropic x y h1

def splitBasisSumQuad3 (a0 a1 a2 a3 : Int) : Int :=
  a0 ^ 2 + 6 * a0 * a1 - 9 * a1 ^ 2 + 3 * a2 ^ 2 + 6 * a2 * a3 - 3 * a3 ^ 2

theorem splitBasisSumQuad3_eq_quatNorm (a0 a1 a2 a3 : Int) :
    splitBasisSumQuad3 a0 a1 a2 a3 = quatNorm 3 2 (a0 + 3 * a1) a1 (a2 + a3) a3 := by
  unfold splitBasisSumQuad3 quatNorm; grind

/-- Exact determinant invariance under the unimodular row operations `(r0 + 3*r1, r1, r2 + r3, r3)`. -/
theorem det4_unimodular_row_ops {R : Type} [CommRing R]
    (a00 a01 a02 a03
     a10 a11 a12 a13
     a20 a21 a22 a23
     a30 a31 a32 a33 : R) :
    det4 (a00 + 3 * a10) (a01 + 3 * a11) (a02 + 3 * a12) (a03 + 3 * a13)
         a10 a11 a12 a13
         (a20 + a30) (a21 + a31) (a22 + a32) (a23 + a33)
         a30 a31 a32 a33 =
    det4 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 := by
  unfold det4; grind

theorem split_basis_fiberwise_brauer_obstruction :

    (det4 (18 : Int) 3 0 0 6 (-1) 0 0 0 0 6 0 0 0 0 (-6) = 1296 ∧

     (18 * 18 * 1 + 6 * 6 * (-9) = (0 : Int)) ∧
     (18 * 3 * 1 + 6 * (-1) * (-9) = (108 : Int)) ∧
     (3 * 3 * 1 + (-1) * (-1) * (-9) = (0 : Int)) ∧
     (6 * 6 * 3 = (108 : Int)) ∧ ((-6) * (-6) * (-3) = (-108 : Int))) ∧

    (det4 (0 : Int) 1 0 0 1 0 0 0 0 0 0 1 0 0 1 0 = 1) ∧

    (∀ (u0 : Int), ¬ ((3 : Int) ∣ u0) → ∀ (m : Nat) (k : Int), 0 ≤ 2 * (m : Int) - k + 1 →
     ∀ (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : Int),
       (3 : Int) ^ (2 * (m : Int) - k + 1).toNat ∣ u0 * splitBasisSumQuad3 a00 a10 a20 a30 →
       (3 : Int) ^ (2 * (m : Int) - k + 1).toNat ∣ u0 * splitBasisSumQuad3 a01 a11 a21 a31 →
       (3 : Int) ^ (2 * (m : Int) - k + 1).toNat ∣ u0 * splitBasisSumQuad3 a02 a12 a22 a32 →
       (3 : Int) ^ (2 * (m : Int) - k + 1).toNat ∣ u0 * splitBasisSumQuad3 a03 a13 a23 a33 →
       (3 : Int) ^ (4 * (m : Int) - 2 * k + 1).toNat ∣
         det4 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33) := by
  refine ⟨⟨by unfold det4; decide, by decide, by decide, by decide, by decide, by decide⟩,
          by unfold det4; decide, ?_⟩
  intro u0 hu0 m k he a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 h0 h1 h2 h3
  rw [splitBasisSumQuad3_eq_quatNorm] at h0 h1 h2 h3
  have hdvd := universal_quaternion_norm_sl4_no_integral_orbit isPrime_3 mod3_u2_anisotropic hu0 m k he
    (a00 + 3 * a10) (a01 + 3 * a11) (a02 + 3 * a12) (a03 + 3 * a13)
    a10 a11 a12 a13
    (a20 + a30) (a21 + a31) (a22 + a32) (a23 + a33)
    a30 a31 a32 a33
    h0 h1 h2 h3
  rwa [det4_unimodular_row_ops] at hdvd

/-- The displayed matrix of determinant 81 gives an integral pencil after division of the basis by three. -/
theorem brauer_cancellation_cross_block_sl4_integralization {R : Type} [CommRing R] (x y : R) :

    det4 (0 : R) 3 0 0 (-1) 0 3 0 3 0 0 0 0 1 0 3 = 81 ∧

    (let q (u0 u1 u2 u3 w0 w1 w2 w3 : R) :=
       x * (u0 * w0 - 9 * u1 * w1 + u2 * w2 - 9 * u3 * w3) +
       3 * y * (u0 * w1 + u1 * w0 + u2 * w3 + u3 * w2)
     q 0 (-1) 3 0   0 (-1) 3 0 = 0 ∧
     q 0 (-1) 3 0   3 0 0 1 = 0 ∧
     q 0 (-1) 3 0   0 3 0 0 = 27 * x ∧
     q 0 (-1) 3 0   0 0 0 3 = 27 * y ∧
     q 3 0 0 1      3 0 0 1 = 0 ∧
     q 3 0 0 1      0 3 0 0 = 27 * y ∧
     q 3 0 0 1      0 0 0 3 = -27 * x ∧
     q 0 3 0 0      0 3 0 0 = -81 * x ∧
     q 0 3 0 0      0 0 0 3 = 0 ∧
     q 0 0 0 3      0 0 0 3 = -81 * x) ∧
    det4 0 0 x y 0 0 y (-x) x y (-3 * x) 0 y (-x) 0 (-3 * x) = (x ^ 2 + y ^ 2) ^ 2 := by
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> ((try unfold det4); grind)

end ThirdIntersection.IntegralPencils
