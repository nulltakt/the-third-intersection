import ThirdIntersection.DoubleCover

namespace ThirdIntersection.OrbitRigidity

open Lean.Grind
open ThirdIntersection.DoubleCover

theorem sl4_cartan_nontrivial_dichotomy
    (b0 b1 b2 b3 : Int)
    (h01 : b0 ≤ b1) (h12 : b1 ≤ b2) (h23 : b2 ≤ b3)
    (hsum : b0 + b1 + b2 + b3 = 0)
    (hne : b0 ≠ 0 ∨ b1 ≠ 0 ∨ b2 ≠ 0 ∨ b3 ≠ 0) :
    (b0 + b0 < 0 ∧ b0 + b1 < 0 ∧ b0 + b2 < 0) ∨
    (b0 + b0 < 0 ∧ b0 + b1 < 0 ∧ b1 + b1 < 0) := by
  omega

section AlgebraicIdentities

variable {R : Type} [CommRing R]

theorem sl4_rigidity_double_line_double_conic_and_node_specZ
    (m02 m03 m11 m12 m13 m22 m23 m33 : R) :
    (symDet4 ⟨0, 0, 0, m03, m11, m12, m13, m22, m23, m33⟩ = -(m03 ^ 2) * (m11 * m22 - m12 ^ 2)) ∧
    (symDet4 ⟨0, 0, m02, m03, 0, m12, m13, m22, m23, m33⟩ = (m02 * m13 - m03 * m12) ^ 2) ∧
    (symDet4 ⟨0, 0, m02, m03, m11, m12, m13, m22, m23, m33⟩ =
      m02 ^ 2 * (m13 ^ 2 - m11 * m33)
      + (2 : R) * m02 * m03 * (m11 * m23 - m12 * m13)
      + m03 ^ 2 * (m12 ^ 2 - m11 * m22)) := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold symDet4 det3; grind)

theorem universal_sl4_orbit_rigidity_specZ
    (b0 b1 b2 b3 : Int)
    (h01 : b0 ≤ b1) (h12 : b1 ≤ b2) (h23 : b2 ≤ b3)
    (hsum : b0 + b1 + b2 + b3 = 0)
    (hne : b0 ≠ 0 ∨ b1 ≠ 0 ∨ b2 ≠ 0 ∨ b3 ≠ 0)
    (m02 m03 m11 m12 m13 m22 m23 m33 : R) :
    ((b0 + b0 < 0 ∧ b0 + b1 < 0 ∧ b0 + b2 < 0) ∨
     (b0 + b0 < 0 ∧ b0 + b1 < 0 ∧ b1 + b1 < 0)) ∧
    (symDet4 ⟨0, 0, 0, m03, m11, m12, m13, m22, m23, m33⟩ = -(m03 ^ 2) * (m11 * m22 - m12 ^ 2)) ∧
    (symDet4 ⟨0, 0, m02, m03, 0, m12, m13, m22, m23, m33⟩ = (m02 * m13 - m03 * m12) ^ 2) :=
  ⟨sl4_cartan_nontrivial_dichotomy b0 b1 b2 b3 h01 h12 h23 hsum hne,
   (sl4_rigidity_double_line_double_conic_and_node_specZ m02 m03 m11 m12 m13 m22 m23 m33).1,
   (sl4_rigidity_double_line_double_conic_and_node_specZ m02 m03 m11 m12 m13 m22 m23 m33).2.1⟩

end AlgebraicIdentities

end ThirdIntersection.OrbitRigidity
