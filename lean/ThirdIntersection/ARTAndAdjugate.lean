import ThirdIntersection.TateAronhold10SpecZ

namespace ThirdIntersection.ARTAndAdjugate

open Lean.Grind
open ThirdIntersection.TateAronhold10SpecZ

section ARTCoordinateEquivalence

variable {R : Type} [CommRing R]

/-- The canonical `S_3`-invariant shift `s = b*g*i + d*e*j` between the second-determinant model and ART (2005). -/
def sShift (F : Cubic10 R) : R :=
  F.c210 * F.c102 * F.c021 + F.c201 * F.c120 * F.c012

/-- `a_1 = m` (shared by both models). -/
def a1ART (F : Cubic10 R) : R := F.c111

/-- `a_2 = -(b*j + d*i + e*g)` (shared by both models). -/
def a2ART (F : Cubic10 R) : R := -(F.c210 * F.c012 + F.c201 * F.c021 + F.c120 * F.c102)

/-- Classical Artin–Rodriguez-Villegas–Tate (2005) `a_3^{ART}` (6 terms, all off-diagonal signs `-1`). -/
def a3ART (F : Cubic10 R) : R :=
  (9 : R) * F.c300 * F.c030 * F.c003 - (F.c300 * F.c021 * F.c012) - (F.c210 * F.c120 * F.c003)
  - (F.c210 * F.c102 * F.c021) - (F.c201 * F.c120 * F.c012) - (F.c201 * F.c102 * F.c030)

/-- Classical Artin–Rodriguez-Villegas–Tate (2005) `a_4^{ART}` (12 terms, `m`-free and `S_3`-invariant). -/
def a4ART (F : Cubic10 R) : R :=
  -(3 : R) * F.c300 * F.c120 * F.c021 * F.c003 + F.c300 * F.c120 * F.c012 * F.c012
  - (3 : R) * F.c300 * F.c102 * F.c030 * F.c012 + F.c300 * F.c102 * F.c021 * F.c021
  + F.c210 * F.c210 * F.c021 * F.c003 - (3 : R) * F.c210 * F.c201 * F.c030 * F.c003
  + F.c210 * F.c201 * F.c021 * F.c012 + F.c210 * F.c120 * F.c102 * F.c012
  + F.c210 * F.c102 * F.c102 * F.c030 + F.c201 * F.c201 * F.c030 * F.c012
  + F.c201 * F.c120 * F.c120 * F.c003 + F.c201 * F.c120 * F.c102 * F.c021

/-- Classical Artin–Rodriguez-Villegas–Tate (2005) `a_6^{ART}` (50 terms, `S_3`-invariant). -/
def a6ART (F : Cubic10 R) : R :=
  -(27 : R) * F.c300 * F.c300 * F.c030 * F.c030 * F.c003 * F.c003
  + (9 : R) * F.c300 * F.c300 * F.c030 * F.c021 * F.c012 * F.c003
  - (F.c300 * F.c300 * F.c030 * F.c012 * F.c012 * F.c012)
  - (F.c300 * F.c300 * F.c021 * F.c021 * F.c021 * F.c003)
  + (9 : R) * F.c300 * F.c210 * F.c120 * F.c030 * F.c003 * F.c003
  - (F.c300 * F.c210 * F.c120 * F.c021 * F.c012 * F.c003)
  - (3 : R) * F.c300 * F.c210 * F.c111 * F.c030 * F.c012 * F.c003
  + F.c300 * F.c210 * F.c111 * F.c021 * F.c021 * F.c003
  + (3 : R) * F.c300 * F.c210 * F.c102 * F.c030 * F.c021 * F.c003
  + (2 : R) * F.c300 * F.c210 * F.c102 * F.c030 * F.c012 * F.c012
  - (F.c300 * F.c210 * F.c102 * F.c021 * F.c021 * F.c012)
  + (3 : R) * F.c300 * F.c201 * F.c120 * F.c030 * F.c012 * F.c003
  + (2 : R) * F.c300 * F.c201 * F.c120 * F.c021 * F.c021 * F.c003
  - (F.c300 * F.c201 * F.c120 * F.c021 * F.c012 * F.c012)
  - (3 : R) * F.c300 * F.c201 * F.c111 * F.c030 * F.c021 * F.c003
  + F.c300 * F.c201 * F.c111 * F.c030 * F.c012 * F.c012
  + (9 : R) * F.c300 * F.c201 * F.c102 * F.c030 * F.c030 * F.c003
  - (F.c300 * F.c201 * F.c102 * F.c030 * F.c021 * F.c012)
  - (F.c300 * F.c120 * F.c120 * F.c120 * F.c003 * F.c003)
  + F.c300 * F.c120 * F.c120 * F.c111 * F.c012 * F.c003
  + (2 : R) * F.c300 * F.c120 * F.c120 * F.c102 * F.c021 * F.c003
  - (F.c300 * F.c120 * F.c120 * F.c102 * F.c012 * F.c012)
  - (F.c300 * F.c120 * F.c111 * F.c111 * F.c021 * F.c003)
  - (3 : R) * F.c300 * F.c120 * F.c111 * F.c102 * F.c030 * F.c003
  + F.c300 * F.c120 * F.c111 * F.c102 * F.c021 * F.c012
  + (2 : R) * F.c300 * F.c120 * F.c102 * F.c102 * F.c030 * F.c012
  - (F.c300 * F.c120 * F.c102 * F.c102 * F.c021 * F.c021)
  + F.c300 * F.c111 * F.c111 * F.c111 * F.c030 * F.c003
  - (F.c300 * F.c111 * F.c111 * F.c102 * F.c030 * F.c012)
  + F.c300 * F.c111 * F.c102 * F.c102 * F.c030 * F.c021
  - (F.c300 * F.c102 * F.c102 * F.c102 * F.c030 * F.c030)
  - (F.c210 * F.c210 * F.c210 * F.c030 * F.c003 * F.c003)
  + (2 : R) * F.c210 * F.c210 * F.c201 * F.c030 * F.c012 * F.c003
  - (F.c210 * F.c210 * F.c201 * F.c021 * F.c021 * F.c003)
  - (F.c210 * F.c210 * F.c120 * F.c102 * F.c021 * F.c003)
  + F.c210 * F.c210 * F.c111 * F.c102 * F.c030 * F.c003
  - (F.c210 * F.c210 * F.c102 * F.c102 * F.c030 * F.c012)
  + (2 : R) * F.c210 * F.c201 * F.c201 * F.c030 * F.c021 * F.c003
  - (F.c210 * F.c201 * F.c201 * F.c030 * F.c012 * F.c012)
  - (F.c210 * F.c201 * F.c120 * F.c120 * F.c012 * F.c003)
  + F.c210 * F.c201 * F.c120 * F.c111 * F.c021 * F.c003
  - (F.c210 * F.c201 * F.c120 * F.c102 * F.c030 * F.c003)
  - (F.c210 * F.c201 * F.c120 * F.c102 * F.c021 * F.c012)
  - (F.c210 * F.c201 * F.c111 * F.c111 * F.c030 * F.c003)
  + F.c210 * F.c201 * F.c111 * F.c102 * F.c030 * F.c012
  - (F.c210 * F.c201 * F.c102 * F.c102 * F.c030 * F.c021)
  - (F.c201 * F.c201 * F.c201 * F.c030 * F.c030 * F.c003)
  - (F.c201 * F.c201 * F.c120 * F.c120 * F.c021 * F.c003)
  + F.c201 * F.c201 * F.c120 * F.c111 * F.c030 * F.c003
  - (F.c201 * F.c201 * F.c120 * F.c102 * F.c030 * F.c012)

/-- Second-determinant coefficients `(a3New, a4New, a6New)` of `J_F` (`\kappa`, `a_4`, `a_6`). -/
def a3New (F : Cubic10 R) : R := a3ART F + (2 : R) * sShift F
def a4New (F : Cubic10 R) : R := a4ART F - a1ART F * sShift F
def a6New (F : Cubic10 R) : R := a6ART F - a3ART F * sShift F - (sShift F) ^ 2

/-- Homogeneous Long Weierstrass cubic polynomial `W(a1,a2,a3,a4,a6; X,Y,Z)`. -/
def weierEval (a1 a2 a3 a4 a6 X Y Z : R) : R :=
  Y ^ 2 * Z + a1 * X * Y * Z + a3 * Y * Z ^ 2
  - X ^ 3 - a2 * X ^ 2 * Z - a4 * X * Z ^ 2 - a6 * Z ^ 3

theorem art_weierstrass_translation_specZ (F : Cubic10 R) (X Y Z : R) :
    a3New F = (9 : R) * F.c300 * F.c030 * F.c003 - F.c300 * F.c021 * F.c012
              - F.c210 * F.c120 * F.c003 + F.c210 * F.c102 * F.c021
              + F.c201 * F.c120 * F.c012 - F.c201 * F.c102 * F.c030 ∧
    weierEval (a1ART F) (a2ART F) (a3ART F) (a4ART F) (a6ART F) X (Y + sShift F * Z) Z
      = weierEval (a1ART F) (a2ART F) (a3New F) (a4New F) (a6New F) X Y Z := by
  constructor
  · unfold a3New a3ART sShift; grind
  · unfold a3New a4New a6New weierEval; grind

set_option maxHeartbeats 4000000 in

theorem art_tate_invariants_exact_specZ (F : Cubic10 R) :
    let b2_A := (a1ART F) ^ 2 + (4 : R) * a2ART F
    let b4_A := a1ART F * a3ART F + (2 : R) * a4ART F
    let b6_A := (a3ART F) ^ 2 + (4 : R) * a6ART F
    let b4_N := a1ART F * a3New F + (2 : R) * a4New F
    let b6_N := (a3New F) ^ 2 + (4 : R) * a6New F
    b2_A = b2Univ F ∧ b4_A = b4Univ F ∧ b6_A = b6Univ F ∧
    b4_N = b4Univ F ∧ b6_N = b6Univ F := by
  dsimp only
  have hb2 : (a1ART F) ^ 2 + (4 : R) * a2ART F = b2Univ F := by
    unfold a1ART a2ART b2Univ; grind
  have hb4A : a1ART F * a3ART F + (2 : R) * a4ART F = b4Univ F := by
    unfold a1ART a3ART a4ART b4Univ; grind
  have hb6A : (a3ART F) ^ 2 + (4 : R) * a6ART F = b6Univ F := by
    unfold a3ART a6ART b6Univ; grind
  have hb4N : a1ART F * a3New F + (2 : R) * a4New F = a1ART F * a3ART F + (2 : R) * a4ART F := by
    unfold a3New a4New; grind
  have hb6N : (a3New F) ^ 2 + (4 : R) * a6New F = (a3ART F) ^ 2 + (4 : R) * a6ART F := by
    unfold a3New a6New; grind
  exact ⟨hb2, hb4A, hb6A, hb4N.trans hb4A, hb6N.trans hb6A⟩

/-- Transposition `x ↔ y` on `Cubic10 R`. -/
def swapXYCubic (F : Cubic10 R) : Cubic10 R :=
  ⟨F.c030, F.c120, F.c021, F.c210, F.c111, F.c012, F.c300, F.c201, F.c102, F.c003⟩

set_option maxHeartbeats 4000000 in

theorem art_s3_symmetry_and_weierstrass_specZ (F : Cubic10 R) (a1 a2 a3 a4 a6 : R) :
    (sShift (swapXYCubic F) = sShift F ∧ sShift (cycCubic F) = sShift F) ∧
    (a3ART (swapXYCubic F) = a3ART F ∧ a3ART (cycCubic F) = a3ART F) ∧
    (a4ART (swapXYCubic F) = a4ART F ∧ a4ART (cycCubic F) = a4ART F) ∧
    (a6ART (swapXYCubic F) = a6ART F ∧ a6ART (cycCubic F) = a6ART F) ∧
    (let E := weierCubic a1 a2 a3 a4 a6
     sShift E = 0 ∧ a1ART E = a1 ∧ a2ART E = a2 ∧ a3ART E = a3 ∧ a4ART E = a4 ∧ a6ART E = a6) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · unfold sShift swapXYCubic; grind
  · unfold sShift cycCubic; grind
  · unfold a3ART swapXYCubic; grind
  · unfold a3ART cycCubic; grind
  · unfold a4ART swapXYCubic; grind
  · unfold a4ART cycCubic; grind
  · unfold a6ART swapXYCubic; grind
  · unfold a6ART cycCubic; grind
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold sShift weierCubic; grind
    · unfold a1ART weierCubic; grind
    · unfold a2ART weierCubic; grind
    · unfold a3ART weierCubic; grind
    · unfold a4ART weierCubic; grind
    · unfold a6ART weierCubic; grind

end ARTCoordinateEquivalence

section AdjugateRank1

variable {R : Type} [CommRing R]

/-- General `3×3` matrix over a `CommRing R`. -/
structure Mat3 (R : Type) where
  m00 : R
  m01 : R
  m02 : R
  m10 : R
  m11 : R
  m12 : R
  m20 : R
  m21 : R
  m22 : R

/-- Determinant of a `3×3` matrix. -/
def detM3 (M : Mat3 R) : R :=
  M.m00 * (M.m11 * M.m22 - M.m12 * M.m21)
  - M.m01 * (M.m10 * M.m22 - M.m12 * M.m20)
  + M.m02 * (M.m10 * M.m21 - M.m11 * M.m20)

/-- Classical adjugate (transpose of cofactor matrix) of a `3×3` matrix. -/
def adjM3 (M : Mat3 R) : Mat3 R :=
  ⟨ M.m11 * M.m22 - M.m12 * M.m21, -(M.m01 * M.m22 - M.m02 * M.m21),   M.m01 * M.m12 - M.m02 * M.m11,
   -(M.m10 * M.m22 - M.m12 * M.m20),   M.m00 * M.m22 - M.m02 * M.m20, -(M.m00 * M.m12 - M.m02 * M.m10),
    M.m10 * M.m21 - M.m11 * M.m20, -(M.m00 * M.m21 - M.m01 * M.m20),   M.m00 * M.m11 - M.m01 * M.m10 ⟩

/-- Matrix-vector product `M * v` (right action). -/
def mulVec3 (M : Mat3 R) (v0 v1 v2 : R) : R × R × R :=
  (M.m00 * v0 + M.m01 * v1 + M.m02 * v2,
   M.m10 * v0 + M.m11 * v1 + M.m12 * v2,
   M.m20 * v0 + M.m21 * v1 + M.m22 * v2)

/-- Row-vector-matrix product `u^t * M` (left action). -/
def vecMul3 (u0 u1 u2 : R) (M : Mat3 R) : R × R × R :=
  (u0 * M.m00 + u1 * M.m10 + u2 * M.m20,
   u0 * M.m01 + u1 * M.m11 + u2 * M.m21,
   u0 * M.m02 + u1 * M.m12 + u2 * M.m22)

/-- Outer product `r * d^t` of two vectors in `R^3`. -/
def outer3 (r0 r1 r2 d0 d1 d2 : R) : Mat3 R :=
  ⟨r0 * d0, r0 * d1, r0 * d2,
   r1 * d0, r1 * d1, r1 * d2,
   r2 * d0, r2 * d1, r2 * d2⟩

/-- Scalar multiplication of a `3×3` matrix. -/
def smulM3 (c : R) (M : Mat3 R) : Mat3 R :=
  ⟨c * M.m00, c * M.m01, c * M.m02,
   c * M.m10, c * M.m11, c * M.m12,
   c * M.m20, c * M.m21, c * M.m22⟩

/-- Elementary row shear `E_{31}(-s) * M`: subtracts `s` times row 0 (`L`) from row 2 (`W`). -/
def rowShear31 (s : R) (M : Mat3 R) : Mat3 R :=
  ⟨M.m00, M.m01, M.m02,
   M.m10, M.m11, M.m12,
   M.m20 - s * M.m00, M.m21 - s * M.m01, M.m22 - s * M.m02⟩

theorem art_row_shear_equiv_specZ (s : R) (M : Mat3 R) (u v w r0 r1 r2 : R) :
    detM3 (rowShear31 s M) = detM3 M ∧
    vecMul3 (u + s * w) v w (rowShear31 s M) = vecMul3 u v w M ∧
    (mulVec3 M r0 r1 r2 = (0, 0, 0) → mulVec3 (rowShear31 s M) r0 r1 r2 = (0, 0, 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold detM3 rowShear31; grind
  · unfold vecMul3 rowShear31; exact Prod.ext (by grind) (Prod.ext (by grind) (by grind))
  · intro h
    unfold mulVec3 rowShear31 at *
    have h0 : M.m00 * r0 + M.m01 * r1 + M.m02 * r2 = 0 := congrArg Prod.fst h
    have h1 : M.m10 * r0 + M.m11 * r1 + M.m12 * r2 = 0 := congrArg (fun x => x.2.1) h
    have h2 : M.m20 * r0 + M.m21 * r1 + M.m22 * r2 = 0 := congrArg (fun x => x.2.2) h
    exact Prod.ext h0 (Prod.ext h1 (by grind))

theorem adj3_identities_and_all9_minors_specZ (M : Mat3 R) :
    let A := adjM3 M
    let D := detM3 M
    (mulVec3 M A.m00 A.m10 A.m20 = (D, 0, 0) ∧
     mulVec3 M A.m01 A.m11 A.m21 = (0, D, 0) ∧
     mulVec3 M A.m02 A.m12 A.m22 = (0, 0, D)) ∧
    (vecMul3 A.m00 A.m01 A.m02 M = (D, 0, 0) ∧
     vecMul3 A.m10 A.m11 A.m12 M = (0, D, 0) ∧
     vecMul3 A.m20 A.m21 A.m22 M = (0, 0, D)) ∧
    (A.m11 * A.m22 - A.m12 * A.m21 = D * M.m00 ∧
     A.m10 * A.m22 - A.m12 * A.m20 = -(D * M.m10) ∧
     A.m10 * A.m21 - A.m11 * A.m20 = D * M.m20 ∧
     A.m01 * A.m22 - A.m02 * A.m21 = -(D * M.m01) ∧
     A.m00 * A.m22 - A.m02 * A.m20 = D * M.m11 ∧
     A.m00 * A.m21 - A.m01 * A.m20 = -(D * M.m21) ∧
     A.m01 * A.m12 - A.m02 * A.m11 = D * M.m02 ∧
     A.m00 * A.m12 - A.m02 * A.m10 = -(D * M.m12) ∧
     A.m00 * A.m11 - A.m01 * A.m10 = D * M.m22) := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals (simp only [adjM3, detM3, mulVec3, vecMul3]; first | refine Prod.ext (by grind) (Prod.ext (by grind) (by grind)) | grind)

theorem adj3_rank1_outer_product_specZ (M : Mat3 R) (hdet : detM3 M = 0) :
    let A := adjM3 M

    (mulVec3 M A.m00 A.m10 A.m20 = (0, 0, 0) ∧
     mulVec3 M A.m01 A.m11 A.m21 = (0, 0, 0) ∧
     mulVec3 M A.m02 A.m12 A.m22 = (0, 0, 0) ∧
     vecMul3 A.m00 A.m01 A.m02 M = (0, 0, 0) ∧
     vecMul3 A.m10 A.m11 A.m12 M = (0, 0, 0) ∧
     vecMul3 A.m20 A.m21 A.m22 M = (0, 0, 0)) ∧

    (smulM3 A.m00 A = outer3 A.m00 A.m10 A.m20 A.m00 A.m01 A.m02 ∧
     smulM3 A.m01 A = outer3 A.m01 A.m11 A.m21 A.m00 A.m01 A.m02 ∧
     smulM3 A.m02 A = outer3 A.m02 A.m12 A.m22 A.m00 A.m01 A.m02 ∧
     smulM3 A.m10 A = outer3 A.m00 A.m10 A.m20 A.m10 A.m11 A.m12 ∧
     smulM3 A.m11 A = outer3 A.m01 A.m11 A.m21 A.m10 A.m11 A.m12 ∧
     smulM3 A.m12 A = outer3 A.m02 A.m12 A.m22 A.m10 A.m11 A.m12 ∧
     smulM3 A.m20 A = outer3 A.m00 A.m10 A.m20 A.m20 A.m21 A.m22 ∧
     smulM3 A.m21 A = outer3 A.m01 A.m11 A.m21 A.m20 A.m21 A.m22 ∧
     smulM3 A.m22 A = outer3 A.m02 A.m12 A.m22 A.m20 A.m21 A.m22) := by
  dsimp only
  have h := adj3_identities_and_all9_minors_specZ M
  rw [hdet] at h
  rcases h with ⟨⟨hr0, hr1, hr2⟩, ⟨hl0, hl1, hl2⟩, ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8⟩⟩
  refine ⟨⟨hr0, hr1, hr2, hl0, hl1, hl2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (unfold smulM3 outer3; congr 1 <;> grind)

end AdjugateRank1

theorem adj3_example_3_14_Z :
    let M : Mat3 Int := ⟨1, 1, -3, 6, -3, 0, 0, -81, 162⟩
    detM3 M = 0 ∧
    adjM3 M = smulM3 (-9 : Int) (outer3 (1 : Int) 2 1 54 (-9) 1) :=
  ⟨rfl, rfl⟩

end ThirdIntersection.ARTAndAdjugate
