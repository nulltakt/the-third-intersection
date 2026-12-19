namespace ThirdIntersection.Genus3PlaneQuarticSpecZ

open Lean.Grind

/-- Arbitrary 4x4 symmetric matrix over a CommRing R (10 independent entries). -/
structure SymMat4 (R : Type) where
  m00 : R
  m01 : R
  m02 : R
  m03 : R
  m11 : R
  m12 : R
  m13 : R
  m22 : R
  m23 : R
  m33 : R

section UniversalGenus3Quartic

variable {R : Type} [CommRing R]

def det3 (a b c d e f g h i : R) : R :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

def symDet4 (M : SymMat4 R) : R :=
  M.m00 * det3 M.m11 M.m12 M.m13 M.m12 M.m22 M.m23 M.m13 M.m23 M.m33
  - M.m01 * det3 M.m01 M.m12 M.m13 M.m02 M.m22 M.m23 M.m03 M.m23 M.m33
  + M.m02 * det3 M.m01 M.m11 M.m13 M.m02 M.m12 M.m23 M.m03 M.m13 M.m33
  - M.m03 * det3 M.m01 M.m11 M.m12 M.m02 M.m12 M.m22 M.m03 M.m13 M.m23

def cof00 (M : SymMat4 R) : R :=  det3 M.m11 M.m12 M.m13 M.m12 M.m22 M.m23 M.m13 M.m23 M.m33
def cof01 (M : SymMat4 R) : R := -det3 M.m01 M.m12 M.m13 M.m02 M.m22 M.m23 M.m03 M.m23 M.m33
def cof02 (M : SymMat4 R) : R :=  det3 M.m01 M.m11 M.m13 M.m02 M.m12 M.m23 M.m03 M.m13 M.m33
def cof03 (M : SymMat4 R) : R := -det3 M.m01 M.m11 M.m12 M.m02 M.m12 M.m22 M.m03 M.m13 M.m23

def cof11 (M : SymMat4 R) : R :=  det3 M.m00 M.m02 M.m03 M.m02 M.m22 M.m23 M.m03 M.m23 M.m33
def cof12 (M : SymMat4 R) : R := -det3 M.m00 M.m01 M.m03 M.m02 M.m12 M.m23 M.m03 M.m13 M.m33
def cof13 (M : SymMat4 R) : R :=  det3 M.m00 M.m01 M.m02 M.m02 M.m12 M.m22 M.m03 M.m13 M.m23
def cof22 (M : SymMat4 R) : R :=  det3 M.m00 M.m01 M.m03 M.m01 M.m11 M.m13 M.m03 M.m13 M.m33
def cof23 (M : SymMat4 R) : R := -det3 M.m00 M.m01 M.m02 M.m01 M.m11 M.m12 M.m03 M.m13 M.m23
def cof33 (M : SymMat4 R) : R :=  det3 M.m00 M.m01 M.m02 M.m01 M.m11 M.m12 M.m02 M.m12 M.m22

set_option maxHeartbeats 4000000 in

theorem steiner_vinnikov_adjugate_rank1_specZ (M : SymMat4 R) :
    (cof00 M * cof11 M - (cof01 M) ^ 2 = symDet4 M * (M.m22 * M.m33 - M.m23 ^ 2)) ∧
    (cof00 M * cof22 M - (cof02 M) ^ 2 = symDet4 M * (M.m11 * M.m33 - M.m13 ^ 2)) ∧
    (cof00 M * cof33 M - (cof03 M) ^ 2 = symDet4 M * (M.m11 * M.m22 - M.m12 ^ 2)) ∧
    (cof00 M * cof12 M - cof01 M * cof02 M = symDet4 M * (M.m13 * M.m23 - M.m12 * M.m33)) ∧
    (cof00 M * cof13 M - cof01 M * cof03 M = symDet4 M * (M.m12 * M.m23 - M.m13 * M.m22)) ∧
    (cof00 M * cof23 M - cof02 M * cof03 M = symDet4 M * (M.m12 * M.m13 - M.m11 * M.m23)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold cof00 cof11 cof01 symDet4 det3; grind
  · unfold cof00 cof22 cof02 symDet4 det3; grind
  · unfold cof00 cof33 cof03 symDet4 det3; grind
  · unfold cof00 cof12 cof01 cof02 symDet4 det3; grind
  · unfold cof00 cof13 cof01 cof03 symDet4 det3; grind
  · unfold cof00 cof23 cof02 cof03 symDet4 det3; grind

theorem genus3_nonflex_cubic_conic_jacobian_specZ
    (H W A B D0 D1 D2 D3 E D12 D23 Lhs Rhs E12 E23 EL ER : R)
    (hTan : (2 : R) * W + A + B = H)
    (hLine0 : W + D0 = H)

    (hC12 : D1 + D2 + D0 + E12 = (3 : R) * H)
    (hQ12 : E12 + A + B + D12 = (2 : R) * H)

    (hC23 : D2 + D3 + D0 + E23 = (3 : R) * H)
    (hQ23 : E23 + A + B + D23 = (2 : R) * H)

    (hCL  : D12 + D3 + D0 + EL = (3 : R) * H)
    (hQL  : EL + A + B + Lhs = (2 : R) * H)

    (hCR  : D1 + D23 + D0 + ER = (3 : R) * H)
    (hQR  : ER + A + B + Rhs = (2 : R) * H)

    (hC1  : D1 + D2 + D0 + E = (3 : R) * H) :
    (D12 - D0 = (D1 - D0) + (D2 - D0)) ∧
    (Lhs = Rhs) ∧
    (E = E12) := by
  refine ⟨?_, ?_, ?_⟩ <;> grind

end UniversalGenus3Quartic

end ThirdIntersection.Genus3PlaneQuarticSpecZ
