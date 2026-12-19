import ThirdIntersection.ProjectiveTriples

namespace ThirdIntersection.GeneralCubicSpecZ

open ThirdIntersection.UniversalSpecZ

abbrev CRing := Lean.Grind.CommRing

/-- General 10-parameter homogeneous ternary cubic over any commutative ring R. -/
structure Cubic10 (R : Type) where
  c300 : R
  c210 : R
  c201 : R
  c120 : R
  c111 : R
  c102 : R
  c030 : R
  c021 : R
  c012 : R
  c003 : R
  deriving Repr, DecidableEq

section CommRingGeneral
variable {R : Type} [CRing R]

/-- Evaluation F(x, y, z) of a 10-parameter ternary cubic. -/
def cEval (F : Cubic10 R) (P : Pt3 R) : R :=
  F.c300 * P.x * P.x * P.x + F.c210 * P.x * P.x * P.y + F.c201 * P.x * P.x * P.z
    + F.c120 * P.x * P.y * P.y + F.c111 * P.x * P.y * P.z + F.c102 * P.x * P.z * P.z
    + F.c030 * P.y * P.y * P.y + F.c021 * P.y * P.y * P.z + F.c012 * P.y * P.z * P.z
    + F.c003 * P.z * P.z * P.z

/-- Exact formal gradient grad F(P) = (dF/dx, dF/dy, dF/dz) over any commutative ring R. -/
def cGrad (F : Cubic10 R) (P : Pt3 R) : Pt3 R :=
  ⟨3 * F.c300 * P.x * P.x + 2 * F.c210 * P.x * P.y + 2 * F.c201 * P.x * P.z
     + F.c120 * P.y * P.y + F.c111 * P.y * P.z + F.c102 * P.z * P.z,
   F.c210 * P.x * P.x + 2 * F.c120 * P.x * P.y + F.c111 * P.x * P.z
     + 3 * F.c030 * P.y * P.y + 2 * F.c021 * P.y * P.z + F.c012 * P.z * P.z,
   F.c201 * P.x * P.x + F.c111 * P.x * P.y + 2 * F.c102 * P.x * P.z
     + F.c021 * P.y * P.y + 2 * F.c012 * P.y * P.z + 3 * F.c003 * P.z * P.z⟩

/-- Exact cubic polarization Pol_F(U, V) = [al^2 * be] F(al*U + be*V) = grad F(U) . V. -/
def cPol (F : Cubic10 R) (U V : Pt3 R) : R :=
  ptDot (cGrad F U) V

/-- Universal S_3-invariant 10-parameter lift of Tate's b_2. -/
def cB2 (F : Cubic10 R) : R :=
  F.c111 * F.c111 - F.c012 * F.c210 - F.c021 * F.c201 - F.c102 * F.c120

def hessCubic (F : Cubic10 R) : Cubic10 R :=
  { c300 := 3 * F.c102 * F.c120 * F.c300 - F.c102 * F.c210 * F.c210
              + F.c111 * F.c201 * F.c210 - F.c120 * F.c201 * F.c201
    c210 := 3 * F.c012 * F.c120 * F.c300 - F.c012 * F.c210 * F.c210
              - 3 * F.c021 * F.c111 * F.c300 + 2 * F.c021 * F.c201 * F.c210
              + 9 * F.c030 * F.c102 * F.c300 - 3 * F.c030 * F.c201 * F.c201
              - F.c102 * F.c120 * F.c210 + F.c111 * F.c111 * F.c210
    c201 := 9 * F.c003 * F.c120 * F.c300 - 3 * F.c003 * F.c210 * F.c210
              - 3 * F.c012 * F.c111 * F.c300 + 2 * F.c012 * F.c201 * F.c210
              + 3 * F.c021 * F.c102 * F.c300 - F.c021 * F.c201 * F.c201
              - F.c102 * F.c120 * F.c201 + F.c111 * F.c111 * F.c201
    c120 := 9 * F.c012 * F.c030 * F.c300 - F.c012 * F.c120 * F.c210
              - 3 * F.c021 * F.c021 * F.c300 + 2 * F.c021 * F.c120 * F.c201
              + 3 * F.c030 * F.c102 * F.c210 - 3 * F.c030 * F.c111 * F.c201
              - F.c102 * F.c120 * F.c120 + F.c111 * F.c111 * F.c120
    c111 := 27 * F.c003 * F.c030 * F.c300 - 3 * F.c003 * F.c120 * F.c210
              - 3 * F.c012 * F.c021 * F.c300 - F.c012 * F.c111 * F.c210
              + 3 * F.c012 * F.c120 * F.c201 + 3 * F.c021 * F.c102 * F.c210
              - F.c021 * F.c111 * F.c201 - 3 * F.c030 * F.c102 * F.c201
              - F.c102 * F.c111 * F.c120 + F.c111 * F.c111 * F.c111
    c102 := 9 * F.c003 * F.c021 * F.c300 - 3 * F.c003 * F.c111 * F.c210
              + 3 * F.c003 * F.c120 * F.c201 - 3 * F.c012 * F.c012 * F.c300
              + 2 * F.c012 * F.c102 * F.c210 - F.c021 * F.c102 * F.c201
              - F.c102 * F.c102 * F.c120 + F.c102 * F.c111 * F.c111
    c030 := 3 * F.c012 * F.c030 * F.c210 - F.c012 * F.c120 * F.c120
              - F.c021 * F.c021 * F.c210 + F.c021 * F.c111 * F.c120
    c021 := 9 * F.c003 * F.c030 * F.c210 - 3 * F.c003 * F.c120 * F.c120
              - F.c012 * F.c021 * F.c210 + 3 * F.c012 * F.c030 * F.c201
              - F.c021 * F.c021 * F.c201 + 2 * F.c021 * F.c102 * F.c120
              + F.c021 * F.c111 * F.c111 - 3 * F.c030 * F.c102 * F.c111
    c012 := 3 * F.c003 * F.c021 * F.c210 + 9 * F.c003 * F.c030 * F.c201
              - 3 * F.c003 * F.c111 * F.c120 - F.c012 * F.c012 * F.c210
              - F.c012 * F.c021 * F.c201 + 2 * F.c012 * F.c102 * F.c120
              + F.c012 * F.c111 * F.c111 - 3 * F.c030 * F.c102 * F.c102
    c003 := 3 * F.c003 * F.c021 * F.c201 - F.c012 * F.c012 * F.c201
              + F.c012 * F.c102 * F.c111 - F.c021 * F.c102 * F.c102 }

/-- Integral projective Hessian evaluation H_F(P). -/
def cHess (F : Cubic10 R) (P : Pt3 R) : R :=
  cEval (hessCubic F) P

/-- Classical 3x3 Hessian determinant det(Hess F(P)). -/
def detHessRaw (F : Cubic10 R) (P : Pt3 R) : R :=
  let hxx := 6 * F.c300 * P.x + 2 * F.c210 * P.y + 2 * F.c201 * P.z
  let hxy := 2 * F.c210 * P.x + 2 * F.c120 * P.y + F.c111 * P.z
  let hxz := 2 * F.c201 * P.x + F.c111 * P.y + 2 * F.c102 * P.z
  let hyy := 2 * F.c120 * P.x + 6 * F.c030 * P.y + 2 * F.c021 * P.z
  let hyz := F.c111 * P.x + 2 * F.c021 * P.y + 2 * F.c012 * P.z
  let hzz := 2 * F.c102 * P.x + 2 * F.c012 * P.y + 6 * F.c003 * P.z
  hxx * (hyy * hzz - hyz * hyz) - hxy * (hxy * hzz - hyz * hxz) + hxz * (hxy * hyz - hyy * hxz)

def wCoeffs (F : Cubic10 R) : Cubic10 R :=
  { c300 := F.c012 * F.c210 * F.c300 + F.c021 * F.c201 * F.c300
              + 4 * F.c102 * F.c120 * F.c300 - F.c102 * F.c210 * F.c210
              - F.c111 * F.c111 * F.c300 + F.c111 * F.c201 * F.c210 - F.c120 * F.c201 * F.c201
    c210 := F.c012 * F.c120 * F.c300 - F.c021 * F.c111 * F.c300
              + F.c021 * F.c201 * F.c210 + 3 * F.c030 * F.c102 * F.c300 - F.c030 * F.c201 * F.c201
    c201 := 3 * F.c003 * F.c120 * F.c300 - F.c003 * F.c210 * F.c210
              - F.c012 * F.c111 * F.c300 + F.c012 * F.c201 * F.c210 + F.c021 * F.c102 * F.c300
    c120 := 3 * F.c012 * F.c030 * F.c300 - F.c021 * F.c021 * F.c300
              + F.c021 * F.c120 * F.c201 + F.c030 * F.c102 * F.c210 - F.c030 * F.c111 * F.c201
    c111 := 9 * F.c003 * F.c030 * F.c300 - F.c003 * F.c120 * F.c210
              - F.c012 * F.c021 * F.c300 + F.c012 * F.c120 * F.c201
              + F.c021 * F.c102 * F.c210 - F.c030 * F.c102 * F.c201
    c102 := 3 * F.c003 * F.c021 * F.c300 - F.c003 * F.c111 * F.c210
              + F.c003 * F.c120 * F.c201 - F.c012 * F.c012 * F.c300 + F.c012 * F.c102 * F.c210
    c030 := 4 * F.c012 * F.c030 * F.c210 - F.c012 * F.c120 * F.c120
              - F.c021 * F.c021 * F.c210 + F.c021 * F.c030 * F.c201
              + F.c021 * F.c111 * F.c120 + F.c030 * F.c102 * F.c120 - F.c030 * F.c111 * F.c111
    c021 := 3 * F.c003 * F.c030 * F.c210 - F.c003 * F.c120 * F.c120
              + F.c012 * F.c030 * F.c201 + F.c021 * F.c102 * F.c120 - F.c030 * F.c102 * F.c111
    c012 := F.c003 * F.c021 * F.c210 + 3 * F.c003 * F.c030 * F.c201
              - F.c003 * F.c111 * F.c120 + F.c012 * F.c102 * F.c120 - F.c030 * F.c102 * F.c102
    c003 := F.c003 * F.c012 * F.c210 + 4 * F.c003 * F.c021 * F.c201
              + F.c003 * F.c102 * F.c120 - F.c003 * F.c111 * F.c111
              - F.c012 * F.c012 * F.c201 + F.c012 * F.c102 * F.c111 - F.c021 * F.c102 * F.c102 }

def cKappa (F : Cubic10 R) : R :=
  (wCoeffs F).c111

/-- Universal integral polarized-gradient functor S_G(P, Q) ∈ Z[c_ijk]^3 (Row 1 of M_F). -/
def cRowS (G : Cubic10 R) (P Q : Pt3 R) : Pt3 R :=
  ⟨3 * G.c300 * P.x * Q.x + G.c210 * (P.x * Q.y + P.y * Q.x) + G.c201 * (P.x * Q.z + P.z * Q.x)
     + G.c120 * P.y * Q.y + G.c111 * P.y * Q.z + G.c102 * P.z * Q.z,
   G.c210 * P.x * Q.x + G.c120 * (P.x * Q.y + P.y * Q.x) + G.c111 * P.z * Q.x
     + 3 * G.c030 * P.y * Q.y + G.c021 * (P.y * Q.z + P.z * Q.y) + G.c012 * P.z * Q.z,
   G.c201 * P.x * Q.x + G.c111 * P.x * Q.y + G.c102 * (P.x * Q.z + P.z * Q.x)
     + G.c021 * P.y * Q.y + G.c012 * (P.y * Q.z + P.z * Q.y) + 3 * G.c003 * P.z * Q.z⟩

/-- Mod-3 reduced integral Hessian row W_F(P, Q) ∈ Z[c_ijk]^3 (Row 2 of M_F). -/
def cRowW (F : Cubic10 R) (P Q : Pt3 R) : Pt3 R :=
  let w := wCoeffs F
  ⟨w.c300 * P.x * Q.x + w.c210 * (P.x * Q.y + P.y * Q.x) + w.c201 * (P.x * Q.z + P.z * Q.x)
     + w.c120 * P.y * Q.y + w.c111 * P.y * Q.z + w.c102 * P.z * Q.z,
   w.c210 * P.x * Q.x + w.c120 * (P.x * Q.y + P.y * Q.x) + w.c111 * P.z * Q.x
     + w.c030 * P.y * Q.y + w.c021 * (P.y * Q.z + P.z * Q.y) + w.c012 * P.z * Q.z,
   w.c201 * P.x * Q.x + w.c111 * P.x * Q.y + w.c102 * (P.x * Q.z + P.z * Q.x)
     + w.c021 * P.y * Q.y + w.c012 * (P.y * Q.z + P.z * Q.y) + w.c003 * P.z * Q.z⟩

/-- The three universal cross-product laws of M_F(P, Q) = [P x Q ; S_F(P, Q) ; W_F(P, Q)]. -/
def theta1 (F : Cubic10 R) (P Q : Pt3 R) : Pt3 R :=
  ptCross (cRowS F P Q) (cRowW F P Q)

def theta2 (F : Cubic10 R) (P Q : Pt3 R) : Pt3 R :=
  ptCross (ptCross P Q) (cRowS F P Q)

def theta3 (F : Cubic10 R) (P Q : Pt3 R) : Pt3 R :=
  ptCross (ptCross P Q) (cRowW F P Q)

/-- Determinant of the universal 10-parameter Sklyanin-Hessian matrix M_F(P, Q). -/
def detMCubic (F : Cubic10 R) (P Q : Pt3 R) : R :=
  ptDot (ptCross P Q) (theta1 F P Q)

def cycPt (P : Pt3 R) : Pt3 R := ⟨P.z, P.x, P.y⟩
def invCycPt (P : Pt3 R) : Pt3 R := ⟨P.y, P.z, P.x⟩

def cycCubic (F : Cubic10 R) : Cubic10 R :=
  { c300 := F.c003
    c210 := F.c102
    c201 := F.c012
    c120 := F.c201
    c111 := F.c111
    c102 := F.c021
    c030 := F.c300
    c021 := F.c210
    c012 := F.c120
    c003 := F.c030 }

theorem cEval_scale (F : Cubic10 R) (k : R) (P : Pt3 R) :
    cEval F (ptScale k P) = k * k * k * cEval F P := by
  unfold cEval ptScale; grind

theorem cEval_polarization (F : Cubic10 R) (al be : R) (U V : Pt3 R) :
    cEval F (ptAdd (ptScale al U) (ptScale be V)) =
      al * al * al * cEval F U + al * al * be * cPol F U V
      + al * be * be * cPol F V U + be * be * be * cEval F V := by
  unfold cEval cPol cGrad ptDot ptAdd ptScale; grind

theorem cGrad_dot_self (F : Cubic10 R) (P : Pt3 R) :
    ptDot (cGrad F P) P = 3 * cEval F P := by
  unfold cGrad cEval ptDot; grind

theorem cRowS_diag (G : Cubic10 R) (P : Pt3 R) :
    cRowS G P P = cGrad G P := by
  unfold cRowS cGrad; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩

theorem cRowW_diag_dot (F : Cubic10 R) (P : Pt3 R) :
    ptDot (cRowW F P P) P = cHess F P - cB2 F * cEval F P := by
  unfold cRowW wCoeffs cHess hessCubic cB2 cEval ptDot; grind

theorem theta2_explicit_pol (F : Cubic10 R) (P Q : Pt3 R) :
    theta2 F P Q = ptSub (ptScale (cPol F P Q) Q) (ptScale (cPol F Q P) P) := by
  unfold theta2 cPol cGrad cRowS ptCross ptDot ptSub ptScale
  simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩

theorem cRowS_scale_right (G : Cubic10 R) (k : R) (P Q : Pt3 R) :
    cRowS G P (ptScale k Q) = ptScale k (cRowS G P Q) := by
  unfold cRowS ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩

theorem cRowW_scale_right (F : Cubic10 R) (k : R) (P Q : Pt3 R) :
    cRowW F P (ptScale k Q) = ptScale k (cRowW F P Q) := by
  unfold cRowW ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩

theorem theta1_scale_right (F : Cubic10 R) (k : R) (P Q : Pt3 R) :
    theta1 F P (ptScale k Q) = ptScale (k * k) (theta1 F P Q) := by
  unfold theta1; rw [cRowS_scale_right, cRowW_scale_right]
  unfold ptCross ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩

theorem theta2_scale_right (F : Cubic10 R) (k : R) (P Q : Pt3 R) :
    theta2 F P (ptScale k Q) = ptScale (k * k) (theta2 F P Q) := by
  unfold theta2; rw [cRowS_scale_right]
  unfold ptCross ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩

theorem cubic10_integral_hessian_mod23_and_cyclic_symmetry (F : Cubic10 R) (P Q : Pt3 R) :
    8 * cHess F P = detHessRaw F P + 6 * F.c111 * F.c111 * cEval F P ∧
    ptScale 3 (cRowW F P Q) = ptSub (cRowS (hessCubic F) P Q) (ptScale (cB2 F) (cRowS F P Q)) ∧
    cEval (cycCubic F) (cycPt P) = cEval F P ∧
    cGrad (cycCubic F) (cycPt P) = cycPt (cGrad F P) ∧
    cHess (cycCubic F) (cycPt P) = cHess F P ∧
    cRowS (cycCubic F) (cycPt P) (cycPt Q) = cycPt (cRowS F P Q) ∧
    cRowW (cycCubic F) (cycPt P) (cycPt Q) = cycPt (cRowW F P Q) ∧
    theta1 (cycCubic F) (cycPt P) (cycPt Q) = cycPt (theta1 F P Q) := by
  have h1 : 8 * cHess F P = detHessRaw F P + 6 * F.c111 * F.c111 * cEval F P := by
    unfold cHess hessCubic detHessRaw cEval; grind
  have h2 : ptScale 3 (cRowW F P Q) = ptSub (cRowS (hessCubic F) P Q) (ptScale (cB2 F) (cRowS F P Q)) := by
    unfold cRowW wCoeffs cRowS hessCubic cB2 ptScale ptSub
    simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  have h3 : cEval (cycCubic F) (cycPt P) = cEval F P := by
    unfold cEval cycCubic cycPt; grind
  have h4 : cGrad (cycCubic F) (cycPt P) = cycPt (cGrad F P) := by
    unfold cGrad cycCubic cycPt; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  have h5 : cHess (cycCubic F) (cycPt P) = cHess F P := by
    unfold cHess hessCubic cEval cycCubic cycPt; grind
  have h6 : cRowS (cycCubic F) (cycPt P) (cycPt Q) = cycPt (cRowS F P Q) := by
    unfold cRowS cycCubic cycPt; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  have h7 : cRowW (cycCubic F) (cycPt P) (cycPt Q) = cycPt (cRowW F P Q) := by
    unfold cRowW wCoeffs cycCubic cycPt; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  have h8 : theta1 (cycCubic F) (cycPt P) (cycPt Q) = cycPt (theta1 F P Q) := by
    unfold theta1; rw [h6, h7]; rfl
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Exact Off-Curve Unipotent GL_3(Z[c_ijk]) Gauge Involution:
    M_F(Q, P) = [[-1, 0, 0], [-c111, 1, 0], [-kappa_F, 0, 1]] * M_F(P, Q). -/
theorem cubic10_offcurve_gauge_involution (F : Cubic10 R) (P Q : Pt3 R) :
    ptCross Q P = ptNegVec (ptCross P Q) ∧
    cRowS F Q P = ptSub (cRowS F P Q) (ptScale F.c111 (ptCross P Q)) ∧
    cRowW F Q P = ptSub (cRowW F P Q) (ptScale (cKappa F) (ptCross P Q)) ∧
    theta1 F Q P = ptSub (ptAdd (theta1 F P Q) (ptScale (cKappa F) (theta2 F P Q)))
                         (ptScale F.c111 (theta3 F P Q)) ∧
    theta2 F Q P = ptNegVec (theta2 F P Q) ∧
    theta3 F Q P = ptNegVec (theta3 F P Q) := by
  have hA : ptCross Q P = ptNegVec (ptCross P Q) := by
    unfold ptCross ptNegVec; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  have hS : cRowS F Q P = ptSub (cRowS F P Q) (ptScale F.c111 (ptCross P Q)) := by
    unfold cRowS ptCross ptSub ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  have hW : cRowW F Q P = ptSub (cRowW F P Q) (ptScale (cKappa F) (ptCross P Q)) := by
    unfold cRowW cKappa ptCross ptSub ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  have hT1 : theta1 F Q P = ptSub (ptAdd (theta1 F P Q) (ptScale (cKappa F) (theta2 F P Q)))
                                  (ptScale F.c111 (theta3 F P Q)) := by
    unfold theta1 theta2 theta3
    rw [hS, hW]
    unfold ptCross ptAdd ptSub ptScale
    simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  have hT2 : theta2 F Q P = ptNegVec (theta2 F P Q) := by
    unfold theta2; rw [hA, hS]
    unfold ptCross ptNegVec ptSub ptScale
    simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  have hT3 : theta3 F Q P = ptNegVec (theta3 F P Q) := by
    unfold theta3; rw [hA, hW]
    unfold ptCross ptNegVec ptSub ptScale
    simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  exact ⟨hA, hS, hW, hT1, hT2, hT3⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 800000 in

theorem cubic10_aronhold_hessian_sklyanin_det (F : Cubic10 R) (P Q : Pt3 R) :
    detMCubic F P Q = cHess F Q * cEval F P - cHess F P * cEval F Q := by
  have hstep : detMCubic F P Q =
      cPol F P Q * ptDot (cRowW F P Q) Q - cPol F Q P * ptDot (cRowW F P Q) P := by
    unfold detMCubic theta1
    rw [ptDot_cross_cyclic]
    have h2 := theta2_explicit_pol F P Q
    unfold theta2 at h2
    rw [h2]
    unfold ptDot ptSub ptScale; grind
  rw [hstep]
  unfold cPol cGrad cRowW wCoeffs cHess hessCubic cEval ptDot
  grind

theorem cubic10_aronhold_hessian_sklyanin_det_and_gauge (F : Cubic10 R) (P Q : Pt3 R)
    (hP : cEval F P = 0) (hQ : cEval F Q = 0) :
    detMCubic F P Q = 0 ∧
    ptDot (ptCross P Q) (theta1 F P Q) = 0 ∧
    ptDot (cRowS F P Q) (theta1 F P Q) = 0 ∧
    ptDot (cRowW F P Q) (theta1 F P Q) = 0 ∧
    projEq (theta1 F P Q) (theta2 F P Q) ∧
    projEq (theta1 F P Q) (theta3 F P Q) ∧
    projEq (theta2 F P Q) (theta3 F P Q) ∧
    projEq (theta1 F Q P) (theta1 F P Q) ∧
    projEq (theta2 F Q P) (theta2 F P Q) ∧
    projEq (theta3 F Q P) (theta3 F P Q) := by
  have hdet : detMCubic F P Q = 0 := by
    rw [cubic10_aronhold_hessian_sklyanin_det, hP, hQ]; grind
  have hcompat := ptCross_cross_compat (ptCross P Q) (cRowS F P Q) (cRowW F P Q)
  have h12 : projEq (theta1 F P Q) (theta2 F P Q) := by
    unfold projEq theta1 theta2; rw [hcompat.1]
    have hd : ptDot (ptCross P Q) (ptCross (cRowS F P Q) (cRowW F P Q)) = 0 := hdet
    rw [hd]; unfold ptScale ptZero; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  have h13 : projEq (theta1 F P Q) (theta3 F P Q) := by
    unfold projEq theta1 theta3; rw [hcompat.2.1]
    have hd : ptDot (ptCross P Q) (ptCross (cRowS F P Q) (cRowW F P Q)) = 0 := hdet
    rw [hd]; unfold ptScale ptZero; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  have h23 : projEq (theta2 F P Q) (theta3 F P Q) := by
    unfold projEq theta2 theta3; rw [hcompat.2.2]
    have hd : ptDot (ptCross P Q) (ptCross (cRowS F P Q) (cRowW F P Q)) = 0 := hdet
    rw [hd]; unfold ptScale ptZero; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  have hg := cubic10_offcurve_gauge_involution F P Q
  have hc1 : projEq (theta1 F Q P) (theta1 F P Q) := by
    unfold projEq; rw [hg.2.2.2.1]
    have h12' : ptCross (theta2 F P Q) (theta1 F P Q) = ptZero := by
      have h0 : ptCross (theta1 F P Q) (theta2 F P Q) = ptZero := h12
      unfold ptCross ptZero at h0 ⊢; simp only [Pt3.mk.injEq] at h0 ⊢
      exact ⟨by grind, by grind, by grind⟩
    have h13' : ptCross (theta3 F P Q) (theta1 F P Q) = ptZero := by
      have h0 : ptCross (theta1 F P Q) (theta3 F P Q) = ptZero := h13
      unfold ptCross ptZero at h0 ⊢; simp only [Pt3.mk.injEq] at h0 ⊢
      exact ⟨by grind, by grind, by grind⟩
    have hlin : ptCross (ptSub (ptAdd (theta1 F P Q) (ptScale (cKappa F) (theta2 F P Q)))
                               (ptScale F.c111 (theta3 F P Q))) (theta1 F P Q) =
        ptSub (ptScale (cKappa F) (ptCross (theta2 F P Q) (theta1 F P Q)))
              (ptScale F.c111 (ptCross (theta3 F P Q) (theta1 F P Q))) := by
      unfold ptCross ptAdd ptSub ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
    rw [hlin, h12', h13']
    unfold ptScale ptSub ptZero; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  have hc2 : projEq (theta2 F Q P) (theta2 F P Q) := by
    unfold projEq; rw [hg.2.2.2.2.1]
    unfold ptCross ptNegVec ptZero; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  have hc3 : projEq (theta3 F Q P) (theta3 F P Q) := by
    unfold projEq; rw [hg.2.2.2.2.2]
    unfold ptCross ptNegVec ptZero; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  exact ⟨hdet, hdet, ptDot_cross_self_left _ _, ptDot_cross_self_right _ _,
         h12, h13, h23, hc1, hc2, hc3⟩

theorem cubic10_offcurve_flex_hessian_identity (F : Cubic10 R) (P : Pt3 R) :
    ptCross (theta1 F P P) P =
      ptSub (ptScale (cEval F P) (cGrad (hessCubic F) P))
            (ptScale (cHess F P) (cGrad F P)) := by
  unfold theta1
  rw [ptCross_bac_cab, cRowS_diag, cGrad_dot_self, cRowW_diag_dot]
  have h3w := (cubic10_integral_hessian_mod23_and_cyclic_symmetry F P P).2.1
  rw [cRowS_diag, cRowS_diag] at h3w

  have h3w' : ptScale (3 * cEval F P) (cRowW F P P) =
      ptScale (cEval F P) (ptSub (cGrad (hessCubic F) P) (ptScale (cB2 F) (cGrad F P))) := by
    have hassoc : ptScale (3 * cEval F P) (cRowW F P P) =
        ptScale (cEval F P) (ptScale 3 (cRowW F P P)) := by
      unfold ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
    rw [hassoc, h3w]
  rw [h3w']
  unfold ptSub ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩

theorem cubic10_theta2_exact_polarization_closure (F : Cubic10 R) (P Q : Pt3 R) :
    cEval F (theta2 F P Q) =
      cPol F P Q * cPol F P Q * cPol F P Q * cEval F Q
      - cPol F Q P * cPol F Q P * cPol F Q P * cEval F P := by
  rw [theta2_explicit_pol]
  have hsub : ptSub (ptScale (cPol F P Q) Q) (ptScale (cPol F Q P) P) =
      ptAdd (ptScale (cPol F P Q) Q) (ptScale (-cPol F Q P) P) := by
    unfold ptSub ptAdd ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  rw [hsub, cEval_polarization]
  grind

/-- Exact Tangent Vector V_Z = grad F(P) x (0, 0, 1) = (Fy, -Fx, 0). -/
def tanVz (F : Cubic10 R) (P : Pt3 R) : Pt3 R :=
  ⟨(cGrad F P).y, -(cGrad F P).x, 0⟩

/-- Exact 13-term integer cofactor Q2 for Tangent-Hessian Identity (I2). -/
def tanQ2 (F : Cubic10 R) (P : Pt3 R) : R :=
  3 * F.c021 * F.c201 * P.z * P.z + 3 * F.c021 * F.c210 * P.y * P.z
    + 9 * F.c021 * F.c300 * P.x * P.z + 9 * F.c030 * F.c201 * P.y * P.z
    + 9 * F.c030 * F.c210 * P.y * P.y + 27 * F.c030 * F.c300 * P.x * P.y
    - 3 * F.c111 * F.c120 * P.y * P.z - 3 * F.c111 * F.c210 * P.x * P.z
    - 3 * F.c120 * F.c120 * P.y * P.y + 3 * F.c120 * F.c201 * P.x * P.z
    - 3 * F.c120 * F.c210 * P.x * P.y + 9 * F.c120 * F.c300 * P.x * P.x
    - 3 * F.c210 * F.c210 * P.x * P.x

/-- Exact 48-term integer cofactor Q1 for Tangent-Closure Identity (I1). -/
def tanQ1 (F : Cubic10 R) (P : Pt3 R) : R :=
  3 * F.c012 * F.c021 * F.c300 * P.z * P.z * P.z
    + 9 * F.c012 * F.c030 * F.c300 * P.y * P.z * P.z
    - F.c012 * F.c111 * F.c210 * P.z * P.z * P.z
    + F.c012 * F.c120 * F.c201 * P.z * P.z * P.z
    - F.c012 * F.c120 * F.c210 * P.y * P.z * P.z
    + 6 * F.c012 * F.c120 * F.c300 * P.x * P.z * P.z
    - 2 * F.c012 * F.c210 * F.c210 * P.x * P.z * P.z
    + 6 * F.c021 * F.c021 * F.c300 * P.y * P.z * P.z
    + 27 * F.c021 * F.c030 * F.c300 * P.y * P.y * P.z
    - F.c021 * F.c102 * F.c210 * P.z * P.z * P.z
    - 3 * F.c021 * F.c111 * F.c210 * P.y * P.z * P.z
    + 3 * F.c021 * F.c111 * F.c300 * P.x * P.z * P.z
    + 2 * F.c021 * F.c120 * F.c201 * P.y * P.z * P.z
    - 3 * F.c021 * F.c120 * F.c210 * P.y * P.y * P.z
    + 18 * F.c021 * F.c120 * F.c300 * P.x * P.y * P.z
    - 2 * F.c021 * F.c201 * F.c210 * P.x * P.z * P.z
    - 6 * F.c021 * F.c210 * F.c210 * P.x * P.y * P.z
    + 27 * F.c030 * F.c030 * F.c300 * P.y * P.y * P.y
    - 3 * F.c030 * F.c102 * F.c201 * P.z * P.z * P.z
    - 6 * F.c030 * F.c102 * F.c210 * P.y * P.z * P.z
    - 9 * F.c030 * F.c102 * F.c300 * P.x * P.z * P.z
    - 3 * F.c030 * F.c111 * F.c201 * P.y * P.z * P.z
    - 9 * F.c030 * F.c111 * F.c210 * P.y * P.y * P.z
    - 9 * F.c030 * F.c120 * F.c210 * P.y * P.y * P.y
    + 27 * F.c030 * F.c120 * F.c300 * P.x * P.y * P.y
    - 6 * F.c030 * F.c201 * F.c201 * P.x * P.z * P.z
    - 18 * F.c030 * F.c201 * F.c210 * P.x * P.y * P.z
    - 27 * F.c030 * F.c201 * F.c300 * P.x * P.x * P.z
    - 18 * F.c030 * F.c210 * F.c210 * P.x * P.y * P.y
    - 27 * F.c030 * F.c210 * F.c300 * P.x * P.x * P.y
    - 27 * F.c030 * F.c300 * F.c300 * P.x * P.x * P.x
    + F.c102 * F.c111 * F.c120 * P.z * P.z * P.z
    + 2 * F.c102 * F.c120 * F.c120 * P.y * P.z * P.z
    + F.c102 * F.c120 * F.c210 * P.x * P.z * P.z
    + F.c111 * F.c111 * F.c120 * P.y * P.z * P.z
    - F.c111 * F.c111 * F.c210 * P.x * P.z * P.z
    + 3 * F.c111 * F.c120 * F.c120 * P.y * P.y * P.z
    + 3 * F.c111 * F.c120 * F.c201 * P.x * P.z * P.z
    + 9 * F.c111 * F.c120 * F.c300 * P.x * P.x * P.z
    - 3 * F.c111 * F.c210 * F.c210 * P.x * P.x * P.z
    + 2 * F.c120 * F.c120 * F.c120 * P.y * P.y * P.y
    + 6 * F.c120 * F.c120 * F.c201 * P.x * P.y * P.z
    + 3 * F.c120 * F.c120 * F.c210 * P.x * P.y * P.y
    + 18 * F.c120 * F.c120 * F.c300 * P.x * P.x * P.y
    + 3 * F.c120 * F.c201 * F.c210 * P.x * P.x * P.z
    - 3 * F.c120 * F.c210 * F.c210 * P.x * P.x * P.y
    + 9 * F.c120 * F.c210 * F.c300 * P.x * P.x * P.x
    - 2 * F.c210 * F.c210 * F.c210 * P.x * P.x * P.x

set_option maxHeartbeats 400000 in

theorem cubic10_tangent_hessian_I2 (F : Cubic10 R) (P : Pt3 R) :
    cPol F (tanVz F P) P + P.z * P.z * cHess F P = tanQ2 F P * cEval F P := by
  unfold cPol tanVz cGrad cHess hessCubic tanQ2 cEval ptDot; grind

set_option maxRecDepth 16000 in
set_option maxHeartbeats 600000 in

theorem cubic10_tangent_closure_I1 (F : Cubic10 R) (P : Pt3 R) :
    cEval F (tanVz F P) - P.z * P.z * (theta1 F P P).z = tanQ1 F P * cEval F P := by
  unfold cEval tanVz theta1 cRowS cRowW wCoeffs cGrad tanQ1 ptCross; grind

theorem cubic10_tangent_linear_combination (F : Cubic10 R) (P : Pt3 R) (hF : cEval F P = 0) :
    ptScale P.z (theta1 F P P) =
      ptAdd (ptScale (theta1 F P P).z P) (ptScale (cHess F P) (tanVz F P)) := by
  have hfl := cubic10_offcurve_flex_hessian_identity F P
  rw [hF] at hfl
  have hcr := congrArg (fun v => ptCross v ⟨0, 0, 1⟩) hfl
  rw [ptCross_bac_cab] at hcr
  have hL : ptSub (ptScale (ptDot (theta1 F P P) ⟨0, 0, 1⟩) P) (ptScale (ptDot P ⟨0, 0, 1⟩) (theta1 F P P)) =
      ptSub (ptScale (theta1 F P P).z P) (ptScale P.z (theta1 F P P)) := by
    unfold ptDot ptSub ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  have hR : ptCross (ptSub (ptScale 0 (cGrad (hessCubic F) P)) (ptScale (cHess F P) (cGrad F P))) ⟨0, 0, 1⟩ =
      ptNegVec (ptScale (cHess F P) (tanVz F P)) := by
    unfold tanVz ptCross ptSub ptScale ptNegVec
    simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  rw [hL, hR] at hcr
  unfold ptSub ptScale ptNegVec at hcr
  unfold ptAdd ptScale
  simp only [Pt3.mk.injEq] at hcr ⊢
  exact ⟨by grind, by grind, by grind⟩

end CommRingGeneral

section DomainGeneral
variable {R : Type} [CRing R] [IsDomain R]

def LineFree (F : Cubic10 R) : Prop :=
  ∀ U V : Pt3 R, ptCross U V ≠ ptZero →
    ∃ al be : R, cEval F (ptAdd (ptScale al U) (ptScale be V)) ≠ 0

/-- Both tests quantify over R. Geometric smoothness is tested over an algebraic closure. -/
def SmoothCubic (F : Cubic10 R) : Prop :=
  LineFree F ∧ ∀ P : Pt3 R, cEval F P = 0 → P ≠ ptZero → cGrad F P ≠ ptZero

private theorem ptScale_eq_zero_iff (k : R) (V : Pt3 R) :
    ptScale k V = ptZero → k = 0 ∨ V = ptZero := by
  intro h
  unfold ptScale ptZero at h
  simp only [Pt3.mk.injEq] at h
  by_cases hk : k = 0
  · exact Or.inl hk
  · right
    have hx : V.x = 0 := (IsDomain.mul_eq_zero k V.x h.1).resolve_left hk
    have hy : V.y = 0 := (IsDomain.mul_eq_zero k V.y h.2.1).resolve_left hk
    have hz : V.z = 0 := (IsDomain.mul_eq_zero k V.z h.2.2).resolve_left hk
    cases V; unfold ptZero; simp only [Pt3.mk.injEq]; exact ⟨hx, hy, hz⟩

private theorem ptCross_zero_coord_scale (U V : Pt3 R) (h : ptCross U V = ptZero) :
    ptScale U.x V = ptScale V.x U ∧
    ptScale U.y V = ptScale V.y U ∧
    ptScale U.z V = ptScale V.z U := by
  unfold ptCross ptZero at h
  simp only [Pt3.mk.injEq] at h
  refine ⟨?_, ?_, ?_⟩ <;> (unfold ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩)

private theorem pt_ne_zero_coord (P : Pt3 R) (hP : P ≠ ptZero) :
    P.x ≠ 0 ∨ P.y ≠ 0 ∨ P.z ≠ 0 := by
  apply Classical.byContradiction
  intro h
  apply hP
  have hx : P.x = 0 := Classical.byContradiction (fun hx => h (Or.inl hx))
  have hy : P.y = 0 := Classical.byContradiction (fun hy => h (Or.inr (Or.inl hy)))
  have hz : P.z = 0 := Classical.byContradiction (fun hz => h (Or.inr (Or.inr hz)))
  cases P; unfold ptZero; simp only [Pt3.mk.injEq]; exact ⟨hx, hy, hz⟩

private theorem domain_cube_eq_zero (a : R) (h : a * a * a = 0) : a = 0 := by
  rcases IsDomain.mul_eq_zero (a * a) a h with h2 | h1
  · rcases IsDomain.mul_eq_zero a a h2 with ha | ha <;> exact ha
  · exact h1

private theorem domain_sq_ne_zero (a : R) (ha : a ≠ 0) : a * a ≠ 0 := by
  intro h; rcases IsDomain.mul_eq_zero a a h with h0 | h0 <;> exact ha h0

private theorem cEval_zero_of_projEq (F : Cubic10 R) (U V : Pt3 R)
    (hUV : projEq U V) (hVne : V ≠ ptZero) (hFV : cEval F V = 0) :
    cEval F U = 0 := by
  have hsc := ptCross_zero_coord_scale U V hUV
  rcases pt_ne_zero_coord V hVne with hx | hy | hz
  · have he := congrArg (cEval F) hsc.1
    rw [cEval_scale, cEval_scale, hFV] at he
    have he' : V.x * V.x * V.x * cEval F U = 0 := by grind
    rcases IsDomain.mul_eq_zero (V.x * V.x * V.x) (cEval F U) he' with h3 | h0
    · exact False.elim (hx (domain_cube_eq_zero V.x h3))
    · exact h0
  · have he := congrArg (cEval F) hsc.2.1
    rw [cEval_scale, cEval_scale, hFV] at he
    have he' : V.y * V.y * V.y * cEval F U = 0 := by grind
    rcases IsDomain.mul_eq_zero (V.y * V.y * V.y) (cEval F U) he' with h3 | h0
    · exact False.elim (hy (domain_cube_eq_zero V.y h3))
    · exact h0
  · have he := congrArg (cEval F) hsc.2.2
    rw [cEval_scale, cEval_scale, hFV] at he
    have he' : V.z * V.z * V.z * cEval F U = 0 := by grind
    rcases IsDomain.mul_eq_zero (V.z * V.z * V.z) (cEval F U) he' with h3 | h0
    · exact False.elim (hz (domain_cube_eq_zero V.z h3))
    · exact h0

private theorem projEq_trans_of_ne_zero (U V W : Pt3 R)
    (hUV : projEq U V) (hVW : projEq V W) (hVne : V ≠ ptZero) :
    projEq U W := by
  unfold projEq at hUV hVW ⊢
  rcases pt_ne_zero_coord V hVne with hx | hy | hz
  · have hcr : ptScale V.x (ptCross U W) = ptZero := by
      unfold ptCross ptZero at hUV hVW ⊢; unfold ptScale
      simp only [Pt3.mk.injEq] at hUV hVW ⊢
      exact ⟨by grind, by grind, by grind⟩
    exact (ptScale_eq_zero_iff V.x (ptCross U W) hcr).resolve_left hx
  · have hcr : ptScale V.y (ptCross U W) = ptZero := by
      unfold ptCross ptZero at hUV hVW ⊢; unfold ptScale
      simp only [Pt3.mk.injEq] at hUV hVW ⊢
      exact ⟨by grind, by grind, by grind⟩
    exact (ptScale_eq_zero_iff V.y (ptCross U W) hcr).resolve_left hy
  · have hcr : ptScale V.z (ptCross U W) = ptZero := by
      unfold ptCross ptZero at hUV hVW ⊢; unfold ptScale
      simp only [Pt3.mk.injEq] at hUV hVW ⊢
      exact ⟨by grind, by grind, by grind⟩
    exact (ptScale_eq_zero_iff V.z (ptCross U W) hcr).resolve_left hz

private theorem lineFree_cycCubic (F : Cubic10 R) (hLF : LineFree F) :
    LineFree (cycCubic F) := by
  intro U V hUV
  have hUV' : ptCross (invCycPt U) (invCycPt V) ≠ ptZero := by
    intro h0; apply hUV
    unfold invCycPt at h0
    unfold ptCross ptZero at h0 ⊢
    simp only [Pt3.mk.injEq] at h0 ⊢
    exact ⟨by grind, by grind, by grind⟩
  rcases hLF (invCycPt U) (invCycPt V) hUV' with ⟨al, be, hne⟩
  refine ⟨al, be, ?_⟩
  have hlin : ptAdd (ptScale al U) (ptScale be V) =
      cycPt (ptAdd (ptScale al (invCycPt U)) (ptScale be (invCycPt V))) := rfl
  rw [hlin, (cubic10_integral_hessian_mod23_and_cyclic_symmetry F _ U).2.2.1]
  exact hne

private theorem cEval_theta1_diag_of_z_ne_zero (F : Cubic10 R) (P : Pt3 R)
    (hF : cEval F P = 0) (hz : P.z ≠ 0) :
    cEval F (theta1 F P P) = 0 := by
  have hcomb := cubic10_tangent_linear_combination F P hF
  have hev := congrArg (cEval F) hcomb
  rw [cEval_scale, cEval_polarization, hF] at hev
  have hpolPV : cPol F P (tanVz F P) = 0 := by
    unfold cPol tanVz ptDot; grind
  have hI2 := cubic10_tangent_hessian_I2 F P
  rw [hF] at hI2
  have hpolVP : cPol F (tanVz F P) P = -(P.z * P.z * cHess F P) := by grind
  have hI1 := cubic10_tangent_closure_I1 F P
  rw [hF] at hI1
  have hFV : cEval F (tanVz F P) = P.z * P.z * (theta1 F P P).z := by grind
  rw [hpolPV, hpolVP, hFV] at hev
  have hprod : P.z * P.z * P.z * cEval F (theta1 F P P) = 0 := by grind
  rcases IsDomain.mul_eq_zero (P.z * P.z * P.z) (cEval F (theta1 F P P)) hprod with h3 | h0
  · exact False.elim (hz (domain_cube_eq_zero P.z h3))
  · exact h0

theorem cubic10_theta1_diag_curve_closure (F : Cubic10 R) (P : Pt3 R) (hF : cEval F P = 0) :
    cEval F (theta1 F P P) = 0 := by
  by_cases hP0 : P = ptZero
  · subst hP0
    have h0 : theta1 F ptZero ptZero = ptZero := by
      unfold theta1 cRowS cRowW ptCross ptZero
      simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
    rw [h0]; unfold cEval ptZero; grind
  · rcases pt_ne_zero_coord P hP0 with hx | hy | hz
    · -- Use cycCubic (cycCubic F) and cycPt (cycPt P), whose z-coord is P.x? Wait:

      have hsym1 := cubic10_integral_hessian_mod23_and_cyclic_symmetry F P P
      have hsym2 := cubic10_integral_hessian_mod23_and_cyclic_symmetry (cycCubic F) (cycPt P) (cycPt P)
      have hF2 : cEval (cycCubic (cycCubic F)) (cycPt (cycPt P)) = 0 := by
        rw [hsym2.2.2.1, hsym1.2.2.1, hF]
      have hz2 : (cycPt (cycPt P)).z ≠ 0 := hx
      have hcl2 := cEval_theta1_diag_of_z_ne_zero (cycCubic (cycCubic F)) (cycPt (cycPt P)) hF2 hz2
      rw [hsym2.2.2.2.2.2.2.2, hsym1.2.2.2.2.2.2.2] at hcl2
      rw [(cubic10_integral_hessian_mod23_and_cyclic_symmetry (cycCubic F) (cycPt (theta1 F P P)) P).2.2.1,
          (cubic10_integral_hessian_mod23_and_cyclic_symmetry F (theta1 F P P) P).2.2.1] at hcl2
      exact hcl2
    · -- cycPt (x, y, z) = (z, x, y) -> z-coord is P.y
      have hsym1 := cubic10_integral_hessian_mod23_and_cyclic_symmetry F P P
      have hF1 : cEval (cycCubic F) (cycPt P) = 0 := by rw [hsym1.2.2.1, hF]
      have hz1 : (cycPt P).z ≠ 0 := hy
      have hcl1 := cEval_theta1_diag_of_z_ne_zero (cycCubic F) (cycPt P) hF1 hz1
      rw [hsym1.2.2.2.2.2.2.2] at hcl1
      rw [(cubic10_integral_hessian_mod23_and_cyclic_symmetry F (theta1 F P P) P).2.2.1] at hcl1
      exact hcl1
    · exact cEval_theta1_diag_of_z_ne_zero F P hF hz

theorem cubic10_exact_flex_criterion_and_all3_curve_closure (F : Cubic10 R) (P Q : Pt3 R)
    (hLF : LineFree F) (hP : cEval F P = 0) (hQ : cEval F Q = 0) :
    (cGrad F P ≠ ptZero → (projEq (theta1 F P P) P ↔ cHess F P = 0)) ∧
    cEval F (theta1 F P Q) = 0 ∧
    cEval F (theta2 F P Q) = 0 ∧
    cEval F (theta3 F P Q) = 0 := by
  have hflex : cGrad F P ≠ ptZero → (projEq (theta1 F P P) P ↔ cHess F P = 0) := by
    intro hSm
    have hfl := cubic10_offcurve_flex_hessian_identity F P
    rw [hP] at hfl
    have hfl' : ptCross (theta1 F P P) P = ptScale (-cHess F P) (cGrad F P) := by
      rw [hfl]; unfold ptSub ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
    constructor
    · intro hproj
      unfold projEq at hproj; rw [hfl'] at hproj
      have hneg := (ptScale_eq_zero_iff (-cHess F P) (cGrad F P) hproj).resolve_right hSm
      grind
    · intro hH0
      unfold projEq; rw [hfl', hH0]
      unfold ptScale ptZero; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  have hcl2 : cEval F (theta2 F P Q) = 0 := by
    rw [cubic10_theta2_exact_polarization_closure, hP, hQ]; grind
  have hcomp := cubic10_aronhold_hessian_sklyanin_det_and_gauge F P Q hP hQ
  have hcl13 : cEval F (theta1 F P Q) = 0 ∧ cEval F (theta3 F P Q) = 0 := by
    by_cases ht2 : theta2 F P Q ≠ ptZero
    · exact ⟨cEval_zero_of_projEq F _ _ hcomp.2.2.2.2.1 ht2 hcl2,
             cEval_zero_of_projEq F _ _ (by
               unfold projEq at *; have h := hcomp.2.2.2.2.2.2.1
               unfold ptCross ptZero at h ⊢; simp only [Pt3.mk.injEq] at h ⊢
               exact ⟨by grind, by grind, by grind⟩) ht2 hcl2⟩
    · have ht2z : theta2 F P Q = ptZero := Classical.byContradiction (fun h => ht2 h)

      have hcr0 : ptCross P Q = ptZero := by
        apply Classical.byContradiction
        intro hcrne
        have hpols : cPol F P Q = 0 ∧ cPol F Q P = 0 := by
          have hexp := theta2_explicit_pol F P Q
          rw [ht2z] at hexp
          have hcP := congrArg (fun v => ptCross v P) hexp.symm
          have hP' : ptScale (cPol F P Q) (ptCross Q P) = ptZero := by
            have hstep : ptCross (ptSub (ptScale (cPol F P Q) Q) (ptScale (cPol F Q P) P)) P =
                ptScale (cPol F P Q) (ptCross Q P) := by
              unfold ptCross ptSub ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
            rw [hstep] at hcP; rw [hcP]; unfold ptCross ptZero
            simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
          have hQPne : ptCross Q P ≠ ptZero := by
            intro h0; apply hcrne
            unfold ptCross ptZero at h0 ⊢; simp only [Pt3.mk.injEq] at h0 ⊢
            exact ⟨by grind, by grind, by grind⟩
          have hp1 : cPol F P Q = 0 := (ptScale_eq_zero_iff _ _ hP').resolve_right hQPne
          have hcQ := congrArg (fun v => ptCross v Q) hexp.symm
          have hQ' : ptScale (-cPol F Q P) (ptCross P Q) = ptZero := by
            have hstep : ptCross (ptSub (ptScale (cPol F P Q) Q) (ptScale (cPol F Q P) P)) Q =
                ptScale (-cPol F Q P) (ptCross P Q) := by
              unfold ptCross ptSub ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
            rw [hstep] at hcQ; rw [hcQ]; unfold ptCross ptZero
            simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
          have hp2' : -cPol F Q P = 0 := (ptScale_eq_zero_iff _ _ hQ').resolve_right hcrne
          exact ⟨hp1, by grind⟩
        rcases hLF P Q hcrne with ⟨al, be, hne⟩
        rw [cEval_polarization, hP, hQ, hpols.1, hpols.2] at hne
        exact hne (by grind)

      have ht3z : theta3 F P Q = ptZero := by
        unfold theta3; rw [hcr0]; unfold ptCross ptZero
        simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
      have hcl3 : cEval F (theta3 F P Q) = 0 := by rw [ht3z]; unfold cEval ptZero; grind
      have hcl1 : cEval F (theta1 F P Q) = 0 := by
        by_cases hP0 : P = ptZero
        · subst hP0
          have hz0 : theta1 F ptZero Q = ptZero := by
            unfold theta1 cRowS cRowW ptCross ptZero
            simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
          rw [hz0]; unfold cEval ptZero; grind
        · have hsc := ptCross_zero_coord_scale P Q hcr0
          have hdiag := cubic10_theta1_diag_curve_closure F P hP
          rcases pt_ne_zero_coord P hP0 with hx | hy | hz
          · have hth := congrArg (fun V => theta1 F P V) hsc.1
            rw [theta1_scale_right, theta1_scale_right] at hth
            have hev := congrArg (cEval F) hth
            rw [cEval_scale, cEval_scale, hdiag] at hev
            have hev' : (P.x * P.x) * (P.x * P.x) * (P.x * P.x) * cEval F (theta1 F P Q) = 0 := by grind
            rcases IsDomain.mul_eq_zero _ _ hev' with h6 | h0
            · exact False.elim (domain_sq_ne_zero P.x hx (domain_cube_eq_zero (P.x * P.x) h6))
            · exact h0
          · have hth := congrArg (fun V => theta1 F P V) hsc.2.1
            rw [theta1_scale_right, theta1_scale_right] at hth
            have hev := congrArg (cEval F) hth
            rw [cEval_scale, cEval_scale, hdiag] at hev
            have hev' : (P.y * P.y) * (P.y * P.y) * (P.y * P.y) * cEval F (theta1 F P Q) = 0 := by grind
            rcases IsDomain.mul_eq_zero _ _ hev' with h6 | h0
            · exact False.elim (domain_sq_ne_zero P.y hy (domain_cube_eq_zero (P.y * P.y) h6))
            · exact h0
          · have hth := congrArg (fun V => theta1 F P V) hsc.2.2
            rw [theta1_scale_right, theta1_scale_right] at hth
            have hev := congrArg (cEval F) hth
            rw [cEval_scale, cEval_scale, hdiag] at hev
            have hev' : (P.z * P.z) * (P.z * P.z) * (P.z * P.z) * cEval F (theta1 F P Q) = 0 := by grind
            rcases IsDomain.mul_eq_zero _ _ hev' with h6 | h0
            · exact False.elim (domain_sq_ne_zero P.z hz (domain_cube_eq_zero (P.z * P.z) h6))
            · exact h0
      exact ⟨hcl1, hcl3⟩
  exact ⟨hflex, hcl13.1, hcl2, hcl13.2⟩

private theorem diag_ne_zero_of_z_ne_zero (F : Cubic10 R) (P : Pt3 R)
    (hLF : LineFree F) (hF : cEval F P = 0) (hSm : cGrad F P ≠ ptZero) (hz : P.z ≠ 0) :
    theta1 F P P ≠ ptZero := by
  intro ht1z

  have hVzP : ptCross (tanVz F P) P = ptScale (-P.z) (cGrad F P) := by
    have hgr := cGrad_dot_self F P
    rw [hF] at hgr
    have hraw : ptCross (tanVz F P) P =
        ptSub (ptScale (ptDot (cGrad F P) P) ⟨0, 0, 1⟩) (ptScale P.z (cGrad F P)) := by
      unfold tanVz ptCross ptDot ptSub ptScale
      simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
    rw [hraw, hgr]
    unfold ptSub ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  have hcrNe : ptCross (tanVz F P) P ≠ ptZero := by
    intro h0; rw [hVzP] at h0
    have hnz := (ptScale_eq_zero_iff (-P.z) (cGrad F P) h0).resolve_right hSm
    exact hz (by grind)

  have hH0 : cHess F P = 0 := by
    have hfl := (cubic10_exact_flex_criterion_and_all3_curve_closure F P P hLF hF hF).1 hSm
    apply hfl.mp
    unfold projEq; rw [ht1z]; unfold ptCross ptZero
    simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩

  have hpolPV : cPol F P (tanVz F P) = 0 := by unfold cPol tanVz ptDot; grind
  have hpolVP : cPol F (tanVz F P) P = 0 := by
    have hI2 := cubic10_tangent_hessian_I2 F P
    rw [hF, hH0] at hI2; grind
  have hFV : cEval F (tanVz F P) = 0 := by
    have hI1 := cubic10_tangent_closure_I1 F P
    have ht1z_z : (theta1 F P P).z = 0 := by rw [ht1z]; rfl
    rw [hF, ht1z_z] at hI1; grind

  rcases hLF (tanVz F P) P hcrNe with ⟨al, be, hne⟩
  rw [cEval_polarization, hFV, hpolVP, hpolPV, hF] at hne
  exact hne (by grind)

private theorem pt_ne_zero_of_grad_ne_zero (F : Cubic10 R) (P : Pt3 R) (hSm : cGrad F P ≠ ptZero) :
    P ≠ ptZero := by
  intro h0; subst h0; apply hSm
  unfold cGrad ptZero; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩

theorem cubic10_complete_tangential_specZ (F : Cubic10 R) (P : Pt3 R)
    (hLF : LineFree F) (hF : cEval F P = 0) (hSm : cGrad F P ≠ ptZero) :
    theta1 F P P ≠ ptZero := by
  rcases pt_ne_zero_coord P (pt_ne_zero_of_grad_ne_zero F P hSm) with hx | hy | hz
  · have hsym1 := cubic10_integral_hessian_mod23_and_cyclic_symmetry F P P
    have hsym2 := cubic10_integral_hessian_mod23_and_cyclic_symmetry (cycCubic F) (cycPt P) (cycPt P)
    have hLF2 : LineFree (cycCubic (cycCubic F)) := lineFree_cycCubic _ (lineFree_cycCubic _ hLF)
    have hF2 : cEval (cycCubic (cycCubic F)) (cycPt (cycPt P)) = 0 := by
      rw [hsym2.2.2.1, hsym1.2.2.1, hF]
    have hSm2 : cGrad (cycCubic (cycCubic F)) (cycPt (cycPt P)) ≠ ptZero := by
      rw [hsym2.2.2.2.1, hsym1.2.2.2.1]
      intro h0; apply hSm; unfold cycPt at h0; unfold ptZero at h0 ⊢
      cases hG : cGrad F P; rw [hG] at h0; simp only [Pt3.mk.injEq] at h0 ⊢
      exact ⟨h0.2.2, h0.1, h0.2.1⟩
    have hne2 := diag_ne_zero_of_z_ne_zero (cycCubic (cycCubic F)) (cycPt (cycPt P)) hLF2 hF2 hSm2 hx
    intro h0; apply hne2
    rw [hsym2.2.2.2.2.2.2.2, hsym1.2.2.2.2.2.2.2, h0]; rfl
  · have hsym1 := cubic10_integral_hessian_mod23_and_cyclic_symmetry F P P
    have hLF1 : LineFree (cycCubic F) := lineFree_cycCubic _ hLF
    have hF1 : cEval (cycCubic F) (cycPt P) = 0 := by rw [hsym1.2.2.1, hF]
    have hSm1 : cGrad (cycCubic F) (cycPt P) ≠ ptZero := by
      rw [hsym1.2.2.2.1]
      intro h0; apply hSm; unfold cycPt at h0; unfold ptZero at h0 ⊢
      cases hG : cGrad F P; rw [hG] at h0; simp only [Pt3.mk.injEq] at h0 ⊢
      exact ⟨h0.2.1, h0.2.2, h0.1⟩
    have hne1 := diag_ne_zero_of_z_ne_zero (cycCubic F) (cycPt P) hLF1 hF1 hSm1 hy
    intro h0; apply hne1
    rw [hsym1.2.2.2.2.2.2.2, h0]; rfl
  · exact diag_ne_zero_of_z_ne_zero F P hLF hF hSm hz

theorem cubic10_exact_chord_law_specZ (F : Cubic10 R) (P Q : Pt3 R)
    (hLF : LineFree F) (hP : cEval F P = 0) (hQ : cEval F Q = 0) :
    theta2 F P Q = ptZero ↔ projEq P Q := by
  constructor
  · intro ht2z
    unfold projEq
    apply Classical.byContradiction
    intro hcrne
    have hexp := theta2_explicit_pol F P Q
    rw [ht2z] at hexp
    have hcP := congrArg (fun v => ptCross v P) hexp.symm
    have hP' : ptScale (cPol F P Q) (ptCross Q P) = ptZero := by
      have hstep : ptCross (ptSub (ptScale (cPol F P Q) Q) (ptScale (cPol F Q P) P)) P =
          ptScale (cPol F P Q) (ptCross Q P) := by
        unfold ptCross ptSub ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
      rw [hstep] at hcP; rw [hcP]; unfold ptCross ptZero
      simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
    have hQPne : ptCross Q P ≠ ptZero := by
      intro h0; apply hcrne
      unfold ptCross ptZero at h0 ⊢; simp only [Pt3.mk.injEq] at h0 ⊢
      exact ⟨by grind, by grind, by grind⟩
    have hp1 : cPol F P Q = 0 := (ptScale_eq_zero_iff _ _ hP').resolve_right hQPne
    have hcQ := congrArg (fun v => ptCross v Q) hexp.symm
    have hQ' : ptScale (-cPol F Q P) (ptCross P Q) = ptZero := by
      have hstep : ptCross (ptSub (ptScale (cPol F P Q) Q) (ptScale (cPol F Q P) P)) Q =
          ptScale (-cPol F Q P) (ptCross P Q) := by
        unfold ptCross ptSub ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
      rw [hstep] at hcQ; rw [hcQ]; unfold ptCross ptZero
      simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
    have hp2 : cPol F Q P = 0 := by
      have hneg := (ptScale_eq_zero_iff _ _ hQ').resolve_right hcrne; grind
    rcases hLF P Q hcrne with ⟨al, be, hne⟩
    rw [cEval_polarization, hP, hQ, hp1, hp2] at hne
    exact hne (by grind)
  · intro hproj
    unfold theta2; rw [hproj]; unfold ptCross ptZero
    simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩

theorem cubic10_universal_bosma_lenstra_2law_completeness_specZ (F : Cubic10 R) (P Q : Pt3 R)
    (hLF : LineFree F) (hP : cEval F P = 0) (hSmP : cGrad F P ≠ ptZero)
    (hQ : cEval F Q = 0) (hSmQ : cGrad F Q ≠ ptZero) :
    theta1 F P Q ≠ ptZero ∨ theta2 F P Q ≠ ptZero := by
  by_cases h2 : theta2 F P Q ≠ ptZero
  · exact Or.inr h2
  · left
    have h2z : theta2 F P Q = ptZero := Classical.byContradiction (fun h => h2 h)
    have hproj : projEq P Q := (cubic10_exact_chord_law_specZ F P Q hLF hP hQ).mp h2z
    have hdiag : theta1 F P P ≠ ptZero := cubic10_complete_tangential_specZ F P hLF hP hSmP
    have hPne : P ≠ ptZero := pt_ne_zero_of_grad_ne_zero F P hSmP
    have hQne : Q ≠ ptZero := pt_ne_zero_of_grad_ne_zero F Q hSmQ
    have hsc := ptCross_zero_coord_scale P Q hproj
    intro ht1z
    rcases pt_ne_zero_coord P hPne with hx | hy | hz
    · have hQx : Q.x ≠ 0 := by
        intro h0; have he := hsc.1; rw [h0] at he
        have hzero : ptScale P.x Q = ptZero := by
          rw [he]; unfold ptScale ptZero; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
        exact hQne ((ptScale_eq_zero_iff P.x Q hzero).resolve_left hx)
      have hth := congrArg (fun V => theta1 F P V) hsc.1
      rw [theta1_scale_right, theta1_scale_right, ht1z] at hth
      have hzero : ptScale (Q.x * Q.x) (theta1 F P P) = ptZero := by
        rw [← hth]; unfold ptScale ptZero; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
      exact hdiag ((ptScale_eq_zero_iff _ _ hzero).resolve_left (domain_sq_ne_zero Q.x hQx))
    · have hQy : Q.y ≠ 0 := by
        intro h0; have he := hsc.2.1; rw [h0] at he
        have hzero : ptScale P.y Q = ptZero := by
          rw [he]; unfold ptScale ptZero; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
        exact hQne ((ptScale_eq_zero_iff P.y Q hzero).resolve_left hy)
      have hth := congrArg (fun V => theta1 F P V) hsc.2.1
      rw [theta1_scale_right, theta1_scale_right, ht1z] at hth
      have hzero : ptScale (Q.y * Q.y) (theta1 F P P) = ptZero := by
        rw [← hth]; unfold ptScale ptZero; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
      exact hdiag ((ptScale_eq_zero_iff _ _ hzero).resolve_left (domain_sq_ne_zero Q.y hQy))
    · have hQz : Q.z ≠ 0 := by
        intro h0; have he := hsc.2.2; rw [h0] at he
        have hzero : ptScale P.z Q = ptZero := by
          rw [he]; unfold ptScale ptZero; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
        exact hQne ((ptScale_eq_zero_iff P.z Q hzero).resolve_left hz)
      have hth := congrArg (fun V => theta1 F P V) hsc.2.2
      rw [theta1_scale_right, theta1_scale_right, ht1z] at hth
      have hzero : ptScale (Q.z * Q.z) (theta1 F P P) = ptZero := by
        rw [← hth]; unfold ptScale ptZero; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
      exact hdiag ((ptScale_eq_zero_iff _ _ hzero).resolve_left (domain_sq_ne_zero Q.z hQz))

end DomainGeneral

section Unification
variable {R : Type} [CRing R]

/-- Hesse cubic x^3 + y^3 + z^3 + d*x*y*z over Z[d]. -/
def hesseCubic (d : R) : Cubic10 R :=
  { c300 := 1, c210 := 0, c201 := 0, c120 := 0, c111 := d,
    c102 := 0, c030 := 1, c021 := 0, c012 := 0, c003 := 1 }

/-- Fermat / BSD 3-Selmer cubic a*x^3 + b*y^3 + c*z^3 over Z[a, b, c]. -/
def fermatCubic (a b c : R) : Cubic10 R :=
  { c300 := a, c210 := 0, c201 := 0, c120 := 0, c111 := 0,
    c102 := 0, c030 := b, c021 := 0, c012 := 0, c003 := c }

end Unification

section PointedGroupLaw
variable {R : Type} [CRing R] [IsDomain R]

/-- Universal 2-law chord-and-tangent star operation on any line-free 10-parameter cubic. -/
noncomputable def starPt (F : Cubic10 R) (P Q : Pt3 R) : Pt3 R :=
  open Classical in
  if theta2 F P Q = ptZero then theta1 F P Q else theta2 F P Q

noncomputable def addO (F : Cubic10 R) (O P Q : Pt3 R) : Pt3 R :=
  starPt F O (starPt F P Q)

/-- Universal non-flex negation law:
        -_O P := (O * O) * P. -/
noncomputable def negO (F : Cubic10 R) (O P : Pt3 R) : Pt3 R :=
  starPt F (starPt F O O) P

theorem cubic10_theta2_involution_exact (F : Cubic10 R) (P Q : Pt3 R)
    (hP : cEval F P = 0) (hQ : cEval F Q = 0) :
    theta2 F P (theta2 F P Q) = ptScale (cPol F P Q * cPol F P Q * cPol F P Q) Q := by
  have hR := theta2_explicit_pol F P Q
  rw [theta2_explicit_pol, hR]

  have h1 : cPol F P (ptSub (ptScale (cPol F P Q) Q) (ptScale (cPol F Q P) P)) =
      cPol F P Q * cPol F P Q := by
    have hPP : cPol F P P = 3 * cEval F P := cGrad_dot_self F P
    have hlin : cPol F P (ptSub (ptScale (cPol F P Q) Q) (ptScale (cPol F Q P) P)) =
        cPol F P Q * cPol F P Q - cPol F Q P * cPol F P P := by
      unfold cPol ptDot ptSub ptScale; grind
    rw [hlin, hPP, hP]; grind

  have h2 : cPol F (ptSub (ptScale (cPol F P Q) Q) (ptScale (cPol F Q P) P)) P =
      -(cPol F P Q * cPol F P Q * cPol F Q P) := by
    have htr : ∀ a b : R,
        cPol F (ptSub (ptScale a Q) (ptScale b P)) P =
          a * a * cPol F Q P - 2 * a * b * cPol F P Q + b * b * (3 * cEval F P) := by
      intro a b

      unfold cPol cGrad cEval ptDot ptSub ptScale; grind
    rw [htr (cPol F P Q) (cPol F Q P), hP]; grind
  rw [h1, h2]
  unfold ptSub ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩

private theorem projEq_theta1_of_tangent_chord_z (F : Cubic10 R) (P Q : Pt3 R)
    (hP : cEval F P = 0) (hQ : cEval F Q = 0) (hcr : ptCross P Q ≠ ptZero)
    (hpol0 : cPol F P Q = 0) (hz : P.z ≠ 0) :
    projEq (theta1 F P P) Q := by

  let D : Pt3 R := ptSub (ptScale P.z Q) (ptScale Q.z P)
  have hDne : D ≠ ptZero := by
    intro h0
    have hcr0 : ptScale P.z (ptCross P Q) = ptZero := by
      dsimp only [D] at h0
      unfold ptSub ptScale ptZero at h0
      unfold ptScale ptCross ptZero
      simp only [Pt3.mk.injEq] at h0 ⊢; exact ⟨by grind, by grind, by grind⟩
    exact hcr ((ptScale_eq_zero_iff P.z (ptCross P Q) hcr0).resolve_left hz)
  have hDz : D.z = 0 := by unfold D ptSub ptScale; grind
  have hDdot : ptDot (cGrad F P) D = 0 := by
    have hPP : ptDot (cGrad F P) P = 0 := by rw [cGrad_dot_self, hP]; grind
    have hPQ : ptDot (cGrad F P) Q = 0 := hpol0
    unfold D ptDot ptSub ptScale at *; grind

  have hDx : ptScale (cGrad F P).x D = ptScale (-D.y) (tanVz F P) := by
    unfold tanVz ptScale; simp only [Pt3.mk.injEq]
    have h1 : (cGrad F P).x * D.x + (cGrad F P).y * D.y = 0 := by
      unfold ptDot at hDdot; rw [hDz] at hDdot; grind
    exact ⟨by grind, by grind, by rw [hDz]; grind⟩
  have hDy : ptScale (cGrad F P).y D = ptScale D.x (tanVz F P) := by
    unfold tanVz ptScale; simp only [Pt3.mk.injEq]
    have h1 : (cGrad F P).x * D.x + (cGrad F P).y * D.y = 0 := by
      unfold ptDot at hDdot; rw [hDz] at hDdot; grind
    exact ⟨by grind, by grind, by rw [hDz]; grind⟩

  have hclaim : ∀ lam mu : R, lam ≠ 0 → mu ≠ 0 →
      ptScale (lam * P.z) Q = ptAdd (ptScale (lam * Q.z) P) (ptScale mu (tanVz F P)) →
      projEq (theta1 F P P) Q := by
    intro lam mu hlam hmu hlin
    have hev := congrArg (cEval F) hlin
    rw [cEval_scale, hQ, cEval_polarization, hP] at hev
    have hpolPV : cPol F P (tanVz F P) = 0 := by unfold cPol tanVz ptDot; grind
    have hI2 := cubic10_tangent_hessian_I2 F P; rw [hP] at hI2
    have hpolVP : cPol F (tanVz F P) P = -(P.z * P.z * cHess F P) := by grind
    have hI1 := cubic10_tangent_closure_I1 F P; rw [hP] at hI1
    have hFV : cEval F (tanVz F P) = P.z * P.z * (theta1 F P P).z := by grind
    rw [hpolPV, hpolVP, hFV] at hev
    have hfac : (P.z * P.z) * ((mu * mu) * (-(lam * Q.z) * cHess F P + mu * (theta1 F P P).z)) = 0 := by grind
    have hrel : mu * (theta1 F P P).z = lam * Q.z * cHess F P := by
      rcases IsDomain.mul_eq_zero (P.z * P.z) _ hfac with hz2 | hrest
      · exact False.elim (domain_sq_ne_zero P.z hz hz2)
      · rcases IsDomain.mul_eq_zero (mu * mu) _ hrest with hmu2 | h0
        · exact False.elim (domain_sq_ne_zero mu hmu hmu2)
        · grind

    have hcomb := cubic10_tangent_linear_combination F P hP
    have hcr0 : ptScale (lam * P.z * P.z) (ptCross (theta1 F P P) Q) = ptZero := by
      have hlhs : ptScale (lam * P.z * P.z) (ptCross (theta1 F P P) Q) =
          ptCross (ptScale P.z (theta1 F P P)) (ptScale (lam * P.z) Q) := by
        unfold ptCross ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
      rw [hlhs, hcomb, hlin]
      have hxp : ptCross (ptAdd (ptScale (theta1 F P P).z P) (ptScale (cHess F P) (tanVz F P)))
                         (ptAdd (ptScale (lam * Q.z) P) (ptScale mu (tanVz F P))) =
          ptScale (mu * (theta1 F P P).z - lam * Q.z * cHess F P) (ptCross P (tanVz F P)) := by
        unfold ptCross ptAdd ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
      rw [hxp, hrel]
      unfold ptScale ptZero; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
    have hscNe : lam * P.z * P.z ≠ 0 := by
      intro h0
      rcases IsDomain.mul_eq_zero (lam * P.z) P.z h0 with h1 | h2
      · rcases IsDomain.mul_eq_zero lam P.z h1 with hl | hz'
        · exact hlam hl
        · exact hz hz'
      · exact hz h2
    exact (ptScale_eq_zero_iff _ _ hcr0).resolve_left hscNe

  have hDxy : D.x ≠ 0 ∨ D.y ≠ 0 := by
    rcases pt_ne_zero_coord D hDne with hx | hy | hzz
    · exact Or.inl hx
    · exact Or.inr hy
    · exact False.elim (hzz hDz)
  have h1 : (cGrad F P).x * D.x + (cGrad F P).y * D.y = 0 := by
    unfold ptDot at hDdot; rw [hDz] at hDdot; grind

  by_cases hgx : (cGrad F P).x ≠ 0
  · by_cases hDy0 : D.y = 0
    · -- Then (cGrad F P).x * D.x = 0 -> D.x = 0, contradicting hDxy
      have hDx0 : D.x = 0 := by
        have : (cGrad F P).x * D.x = 0 := by rw [hDy0] at h1; grind
        exact (IsDomain.mul_eq_zero _ _ this).resolve_left hgx
      rcases hDxy with h | h
      · exact False.elim (h hDx0)
      · exact False.elim (h hDy0)
    · apply hclaim (cGrad F P).x (-D.y) hgx (by intro h0; exact hDy0 (by grind))
      have : ptScale ((cGrad F P).x * P.z) Q =
          ptAdd (ptScale ((cGrad F P).x * Q.z) P) (ptScale (cGrad F P).x D) := by
        unfold D ptAdd ptSub ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
      rw [this, hDx]
  · by_cases hgy : (cGrad F P).y ≠ 0
    · by_cases hDx0 : D.x = 0
      · have hDy0 : D.y = 0 := by
          have : (cGrad F P).y * D.y = 0 := by rw [hDx0] at h1; grind
          exact (IsDomain.mul_eq_zero _ _ this).resolve_left hgy
        rcases hDxy with h | h
        · exact False.elim (h hDx0)
        · exact False.elim (h hDy0)
      · apply hclaim (cGrad F P).y D.x hgy hDx0
        have : ptScale ((cGrad F P).y * P.z) Q =
            ptAdd (ptScale ((cGrad F P).y * Q.z) P) (ptScale (cGrad F P).y D) := by
          unfold D ptAdd ptSub ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
        rw [this, hDy]
    · -- Both gx = 0 and gy = 0 -> gz * P.z = 3*F(P) = 0 -> gz = 0 -> grad F(P) = 0 -> theta1 = 0
      have hgx0 : (cGrad F P).x = 0 := Classical.byContradiction (fun h => hgx h)
      have hgy0 : (cGrad F P).y = 0 := Classical.byContradiction (fun h => hgy h)
      have hgz0 : (cGrad F P).z = 0 := by
        have hgr := cGrad_dot_self F P; rw [hP] at hgr
        unfold ptDot at hgr; rw [hgx0, hgy0] at hgr
        have : (cGrad F P).z * P.z = 0 := by grind
        exact (IsDomain.mul_eq_zero _ _ this).resolve_right hz
      have hgr0 : cGrad F P = ptZero := by
        cases h : cGrad F P with
        | mk gx gy gz =>
          rw [h] at hgx0 hgy0 hgz0; unfold ptZero; simp only [Pt3.mk.injEq]; exact ⟨hgx0, hgy0, hgz0⟩
      unfold projEq theta1; rw [cRowS_diag, hgr0]
      unfold ptCross ptZero; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩

private theorem projEq_theta1_of_tangent_chord (F : Cubic10 R) (P Q : Pt3 R)
    (hP : cEval F P = 0) (hQ : cEval F Q = 0) (hcr : ptCross P Q ≠ ptZero)
    (hpol0 : cPol F P Q = 0) :
    projEq (theta1 F P P) Q := by
  have hPne : P ≠ ptZero := by
    intro h0; subst h0; apply hcr; unfold ptCross ptZero
    simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  rcases pt_ne_zero_coord P hPne with hx | hy | hz
  · have hsym1 := cubic10_integral_hessian_mod23_and_cyclic_symmetry F P Q
    have hsym2 := cubic10_integral_hessian_mod23_and_cyclic_symmetry (cycCubic F) (cycPt P) (cycPt Q)
    have hP2 : cEval (cycCubic (cycCubic F)) (cycPt (cycPt P)) = 0 := by
      rw [hsym2.2.2.1, hsym1.2.2.1, hP]
    have hQ2 : cEval (cycCubic (cycCubic F)) (cycPt (cycPt Q)) = 0 := by
      rw [(cubic10_integral_hessian_mod23_and_cyclic_symmetry (cycCubic F) (cycPt Q) P).2.2.1,
          (cubic10_integral_hessian_mod23_and_cyclic_symmetry F Q P).2.2.1, hQ]
    have hcr2 : ptCross (cycPt (cycPt P)) (cycPt (cycPt Q)) ≠ ptZero := by
      intro h0; apply hcr; unfold cycPt at h0; unfold ptCross ptZero at h0 ⊢
      simp only [Pt3.mk.injEq] at h0 ⊢; exact ⟨h0.2.2, h0.1, h0.2.1⟩
    have hpol2 : cPol (cycCubic (cycCubic F)) (cycPt (cycPt P)) (cycPt (cycPt Q)) = 0 := by
      unfold cPol; rw [hsym2.2.2.2.1, hsym1.2.2.2.1]
      have : ptDot (cycPt (cycPt (cGrad F P))) (cycPt (cycPt Q)) = ptDot (cGrad F P) Q := by
        unfold ptDot cycPt; grind
      rw [this]; exact hpol0
    have hres := projEq_theta1_of_tangent_chord_z (cycCubic (cycCubic F)) (cycPt (cycPt P)) (cycPt (cycPt Q))
        hP2 hQ2 hcr2 hpol2 hx
    rw [(cubic10_integral_hessian_mod23_and_cyclic_symmetry (cycCubic F) (cycPt P) (cycPt P)).2.2.2.2.2.2.2,
        (cubic10_integral_hessian_mod23_and_cyclic_symmetry F P P).2.2.2.2.2.2.2] at hres
    unfold projEq at hres ⊢; unfold cycPt at hres; unfold ptCross ptZero at hres ⊢
    simp only [Pt3.mk.injEq] at hres ⊢; exact ⟨hres.2.2, hres.1, hres.2.1⟩
  · have hsym1 := cubic10_integral_hessian_mod23_and_cyclic_symmetry F P Q
    have hP1 : cEval (cycCubic F) (cycPt P) = 0 := by rw [hsym1.2.2.1, hP]
    have hQ1 : cEval (cycCubic F) (cycPt Q) = 0 := by
      rw [(cubic10_integral_hessian_mod23_and_cyclic_symmetry F Q P).2.2.1, hQ]
    have hcr1 : ptCross (cycPt P) (cycPt Q) ≠ ptZero := by
      intro h0; apply hcr; unfold cycPt at h0; unfold ptCross ptZero at h0 ⊢
      simp only [Pt3.mk.injEq] at h0 ⊢; exact ⟨h0.2.1, h0.2.2, h0.1⟩
    have hpol1 : cPol (cycCubic F) (cycPt P) (cycPt Q) = 0 := by
      unfold cPol; rw [hsym1.2.2.2.1]
      have : ptDot (cycPt (cGrad F P)) (cycPt Q) = ptDot (cGrad F P) Q := by
        unfold ptDot cycPt; grind
      rw [this]; exact hpol0
    have hres := projEq_theta1_of_tangent_chord_z (cycCubic F) (cycPt P) (cycPt Q) hP1 hQ1 hcr1 hpol1 hy
    rw [(cubic10_integral_hessian_mod23_and_cyclic_symmetry F P P).2.2.2.2.2.2.2] at hres
    unfold projEq at hres ⊢; unfold cycPt at hres; unfold ptCross ptZero at hres ⊢
    simp only [Pt3.mk.injEq] at hres ⊢; exact ⟨hres.2.1, hres.2.2, hres.1⟩
  · exact projEq_theta1_of_tangent_chord_z F P Q hP hQ hcr hpol0 hz

/-- Basic properties of `starPt`: non-vanishing, curve closure, commutativity, and projective invariance. -/
theorem starPt_ne_zero (F : Cubic10 R) (P Q : Pt3 R)
    (hLF : LineFree F) (hP : cEval F P = 0) (hSmP : cGrad F P ≠ ptZero)
    (hQ : cEval F Q = 0) (hSmQ : cGrad F Q ≠ ptZero) :
    starPt F P Q ≠ ptZero := by
  unfold starPt
  by_cases h2 : theta2 F P Q = ptZero
  · rw [if_pos h2]
    exact (cubic10_universal_bosma_lenstra_2law_completeness_specZ F P Q hLF hP hSmP hQ hSmQ).resolve_right
      (fun h => h h2)
  · rw [if_neg h2]; exact h2

theorem starPt_on_curve (F : Cubic10 R) (P Q : Pt3 R)
    (hLF : LineFree F) (hP : cEval F P = 0) (hQ : cEval F Q = 0) :
    cEval F (starPt F P Q) = 0 := by
  have hcl := cubic10_exact_flex_criterion_and_all3_curve_closure F P Q hLF hP hQ
  unfold starPt
  split
  · exact hcl.2.1
  · exact hcl.2.2.1

theorem starPt_comm (F : Cubic10 R) (P Q : Pt3 R)
    (hP : cEval F P = 0) (hQ : cEval F Q = 0) :
    projEq (starPt F Q P) (starPt F P Q) := by
  have hg := cubic10_offcurve_gauge_involution F P Q
  have hc := cubic10_aronhold_hessian_sklyanin_det_and_gauge F P Q hP hQ
  have hiff : theta2 F Q P = ptZero ↔ theta2 F P Q = ptZero := by
    rw [hg.2.2.2.2.1]; unfold ptNegVec ptZero
    cases theta2 F P Q
    constructor <;> (intro h; simp only [Pt3.mk.injEq] at h ⊢; exact ⟨by grind, by grind, by grind⟩)
  unfold starPt
  by_cases h2 : theta2 F P Q = ptZero
  · rw [if_pos (hiff.mpr h2), if_pos h2]; exact hc.2.2.2.2.2.2.2.1
  · rw [if_neg (fun h => h2 (hiff.mp h)), if_neg h2]; exact hc.2.2.2.2.2.2.2.2.1

theorem starPt_projEq_right (F : Cubic10 R) (P Q1 Q2 : Pt3 R)
    (hLF : LineFree F) (hP : cEval F P = 0) (hSmP : cGrad F P ≠ ptZero)
    (hQ1 : cEval F Q1 = 0) (hSmQ1 : cGrad F Q1 ≠ ptZero)
    (hQ2 : cEval F Q2 = 0) (hSmQ2 : cGrad F Q2 ≠ ptZero)
    (hQeq : projEq Q1 Q2) :
    projEq (starPt F P Q1) (starPt F P Q2) := by
  have hQ1ne := pt_ne_zero_of_grad_ne_zero F Q1 hSmQ1
  have hQ2ne := pt_ne_zero_of_grad_ne_zero F Q2 hSmQ2
  have hsc := ptCross_zero_coord_scale Q1 Q2 hQeq

  have hiff : theta2 F P Q1 = ptZero ↔ theta2 F P Q2 = ptZero := by
    rw [cubic10_exact_chord_law_specZ F P Q1 hLF hP hQ1,
        cubic10_exact_chord_law_specZ F P Q2 hLF hP hQ2]
    exact ⟨fun h => projEq_trans_of_ne_zero P Q1 Q2 h hQeq hQ1ne,
           fun h => projEq_trans_of_ne_zero P Q2 Q1 h (by
             unfold projEq ptCross ptZero at hQeq ⊢; simp only [Pt3.mk.injEq] at hQeq ⊢
             exact ⟨by grind, by grind, by grind⟩) hQ2ne⟩
  have hscale_proj : ∀ (f : Pt3 R → Pt3 R),
      (∀ k V, f (ptScale k V) = ptScale (k * k) (f V)) →
      projEq (f Q1) (f Q2) := by
    intro f hhom
    rcases pt_ne_zero_coord Q1 hQ1ne with hx | hy | hz
    · have hQ2x : Q2.x ≠ 0 := by
        intro h0; have he := hsc.1; rw [h0] at he
        have hz0 : ptScale Q1.x Q2 = ptZero := by
          rw [he]; unfold ptScale ptZero; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
        exact hQ2ne ((ptScale_eq_zero_iff Q1.x Q2 hz0).resolve_left hx)
      have hf := congrArg f hsc.1; rw [hhom, hhom] at hf
      have hcr : ptScale (Q1.x * Q1.x) (ptCross (f Q1) (f Q2)) = ptZero := by
        have : ptScale (Q1.x * Q1.x) (ptCross (f Q1) (f Q2)) =
            ptCross (f Q1) (ptScale (Q1.x * Q1.x) (f Q2)) := by
          unfold ptCross ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
        rw [this, hf]; unfold ptCross ptScale ptZero
        simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
      exact (ptScale_eq_zero_iff _ _ hcr).resolve_left (domain_sq_ne_zero Q1.x hx)
    · have hQ2y : Q2.y ≠ 0 := by
        intro h0; have he := hsc.2.1; rw [h0] at he
        have hz0 : ptScale Q1.y Q2 = ptZero := by
          rw [he]; unfold ptScale ptZero; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
        exact hQ2ne ((ptScale_eq_zero_iff Q1.y Q2 hz0).resolve_left hy)
      have hf := congrArg f hsc.2.1; rw [hhom, hhom] at hf
      have hcr : ptScale (Q1.y * Q1.y) (ptCross (f Q1) (f Q2)) = ptZero := by
        have : ptScale (Q1.y * Q1.y) (ptCross (f Q1) (f Q2)) =
            ptCross (f Q1) (ptScale (Q1.y * Q1.y) (f Q2)) := by
          unfold ptCross ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
        rw [this, hf]; unfold ptCross ptScale ptZero
        simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
      exact (ptScale_eq_zero_iff _ _ hcr).resolve_left (domain_sq_ne_zero Q1.y hy)
    · have hQ2z : Q2.z ≠ 0 := by
        intro h0; have he := hsc.2.2; rw [h0] at he
        have hz0 : ptScale Q1.z Q2 = ptZero := by
          rw [he]; unfold ptScale ptZero; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
        exact hQ2ne ((ptScale_eq_zero_iff Q1.z Q2 hz0).resolve_left hz)
      have hf := congrArg f hsc.2.2; rw [hhom, hhom] at hf
      have hcr : ptScale (Q1.z * Q1.z) (ptCross (f Q1) (f Q2)) = ptZero := by
        have : ptScale (Q1.z * Q1.z) (ptCross (f Q1) (f Q2)) =
            ptCross (f Q1) (ptScale (Q1.z * Q1.z) (f Q2)) := by
          unfold ptCross ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
        rw [this, hf]; unfold ptCross ptScale ptZero
        simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
      exact (ptScale_eq_zero_iff _ _ hcr).resolve_left (domain_sq_ne_zero Q1.z hz)
  unfold starPt
  by_cases h2 : theta2 F P Q1 = ptZero
  · rw [if_pos h2, if_pos (hiff.mp h2)]
    exact hscale_proj (theta1 F P) (fun k V => theta1_scale_right F k P V)
  · rw [if_neg h2, if_neg (fun h => h2 (hiff.mpr h))]
    exact hscale_proj (theta2 F P) (fun k V => theta2_scale_right F k P V)

theorem cubic10_chord_tangent_involution_specZ (F : Cubic10 R) (P Q : Pt3 R)
    (hSmF : SmoothCubic F) (hP : cEval F P = 0) (hPne : P ≠ ptZero)
    (hQ : cEval F Q = 0) (hQne : Q ≠ ptZero) :
    projEq (starPt F P (starPt F P Q)) Q := by
  have hLF := hSmF.1
  have hSmP := hSmF.2 P hP hPne
  have hSmQ := hSmF.2 Q hQ hQne
  let Rpt := starPt F P Q
  have hR : cEval F Rpt = 0 := starPt_on_curve F P Q hLF hP hQ
  have hRne : Rpt ≠ ptZero := starPt_ne_zero F P Q hLF hP hSmP hQ hSmQ
  have hSmR := hSmF.2 Rpt hR hRne
  by_cases hPQ : projEq P Q
  · -- Case 2: P ~ Q, so Rpt = theta1(P, Q) ~ theta1(P, P)
    have ht2PQ : theta2 F P Q = ptZero := (cubic10_exact_chord_law_specZ F P Q hLF hP hQ).mpr hPQ
    have hR_eq_T1P : projEq Rpt (theta1 F P P) := by
      have h1 : starPt F P Q = Rpt := rfl
      have h2 : starPt F P P = theta1 F P P := by
        unfold starPt
        have hz : theta2 F P P = ptZero :=
          (cubic10_exact_chord_law_specZ F P P hLF hP hP).mpr (by
            unfold projEq ptCross ptZero; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩)
        rw [if_pos hz]
      rw [← h1, ← h2]
      exact starPt_projEq_right F P Q P hLF hP hSmP hQ hSmQ hP hSmP (by
        unfold projEq ptCross ptZero at hPQ ⊢; simp only [Pt3.mk.injEq] at hPQ ⊢
        exact ⟨by grind, by grind, by grind⟩)
    have hT1ne : theta1 F P P ≠ ptZero := cubic10_complete_tangential_specZ F P hLF hP hSmP
    have hT1F : cEval F (theta1 F P P) = 0 := cubic10_theta1_diag_curve_closure F P hP
    have hT1Sm : cGrad F (theta1 F P P) ≠ ptZero := hSmF.2 _ hT1F hT1ne
    have hstep1 : projEq (starPt F P Rpt) (starPt F P (theta1 F P P)) :=
      starPt_projEq_right F P Rpt (theta1 F P P) hLF hP hSmP hR hSmR hT1F hT1Sm hR_eq_T1P
    have hstep2 : projEq (starPt F P (theta1 F P P)) P := by
      by_cases hfl : projEq P (theta1 F P P)
      · -- Subcase 2a: P is a FLEX! So starPt F P (theta1 F P P) ~ starPt F P P = theta1 F P P ~ P
        have hs1 := starPt_projEq_right F P (theta1 F P P) P hLF hP hSmP hT1F hT1Sm hP hSmP (by
          unfold projEq ptCross ptZero at hfl ⊢; simp only [Pt3.mk.injEq] at hfl ⊢
          exact ⟨by grind, by grind, by grind⟩)
        have hs2 : starPt F P P = theta1 F P P := by
          unfold starPt; rw [if_pos ((cubic10_exact_chord_law_specZ F P P hLF hP hP).mpr (by
            unfold projEq ptCross ptZero; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩))]
        rw [hs2] at hs1
        exact projEq_trans_of_ne_zero _ (theta1 F P P) P hs1 (by
          unfold projEq ptCross ptZero at hfl ⊢; simp only [Pt3.mk.injEq] at hfl ⊢
          exact ⟨by grind, by grind, by grind⟩) hT1ne
      · -- Subcase 2b: P is NOT a flex! So starPt F P (theta1 F P P) = theta2 F P (theta1 F P P) = -Pol(T1, P) * P ~ P
        have ht2ne : theta2 F P (theta1 F P P) ≠ ptZero := by
          intro h0; exact hfl ((cubic10_exact_chord_law_specZ F P (theta1 F P P) hLF hP hT1F).mp h0)
        have hst : starPt F P (theta1 F P P) = theta2 F P (theta1 F P P) := by
          unfold starPt; rw [if_neg ht2ne]
        rw [hst, theta2_explicit_pol]
        have hpol0 : cPol F P (theta1 F P P) = 0 := by
          unfold cPol theta1; rw [cRowS_diag]; exact ptDot_cross_self_left _ _
        rw [hpol0]
        unfold projEq ptCross ptSub ptScale ptZero
        simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
    have hstep3 : projEq (starPt F P Rpt) P :=
      projEq_trans_of_ne_zero _ (starPt F P (theta1 F P P)) P hstep1 hstep2
        (starPt_ne_zero F P (theta1 F P P) hLF hP hSmP hT1F hT1Sm)
    exact projEq_trans_of_ne_zero _ P Q hstep3 hPQ hPne
  · -- Case 1: P ≠ Q, so Rpt = theta2 F P Q
    have ht2ne : theta2 F P Q ≠ ptZero := by
      intro h0; exact hPQ ((cubic10_exact_chord_law_specZ F P Q hLF hP hQ).mp h0)
    have hReq : Rpt = theta2 F P Q := by unfold Rpt starPt; rw [if_neg ht2ne]
    by_cases hPR : projEq P Rpt
    · -- Subcase 1b: P ~ Rpt = Pol(P, Q)*Q - Pol(Q, P)*P -> Pol(P, Q) = 0 (tangent chord)
      have hpol0 : cPol F P Q = 0 := by
        rw [hReq, theta2_explicit_pol] at hPR
        have h1 : ptScale (cPol F P Q) (ptCross P Q) = ptZero := by
          unfold projEq ptSub at hPR
          unfold ptCross ptScale ptZero at hPR ⊢
          simp only [Pt3.mk.injEq] at hPR ⊢; exact ⟨by grind, by grind, by grind⟩
        exact (ptScale_eq_zero_iff _ _ h1).resolve_right hPQ
      have hT1Q : projEq (theta1 F P P) Q := projEq_theta1_of_tangent_chord F P Q hP hQ hPQ hpol0
      have hT1ne : theta1 F P P ≠ ptZero := cubic10_complete_tangential_specZ F P hLF hP hSmP
      have hst1 : projEq (starPt F P Rpt) (starPt F P P) :=
        starPt_projEq_right F P Rpt P hLF hP hSmP hR hSmR hP hSmP (by
          unfold projEq ptCross ptZero at hPR ⊢; simp only [Pt3.mk.injEq] at hPR ⊢
          exact ⟨by grind, by grind, by grind⟩)
      have hst2 : starPt F P P = theta1 F P P := by
        unfold starPt; rw [if_pos ((cubic10_exact_chord_law_specZ F P P hLF hP hP).mpr (by
          unfold projEq ptCross ptZero; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩))]
      rw [hst2] at hst1
      exact projEq_trans_of_ne_zero _ (theta1 F P P) Q hst1 hT1Q hT1ne
    · -- Subcase 1a: P ≠ Rpt -> starPt F P Rpt = theta2 F P (theta2 F P Q) = Pol(P, Q)^3 * Q ~ Q
      have ht2PR : theta2 F P Rpt ≠ ptZero := by
        intro h0; exact hPR ((cubic10_exact_chord_law_specZ F P Rpt hLF hP hR).mp h0)
      have hst : starPt F P Rpt = theta2 F P Rpt := by unfold starPt; rw [if_neg ht2PR]
      rw [hst, hReq, cubic10_theta2_involution_exact F P Q hP hQ]
      unfold projEq ptCross ptScale ptZero
      simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩

theorem cubic10_nonflex_pointed_group_axioms_specZ (F : Cubic10 R) (O P Q : Pt3 R)
    (hSmF : SmoothCubic F)
    (hO : cEval F O = 0) (hOne : O ≠ ptZero)
    (hP : cEval F P = 0) (hPne : P ≠ ptZero)
    (hQ : cEval F Q = 0) (hQne : Q ≠ ptZero) :
    addO F O P Q ≠ ptZero ∧
    cEval F (addO F O P Q) = 0 ∧
    projEq (addO F O Q P) (addO F O P Q) ∧
    projEq (addO F O P O) P ∧
    projEq (addO F O P (negO F O P)) O := by
  have hLF := hSmF.1
  have hSmO := hSmF.2 O hO hOne
  have hSmP := hSmF.2 P hP hPne
  have hSmQ := hSmF.2 Q hQ hQne
  have hPQ : cEval F (starPt F P Q) = 0 := starPt_on_curve F P Q hLF hP hQ
  have hPQne : starPt F P Q ≠ ptZero := starPt_ne_zero F P Q hLF hP hSmP hQ hSmQ
  have hSmPQ := hSmF.2 _ hPQ hPQne
  have hQP : cEval F (starPt F Q P) = 0 := starPt_on_curve F Q P hLF hQ hP
  have hQPne : starPt F Q P ≠ ptZero := starPt_ne_zero F Q P hLF hQ hSmQ hP hSmP
  have hSmQP := hSmF.2 _ hQP hQPne
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact starPt_ne_zero F O (starPt F P Q) hLF hO hSmO hPQ hSmPQ
  · exact starPt_on_curve F O (starPt F P Q) hLF hO hPQ
  · unfold addO
    exact starPt_projEq_right F O (starPt F Q P) (starPt F P Q) hLF hO hSmO hQP hSmQP hPQ hSmPQ
      (starPt_comm F P Q hP hQ)
  · -- Identity: O * (P * O) ~ O * (O * P) ~ P
    unfold addO
    have hPO : cEval F (starPt F P O) = 0 := starPt_on_curve F P O hLF hP hO
    have hPOne : starPt F P O ≠ ptZero := starPt_ne_zero F P O hLF hP hSmP hO hSmO
    have hOP : cEval F (starPt F O P) = 0 := starPt_on_curve F O P hLF hO hP
    have hOPne : starPt F O P ≠ ptZero := starPt_ne_zero F O P hLF hO hSmO hP hSmP
    have h1 := starPt_projEq_right F O (starPt F P O) (starPt F O P) hLF hO hSmO
        hPO (hSmF.2 _ hPO hPOne) hOP (hSmF.2 _ hOP hOPne) (starPt_comm F O P hO hP)
    have h2 := cubic10_chord_tangent_involution_specZ F O P hSmF hO hOne hP hPne
    exact projEq_trans_of_ne_zero _ (starPt F O (starPt F O P)) P h1 h2
      (starPt_ne_zero F O (starPt F O P) hLF hO hSmO hOP (hSmF.2 _ hOP hOPne))
  · -- Non-flex inverse: O * (P * ((O * O) * P)) ~ O * (P * (P * (O * O))) ~ O * (O * O) ~ O
    unfold addO negO
    let OO := starPt F O O
    have hOO : cEval F OO = 0 := starPt_on_curve F O O hLF hO hO
    have hOOne : OO ≠ ptZero := starPt_ne_zero F O O hLF hO hSmO hO hSmO
    have hSmOO := hSmF.2 OO hOO hOOne
    have hOOP : cEval F (starPt F OO P) = 0 := starPt_on_curve F OO P hLF hOO hP
    have hOOPne : starPt F OO P ≠ ptZero := starPt_ne_zero F OO P hLF hOO hSmOO hP hSmP
    have hPOO : cEval F (starPt F P OO) = 0 := starPt_on_curve F P OO hLF hP hOO
    have hPOOne : starPt F P OO ≠ ptZero := starPt_ne_zero F P OO hLF hP hSmP hOO hSmOO
    have hs1 : projEq (starPt F P (starPt F OO P)) (starPt F P (starPt F P OO)) :=
      starPt_projEq_right F P (starPt F OO P) (starPt F P OO) hLF hP hSmP
        hOOP (hSmF.2 _ hOOP hOOPne) hPOO (hSmF.2 _ hPOO hPOOne) (starPt_comm F P OO hP hOO)
    have hs2 : projEq (starPt F P (starPt F P OO)) OO :=
      cubic10_chord_tangent_involution_specZ F P OO hSmF hP hPne hOO hOOne
    have hs12 : projEq (starPt F P (starPt F OO P)) OO :=
      projEq_trans_of_ne_zero _ (starPt F P (starPt F P OO)) OO hs1 hs2
        (starPt_ne_zero F P (starPt F P OO) hLF hP hSmP hPOO (hSmF.2 _ hPOO hPOOne))
    have hA : cEval F (starPt F P (starPt F OO P)) = 0 := starPt_on_curve F P _ hLF hP hOOP
    have hAne : starPt F P (starPt F OO P) ≠ ptZero :=
      starPt_ne_zero F P _ hLF hP hSmP hOOP (hSmF.2 _ hOOP hOOPne)
    have hs3 : projEq (starPt F O (starPt F P (starPt F OO P))) (starPt F O OO) :=
      starPt_projEq_right F O _ OO hLF hO hSmO hA (hSmF.2 _ hA hAne) hOO hSmOO hs12
    have hs4 : projEq (starPt F O OO) O :=
      cubic10_chord_tangent_involution_specZ F O O hSmF hO hOne hO hOne
    exact projEq_trans_of_ne_zero _ (starPt F O OO) O hs3 hs4
      (starPt_ne_zero F O OO hLF hO hSmO hOO hSmOO)

end PointedGroupLaw

section LiveAll4Chars

def gf16Mul (a b : Nat) : Nat :=
  let r0 := if b &&& 1 != 0 then a else 0
  let r1 := if b &&& 2 != 0 then r0 ^^^ (a <<< 1) else r0
  let r2 := if b &&& 4 != 0 then r1 ^^^ (a <<< 2) else r1
  let r3 := if b &&& 8 != 0 then r2 ^^^ (a <<< 3) else r2
  let r4 := if r3 &&& 64 != 0 then r3 ^^^ (19 <<< 2) else r3
  let r5 := if r4 &&& 32 != 0 then r4 ^^^ (19 <<< 1) else r4
  if r5 &&& 16 != 0 then r5 ^^^ 19 else r5

def f9Add (u v : Nat) : Nat := ((u % 3 + v % 3) % 3) + 3 * ((u / 3 + v / 3) % 3)
def f9Sub (u v : Nat) : Nat := ((u % 3 + 3 - v % 3) % 3) + 3 * ((u / 3 + 3 - v / 3) % 3)
def f9Mul (u v : Nat) : Nat :=
  let a := u % 3; let b := u / 3; let c := v % 3; let d := v / 3
  ((a * c + 3 * 9 - b * d) % 3) + 3 * ((a * d + b * c) % 3)

end LiveAll4Chars

end ThirdIntersection.GeneralCubicSpecZ
