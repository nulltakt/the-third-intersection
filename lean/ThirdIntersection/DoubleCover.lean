namespace ThirdIntersection.DoubleCover

open Lean.Grind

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

section SymmetricForms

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

/-- Characteristic-free Jacobi trace Tr(adj(M) * N) for symmetric 4x4 matrices M, N. -/
def trAdjProd (M N : SymMat4 R) : R :=
  cof00 M * N.m00 + cof11 M * N.m11 + cof22 M * N.m22 + cof33 M * N.m33
  + (2 : R) * (cof01 M * N.m01 + cof02 M * N.m02 + cof03 M * N.m03
               + cof12 M * N.m12 + cof13 M * N.m13 + cof23 M * N.m23)

def addSym4 (M N : SymMat4 R) : SymMat4 R :=
  ⟨M.m00 + N.m00, M.m01 + N.m01, M.m02 + N.m02, M.m03 + N.m03,
   M.m11 + N.m11, M.m12 + N.m12, M.m13 + N.m13,
   M.m22 + N.m22, M.m23 + N.m23, M.m33 + N.m33⟩

def scaleSym4 (t : R) (M : SymMat4 R) : SymMat4 R :=
  ⟨t * M.m00, t * M.m01, t * M.m02, t * M.m03,
   t * M.m11, t * M.m12, t * M.m13,
   t * M.m22, t * M.m23, t * M.m33⟩

set_option maxHeartbeats 4000000 in

theorem jacobi_trace_gradient_dual_specZ (M N : SymMat4 R) (eps : R) (heps : eps ^ 2 = 0) :
    symDet4 (addSym4 M (scaleSym4 eps N)) = symDet4 M + eps * trAdjProd M N := by
  unfold symDet4 addSym4 scaleSym4 trAdjProd cof00 cof01 cof02 cof03 cof11 cof12 cof13 cof22 cof23 cof33 det3
  grind

/-- Exact integral Del Pezzo deg-2 Artin-Schreier polynomials for an even-diagonal net M_Q:
    C_2 = Pf(M_Q) and Psi_4 = (det(M_Q) - Pf(M_Q)^2) / 4. -/
def dp2ConicC2 (a01 a02 a03 a12 a13 a23 : R) : R :=
  a01 * a23 - a02 * a13 + a03 * a12

def dp2QuarticPsi4 (d0 d1 d2 d3 a01 a02 a03 a12 a13 a23 : R) : R :=
  -(a01 ^ 2 * d2 * d3) + a01 * a02 * a12 * d3 - a01 * a03 * a12 * a23 + a01 * a03 * a13 * d2
  - a02 ^ 2 * d1 * d3 + a02 * a03 * a23 * d1 - a03 ^ 2 * d1 * d2 - a12 ^ 2 * d0 * d3
  + a12 * a13 * a23 * d0 - a13 ^ 2 * d0 * d2 - a23 ^ 2 * d0 * d1 + (4 : R) * d0 * d1 * d2 * d3

set_option maxHeartbeats 2000000 in

theorem integral_quadric_net_del_pezzo_deg2_specZ
    (d0 d1 d2 d3 a01 a02 a03 a12 a13 a23 w dC2 dPsi4 : R) :
    let M : SymMat4 R := ⟨(2:R)*d0, a01, a02, a03, (2:R)*d1, a12, a13, (2:R)*d2, a23, (2:R)*d3⟩
    let C2 := dp2ConicC2 a01 a02 a03 a12 a13 a23
    let Psi4 := dp2QuarticPsi4 d0 d1 d2 d3 a01 a02 a03 a12 a13 a23
    (symDet4 M = C2 ^ 2 + (4 : R) * Psi4) ∧
    ((4 : R) * (w ^ 2 + C2 * w - Psi4) = ((2 : R) * w + C2) ^ 2 - symDet4 M) ∧
    ((2 : R) = 0 → w ^ 2 + C2 * w = Psi4 → (2 : R) * w + C2 = 0 → dC2 * w - dPsi4 = 0 →
      C2 = 0 ∧ dC2 ^ 2 * Psi4 + dPsi4 ^ 2 = 0) := by
  dsimp only
  have hDet : symDet4 ⟨(2:R)*d0, a01, a02, a03, (2:R)*d1, a12, a13, (2:R)*d2, a23, (2:R)*d3⟩ =
      (dp2ConicC2 a01 a02 a03 a12 a13 a23) ^ 2 + (4 : R) * dp2QuarticPsi4 d0 d1 d2 d3 a01 a02 a03 a12 a13 a23 := by
    unfold symDet4 dp2ConicC2 dp2QuarticPsi4 det3; grind
  refine ⟨hDet, ?_, ?_⟩
  · rw [hDet]; grind
  · intro h2 hSurf hDw hDi
    have hC0 : dp2ConicC2 a01 a02 a03 a12 a13 a23 = 0 := by rw [h2] at hDw; grind
    have hw2 : w ^ 2 = dp2QuarticPsi4 d0 d1 d2 d3 a01 a02 a03 a12 a13 a23 := by rw [hC0] at hSurf; grind
    have hsq : dC2 ^ 2 * w ^ 2 = dPsi4 ^ 2 := by
      have : dC2 * w = dPsi4 := by grind
      calc dC2 ^ 2 * w ^ 2 = (dC2 * w) ^ 2 := by grind
        _ = dPsi4 ^ 2 := by rw [this]
    rw [hw2] at hsq
    refine ⟨hC0, ?_⟩
    have h2p : dPsi4 ^ 2 + dPsi4 ^ 2 = 0 := by
      calc dPsi4 ^ 2 + dPsi4 ^ 2 = (2 : R) * dPsi4 ^ 2 := by grind
        _ = 0 := by rw [h2]; grind
    rw [hsq]; exact h2p

end SymmetricForms

theorem even_sextic_cubic_changes :
    ∀ {R : Type} [Lean.Grind.CommRing R] (u v : R),
    let a := -u - 3
    let b := v - 4
    let c := 37*u - 5
    let d := 37*v - 4
    b^2 + 8*b - a^3 + 16*a = v^2 + u^3 + 9*u^2 + 11*u - 37 ∧
    d^2 + 8*d - c^3 - 4*c^2 + 368*c + 3200 =
      37^2 * (v^2 - 37*u^3 + 11*u^2 + 9*u + 1) := by
  intro R _ u v
  dsimp only
  constructor <;> grind

end ThirdIntersection.DoubleCover
