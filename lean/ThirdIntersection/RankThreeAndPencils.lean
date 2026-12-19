import ThirdIntersection.DoubleCover

namespace ThirdIntersection.RankThreeAndPencils

open Lean.Grind
open ThirdIntersection.DoubleCover

section Rank3Stratum

variable {R : Type} [CommRing R]

/-- Canonical block lift `M = [[A_3 + p*B_3, p*c], [p*c^T, p*d_3]]` of a rank-3 matrix mod p. -/
def sym4BlockRank3Lift
    (a00 a01 a02 a11 a12 a22
     b00 b01 b02 b11 b12 b22
     c0 c1 c2 d3 p : R) : SymMat4 R :=
  { m00 := a00 + p * b00
    m01 := a01 + p * b01
    m02 := a02 + p * b02
    m03 := p * c0
    m11 := a11 + p * b11
    m12 := a12 + p * b12
    m13 := p * c1
    m22 := a22 + p * b22
    m23 := p * c2
    m33 := p * d3 }

/-- Exact 3x3 determinant of the upper-left symmetric block `A_3`. -/
def symDet3 (a00 a01 a02 a11 a12 a22 : R) : R :=
  det3 a00 a01 a02 a01 a11 a12 a02 a12 a22

set_option maxHeartbeats 6000000 in

theorem sym4_rank3_block_exact_codim2_criterion_specZ
    (a00 a01 a02 a11 a12 a22
     b00 b01 b02 b11 b12 b22
     c0 c1 c2 d3 p : R) (N : SymMat4 R) :
    let M := sym4BlockRank3Lift a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22 c0 c1 c2 d3 p
    let detA3 := symDet3 a00 a01 a02 a11 a12 a22
    (∃ q2 : R, symDet4 M = p * (detA3 * d3) + p ^ 2 * q2) ∧
    (∃ g1 : R, trAdjProd M N = detA3 * N.m33 + p * g1) := by
  dsimp only
  let M := sym4BlockRank3Lift a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22 c0 c1 c2 d3 p
  let A00 := a00 + p * b00
  let A01 := a01 + p * b01
  let A02 := a02 + p * b02
  let A11 := a11 + p * b11
  let A12 := a12 + p * b12
  let A22 := a22 + p * b22

  let linB : R :=
    (b00 * (a11 * a22 - a12 ^ 2) + b11 * (a00 * a22 - a02 ^ 2) + b22 * (a00 * a11 - a01 ^ 2)
     + (2 : R) * (b01 * (a02 * a12 - a01 * a22) + b02 * (a01 * a12 - a02 * a11) + b12 * (a01 * a02 - a00 * a12)))
    + p * (a00 * (b11 * b22 - b12 ^ 2) + a11 * (b00 * b22 - b02 ^ 2) + a22 * (b00 * b11 - b01 ^ 2)
           + (2 : R) * (a01 * (b02 * b12 - b01 * b22) + a02 * (b01 * b12 - b02 * b11) + a12 * (b01 * b02 - b00 * b12)))
    + p ^ 2 * symDet3 b00 b01 b02 b11 b12 b22
  have hDetA : symDet3 A00 A01 A02 A11 A12 A22 = symDet3 a00 a01 a02 a11 a12 a22 + p * linB := by
    dsimp only [A00, A01, A02, A11, A12, A22, linB]
    unfold symDet3 det3
    grind

  let q00 : R := A11 * A22 * d3 - A12 ^ 2 * d3 - p * (A11 * c2 ^ 2 - (2:R)*A12*c1*c2 + A22 * c1 ^ 2)
  let q01 : R := -(A01 * A22 * d3 - A02 * A12 * d3 - p * (A01 * c2 ^ 2 - (A02*c1 + A12*c0)*c2 + A22*c0*c1))
  let q02 : R := A01 * A12 * d3 - A02 * A11 * d3 - p * (A01 * c1 * c2 - A02 * c1 ^ 2 - A11 * c0 * c2 + A12 * c0 * c1)
  let q03 : R := -(A01 * A12 * c2 - A01 * A22 * c1 - A11 * A02 * c2 + A11 * A22 * c0 + A12 * A02 * c1 - A12 ^ 2 * c0)
  let q11 : R := A00 * A22 * d3 - A02 ^ 2 * d3 - p * (A00 * c2 ^ 2 - (2:R)*A02*c0*c2 + A22 * c0 ^ 2)
  let q12 : R := -(A00 * A12 * d3 - A01 * A02 * d3 - p * (A00 * c1 * c2 - A01 * c0 * c2 - A02 * c0 * c1 + A12 * c0 ^ 2))
  let q13 : R := A00 * A12 * c2 - A00 * A22 * c1 - A01 * A02 * c2 + A01 * A22 * c0 + A02 ^ 2 * c1 - A02 * A12 * c0
  let q22 : R := A00 * A11 * d3 - A01 ^ 2 * d3 - p * (A00 * c1 ^ 2 - (2:R)*A01*c0*c1 + A11 * c0 ^ 2)
  let q23 : R := -(A00 * A11 * c2 - A00 * A12 * c1 - A01 ^ 2 * c2 + A01 * A12 * c0 + A01 * A02 * c1 - A11 * A02 * c0)
  have hc00 : cof00 M = p * q00 := by dsimp only [M, q00, A00, A01, A02, A11, A12, A22]; unfold cof00 sym4BlockRank3Lift det3; grind
  have hc01 : cof01 M = p * q01 := by dsimp only [M, q01, A00, A01, A02, A11, A12, A22]; unfold cof01 sym4BlockRank3Lift det3; grind
  have hc02 : cof02 M = p * q02 := by dsimp only [M, q02, A00, A01, A02, A11, A12, A22]; unfold cof02 sym4BlockRank3Lift det3; grind
  have hc03 : cof03 M = p * q03 := by dsimp only [M, q03, A00, A01, A02, A11, A12, A22]; unfold cof03 sym4BlockRank3Lift det3; grind
  have hc11 : cof11 M = p * q11 := by dsimp only [M, q11, A00, A01, A02, A11, A12, A22]; unfold cof11 sym4BlockRank3Lift det3; grind
  have hc12 : cof12 M = p * q12 := by dsimp only [M, q12, A00, A01, A02, A11, A12, A22]; unfold cof12 sym4BlockRank3Lift det3; grind
  have hc13 : cof13 M = p * q13 := by dsimp only [M, q13, A00, A01, A02, A11, A12, A22]; unfold cof13 sym4BlockRank3Lift det3; grind
  have hc22 : cof22 M = p * q22 := by dsimp only [M, q22, A00, A01, A02, A11, A12, A22]; unfold cof22 sym4BlockRank3Lift det3; grind
  have hc23 : cof23 M = p * q23 := by dsimp only [M, q23, A00, A01, A02, A11, A12, A22]; unfold cof23 sym4BlockRank3Lift det3; grind
  have hc33 : cof33 M = symDet3 a00 a01 a02 a11 a12 a22 + p * linB := by
    have h1 : cof33 M = symDet3 A00 A01 A02 A11 A12 A22 := by
      dsimp only [M, A00, A01, A02, A11, A12, A22]; unfold cof33 sym4BlockRank3Lift symDet3; rfl
    rw [h1, hDetA]
  refine ⟨?_, ?_⟩
  · -- Laplace along row 3: symDet4 M = M.m03*cof03 + M.m13*cof13 + M.m23*cof23 + M.m33*cof33
    have hlap3 : symDet4 M = M.m03 * cof03 M + M.m13 * cof13 M + M.m23 * cof23 M + M.m33 * cof33 M := by
      unfold symDet4 cof03 cof13 cof23 cof33 det3; grind
    refine ⟨c0 * q03 + c1 * q13 + c2 * q23 + d3 * linB, ?_⟩
    change symDet4 M = _
    rw [hlap3, hc03, hc13, hc23, hc33]
    change (p * c0) * (p * q03) + (p * c1) * (p * q13) + (p * c2) * (p * q23)
           + (p * d3) * (symDet3 a00 a01 a02 a11 a12 a22 + p * linB) = _
    grind
  · refine ⟨q00 * N.m00 + q11 * N.m11 + q22 * N.m22 + linB * N.m33
            + (2:R) * (q01 * N.m01 + q02 * N.m02 + q03 * N.m03 + q12 * N.m12 + q13 * N.m13 + q23 * N.m23), ?_⟩
    change trAdjProd M N = _
    unfold trAdjProd
    rw [hc00, hc01, hc02, hc03, hc11, hc12, hc13, hc22, hc23, hc33]
    grind

end Rank3Stratum

section BaxterPauliPencil

variable {R : Type} [CommRing R]

def baxterPauliPencil (k v s t : R) : SymMat4 R :=
  { m00 := (2 : R) * k * t
    m01 := s - v * t
    m02 := 0
    m03 := 0
    m11 := (2 : R) * k * t
    m12 := 0
    m13 := 0
    m22 := -((2 : R) * k * t)
    m23 := s
    m33 := -((2 : R) * k * t) }

set_option maxHeartbeats 4000000 in

theorem baxter_pauli_quadric_pencil_2e8_specZ (k v s t : R) :
    let P := s ^ 2 - v * s * t
    let H := -(k ^ 2 * t ^ 2 * ((2 : R) * s ^ 2 - (2 : R) * v * s * t + (v ^ 2 - (4 : R) * k ^ 2) * t ^ 2))
    let a4 : R := 1
    let a3 : R := -((2 : R) * v)
    let a2 : R := v ^ 2 - (8 : R) * k ^ 2
    let a1 : R := (8 : R) * k ^ 2 * v
    let a0 : R := (16 : R) * k ^ 4 - (4 : R) * k ^ 2 * v ^ 2
    let I := (12 : R) * a4 * a0 - (3 : R) * a3 * a1 + a2 ^ 2
    let J := (72 : R) * a4 * a2 * a0 + (9 : R) * a3 * a2 * a1
             - (27 : R) * a4 * a1 ^ 2 - (27 : R) * a0 * a3 ^ 2 - (2 : R) * a2 ^ 3
    let DeltaInt := k ^ 4 * v ^ 4 * (v - (4 : R) * k) ^ 2 * (v + (4 : R) * k) ^ 2
    (symDet4 (baxterPauliPencil k v s t) = P ^ 2 + (4 : R) * H) ∧
    (symDet4 (baxterPauliPencil k v s t) = a4 * s ^ 4 + a3 * s ^ 3 * t + a2 * s ^ 2 * t ^ 2 + a1 * s * t ^ 3 + a0 * t ^ 4) ∧
    (I = v ^ 4 - (16 : R) * k ^ 2 * v ^ 2 + (256 : R) * k ^ 4) ∧
    ((4 : R) * I ^ 3 - J ^ 2 = (27 : R) * (256 : R) * DeltaInt) ∧
    ((2 : R) = 0 → I = v ^ 4 ∧ DeltaInt = k ^ 4 * v ^ 8) := by
  dsimp only
  refine ⟨?_, ?_, by grind, by grind, ?_⟩
  · unfold symDet4 baxterPauliPencil det3; grind
  · unfold symDet4 baxterPauliPencil det3; grind
  · intro h2
    have h4 : (4 : R) = 0 := by
      have : (4 : R) = (2 : R) * (2 : R) := by grind
      rw [this, h2]; grind
    have h16 : (16 : R) = 0 := by
      have : (16 : R) = (4 : R) * (4 : R) := by grind
      rw [this, h4]; grind
    have h256 : (256 : R) = 0 := by
      have : (256 : R) = (16 : R) * (16 : R) := by grind
      rw [this, h16]; grind
    refine ⟨?_, ?_⟩
    · have hI : (12 : R) * 1 * ((16 : R) * k ^ 4 - (4 : R) * k ^ 2 * v ^ 2)
                - (3 : R) * -((2 : R) * v) * ((8 : R) * k ^ 2 * v) + (v ^ 2 - (8 : R) * k ^ 2) ^ 2
                = v ^ 4 - (16 : R) * k ^ 2 * v ^ 2 + (256 : R) * k ^ 4 := by grind
      rw [hI, h16, h256]; grind
    · rw [h4]; grind

end BaxterPauliPencil

end ThirdIntersection.RankThreeAndPencils
