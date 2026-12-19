import ThirdIntersection.DoubleCover
import ThirdIntersection.TateAronhold10SpecZ

namespace ThirdIntersection.RankTwoAndFrey

open Lean.Grind
open ThirdIntersection.TateAronhold10SpecZ
open ThirdIntersection.DoubleCover

section CommRingSection

variable {R : Type} [CommRing R]

/-- Canonical block lift `M = [[A + p*A1, p*B], [p*B^T, p*D]]` of a rank-<=2 matrix mod p. -/
def sym4BlockRank2Lift
    (a00 a01 a11 b00 b01 b02 b03 b11 b12 b13 d22 d23 d33 p : R) : SymMat4 R :=
  { m00 := a00 + p * b00
    m01 := a01 + p * b01
    m02 := p * b02
    m03 := p * b03
    m11 := a11 + p * b11
    m12 := p * b12
    m13 := p * b13
    m22 := p * d22
    m23 := p * d23
    m33 := p * d33 }

/-- Exact p^3-quotient in `det(M) = p^2 * det(A) * det(D) + p^3 * Q_3` for a rank-<=2 mod p lift. -/
def sym4BlockRank2DetP3Quot
    (a00 a01 a11 b00 b01 b02 b03 b11 b12 b13 d22 d23 d33 p : R) : R :=
  let detD := d22 * d33 - d23 * d23
  let linA := a00 * b11 + a11 * b00 - (2 : R) * a01 * b01
  let detB := b00 * b11 - b01 * b01
  (linA + p * detB) * detD
  + (-(a00 + p * b00) * (b12 * b12 * d33 - (2 : R) * b12 * b13 * d23 + b13 * b13 * d22)
     + (2 : R) * (a01 + p * b01) * (b02 * b12 * d33 - (b02 * b13 + b03 * b12) * d23 + b03 * b13 * d22)
     - (a11 + p * b11) * (b02 * b02 * d33 - (2 : R) * b02 * b03 * d23 + b03 * b03 * d22))
  + p * (b02 * b13 - b03 * b12) ^ 2

set_option maxHeartbeats 4000000 in

theorem sym4_rank2_block_exact_p3_ekedahl_criterion_specZ
    (a00 a01 a11 b00 b01 b02 b03 b11 b12 b13 d22 d23 d33 p : R) (N : SymMat4 R) :
    let M := sym4BlockRank2Lift a00 a01 a11 b00 b01 b02 b03 b11 b12 b13 d22 d23 d33 p
    let detA := a00 * a11 - a01 ^ 2
    let detD := d22 * d33 - d23 ^ 2
    symDet4 M = p ^ 2 * (detA * detD)
      + p ^ 3 * sym4BlockRank2DetP3Quot a00 a01 a11 b00 b01 b02 b03 b11 b12 b13 d22 d23 d33 p ∧
    (∃ g : R, trAdjProd M N = p * g) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · unfold symDet4 sym4BlockRank2Lift sym4BlockRank2DetP3Quot det3
    grind
  · let M := sym4BlockRank2Lift a00 a01 a11 b00 b01 b02 b03 b11 b12 b13 d22 d23 d33 p
    let q00 := p * ((a11 + p * b11) * (d22 * d33 - d23 ^ 2) - p * (b12 ^ 2 * d33 - (2:R)*b12*b13*d23 + b13 ^ 2 * d22))
    let q01 := -p * ((a01 + p * b01) * (d22 * d33 - d23 ^ 2) - p * (b02*b12*d33 - (b02*b13 + b03*b12)*d23 + b03*b13*d22))
    let q02 := p * ((a01 + p * b01) * (b12 * d33 - b13 * d23) - (a11 + p * b11) * (b02 * d33 - b03 * d23)
                    + p * b13 * (b02 * b13 - b03 * b12))
    let q03 := -p * ((a01 + p * b01) * (b12 * d23 - b13 * d22) - (a11 + p * b11) * (b02 * d23 - b03 * d22)
                     + p * b12 * (b02 * b13 - b03 * b12))
    let q11 := p * ((a00 + p * b00) * (d22 * d33 - d23 ^ 2) - p * (b02 ^ 2 * d33 - (2:R)*b02*b03*d23 + b03 ^ 2 * d22))
    let q12 := -p * ((a00 + p * b00) * (b12 * d33 - b13 * d23) - (a01 + p * b01) * (b02 * d33 - b03 * d23)
                     + p * b03 * (b02 * b13 - b03 * b12))
    let q13 := p * ((a00 + p * b00) * (b12 * d23 - b13 * d22) - (a01 + p * b01) * (b02 * d23 - b03 * d22)
                    + p * b02 * (b02 * b13 - b03 * b12))
    let q22 := ((a00 + p * b00) * (a11 + p * b11) - (a01 + p * b01) ^ 2) * d33
               - p * ((a00 + p * b00) * b13 ^ 2 - (2:R)*(a01 + p * b01)*b03*b13 + (a11 + p * b11) * b03 ^ 2)
    let q23 := -(((a00 + p * b00) * (a11 + p * b11) - (a01 + p * b01) ^ 2) * d23
                 - p * ((a00 + p * b00) * b12 * b13 - (a01 + p * b01)*(b02*b13 + b03*b12) + (a11 + p * b11) * b02 * b03))
    let q33 := ((a00 + p * b00) * (a11 + p * b11) - (a01 + p * b01) ^ 2) * d22
               - p * ((a00 + p * b00) * b12 ^ 2 - (2:R)*(a01 + p * b01)*b02*b12 + (a11 + p * b11) * b02 ^ 2)
    refine ⟨q00 * N.m00 + q11 * N.m11 + q22 * N.m22 + q33 * N.m33
            + (2:R) * (q01 * N.m01 + q02 * N.m02 + q03 * N.m03 + q12 * N.m12 + q13 * N.m13 + q23 * N.m23), ?_⟩
    have hc00 : cof00 M = p * q00 := by dsimp only [M, q00]; unfold cof00 sym4BlockRank2Lift det3; grind
    have hc01 : cof01 M = p * q01 := by dsimp only [M, q01]; unfold cof01 sym4BlockRank2Lift det3; grind
    have hc02 : cof02 M = p * q02 := by dsimp only [M, q02]; unfold cof02 sym4BlockRank2Lift det3; grind
    have hc03 : cof03 M = p * q03 := by dsimp only [M, q03]; unfold cof03 sym4BlockRank2Lift det3; grind
    have hc11 : cof11 M = p * q11 := by dsimp only [M, q11]; unfold cof11 sym4BlockRank2Lift det3; grind
    have hc12 : cof12 M = p * q12 := by dsimp only [M, q12]; unfold cof12 sym4BlockRank2Lift det3; grind
    have hc13 : cof13 M = p * q13 := by dsimp only [M, q13]; unfold cof13 sym4BlockRank2Lift det3; grind
    have hc22 : cof22 M = p * q22 := by dsimp only [M, q22]; unfold cof22 sym4BlockRank2Lift det3; grind
    have hc23 : cof23 M = p * q23 := by dsimp only [M, q23]; unfold cof23 sym4BlockRank2Lift det3; grind
    have hc33 : cof33 M = p * q33 := by dsimp only [M, q33]; unfold cof33 sym4BlockRank2Lift det3; grind
    change trAdjProd M N = _
    unfold trAdjProd
    rw [hc00, hc01, hc02, hc03, hc11, hc12, hc13, hc22, hc23, hc33]
    grind

/-- Unreduced Frey-Hellegouarch cubic `y^2 = x(x - a)(x + b) = x^3 + (b - a)x^2 - a*b*x`. -/
def freyCubic (a b : R) : Cubic10 R :=
  weierCubic 0 (b - a) 0 (-(a * b)) 0

def minFreyCubic (k m : R) : Cubic10 R :=
  weierCubic 1 ((4 : R) * m - k) 0 (m * (1 - (4 : R) * k)) 0

set_option maxHeartbeats 4000000 in

theorem universal_frey_cubic_invariants_specZ (a b : R) :
    let F := freyCubic a b
    c4Univ F = (16 : R) * (a ^ 2 + a * b + b ^ 2) ∧
    c6Univ F = (32 : R) * (a - b) * (a + (2 : R) * b) * ((2 : R) * a + b) ∧
    delta10 F = (16 : R) * (a * b * (a + b)) ^ 2 ∧
    (4 : R) * (a ^ 2 + a * b + b ^ 2) = (3 : R) * (a + b) ^ 2 + (a - b) ^ 2 := by
  dsimp only
  have hw := tate_aronhold10_weierstrass_exact (0 : R) (b - a) 0 (-(a * b)) 0
  rcases hw with ⟨_, _, _, _, hc4, hc6, hD⟩
  unfold freyCubic
  rw [hc4, hc6, hD]
  refine ⟨by grind, by grind, by grind, by grind⟩

set_option maxHeartbeats 4000000 in

theorem universal_minimal_frey_2e12_reduction_specZ (k m : R) :
    let a := (4 : R) * k - 1
    let b := (16 : R) * m
    let c := a + b
    let Fm := minFreyCubic k m
    let F := freyCubic a b
    c4Univ Fm = a ^ 2 + a * b + b ^ 2 ∧
    (64 : R) * c6Univ Fm = c6Univ F ∧
    (4096 : R) * delta10 Fm = delta10 F ∧
    (256 : R) * delta10 Fm = (a * b * c) ^ 2 ∧
    delta10 Fm = (m * ((4 : R) * k - 1) * ((4 : R) * k + (16 : R) * m - 1)) ^ 2 ∧
    (4 : R) * c4Univ Fm = (3 : R) * c ^ 2 + (a - b) ^ 2 := by
  dsimp only
  have hwm := tate_aronhold10_weierstrass_exact (1 : R) ((4 : R) * m - k) 0 (m * (1 - (4 : R) * k)) 0
  rcases hwm with ⟨_, _, _, _, hc4m, hc6m, hDm⟩
  have hf := universal_frey_cubic_invariants_specZ ((4 : R) * k - 1) ((16 : R) * m)
  rcases hf with ⟨_, hc6f, hDf, _⟩
  unfold minFreyCubic
  rw [hc4m, hc6m, hDm, hc6f, hDf]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

end CommRingSection

/-- Exact projective homogeneous equation `Y^2*Z + Y*Z^2 - (X^3 + X^2*Z - 2*X*Z^2)` of Cremona 389a1. -/
def cremona389Eq (X Y Z : Int) : Int :=
  Y ^ 2 * Z + Y * Z ^ 2 - (X ^ 3 + X ^ 2 * Z - 2 * X * Z ^ 2)

theorem cremona_389a1_rank2_and_split_mult_specZ :
    let E389 : Cubic10 Int := weierCubic 0 1 1 (-2) 0
    (c4Univ E389 = 112 ∧ c6Univ E389 = -856 ∧ delta10 E389 = 389) ∧
    (cremona389Eq (-1) 1 1 = 0 ∧
     cremona389Eq 0 0 1 = 0 ∧
     cremona389Eq 1 0 1 = 0 ∧
     cremona389Eq 30 (-35) 27 = 0 ∧
     cremona389Eq 3 5 1 = 0) ∧
    (cremona389Eq 299 194 1 % 389 = 0 ∧
     (2 * 194 + 1) % 389 = 0 ∧
     (3 * 299 ^ 2 + 2 * 299 - 2) % 389 = 0 ∧
     (148 ^ 2 - (3 * 299 + 1)) % 389 = 0) := by
  have hw := tate_aronhold10_weierstrass_exact (0 : Int) 1 1 (-2) 0
  rcases hw with ⟨_, _, _, _, hc4, hc6, hD⟩
  dsimp only
  rw [hc4, hc6, hD]
  unfold cremona389Eq
  decide

end ThirdIntersection.RankTwoAndFrey
