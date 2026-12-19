namespace ThirdIntersection.Genus3SL3SL4CuspCuttingSpecZ

open Lean.Grind

section UniversalGeometricCuspObstructions

variable {R : Type} [CommRing R]

def det3 (a b c d e f g h i : R) : R :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

def symDet4 (m00 m01 m02 m03 m11 m12 m13 m22 m23 m33 : R) : R :=
  m00 * det3 m11 m12 m13 m12 m22 m23 m13 m23 m33
  - m01 * det3 m01 m12 m13 m02 m22 m23 m03 m23 m33
  + m02 * det3 m01 m11 m13 m02 m12 m23 m03 m13 m33
  - m03 * det3 m01 m11 m12 m02 m12 m22 m03 m13 m23

theorem sl4_cusp_11_12_forced_node_specZ (m02 m03 m11 m12 m13 m22 m23 m33 : R)
    (dm02 dm03 dQ0 dQ1 dQ2 : R) :
    let Q0 := m13 ^ 2 - m11 * m33
    let Q1 := (2 : R) * (m11 * m23 - m12 * m13)
    let Q2 := m12 ^ 2 - m11 * m22
    symDet4 0 0 m02 m03 m11 m12 m13 m22 m23 m33 = m02 ^ 2 * Q0 + m02 * m03 * Q1 + m03 ^ 2 * Q2 ∧
    (m02 = 0 → m03 = 0 →
      symDet4 0 0 m02 m03 m11 m12 m13 m22 m23 m33 = 0 ∧
      ((2 : R) * m02 * dm02 * Q0 + m02 ^ 2 * dQ0
       + (dm02 * m03 + m02 * dm03) * Q1 + m02 * m03 * dQ1
       + (2 : R) * m03 * dm03 * Q2 + m03 ^ 2 * dQ2 = 0)) := by
  dsimp only
  have hDet : symDet4 0 0 m02 m03 m11 m12 m13 m22 m23 m33 =
      m02 ^ 2 * (m13 ^ 2 - m11 * m33) + m02 * m03 * ((2 : R) * (m11 * m23 - m12 * m13))
      + m03 ^ 2 * (m12 ^ 2 - m11 * m22) := by
    unfold symDet4 det3; grind
  refine ⟨hDet, ?_⟩
  intro h2 h3
  rw [hDet, h2, h3]
  constructor <;> grind

theorem sl3_sl4_bitangent_cusp_perfect_square_specZ (m02 m03 m12 m13 m22 m23 m33 : R) :
    symDet4 0 0 m02 m03 0 m12 m13 m22 m23 m33 = (m02 * m13 - m03 * m12) ^ 2 := by
  unfold symDet4 det3
  grind

theorem sl3_sl4_flex_cusp_triple_zero_specZ (x y a b c d e f g h k p q : R) :
    symDet4 0 0 0 (y * a) (y * b) (y * c) (x * d + y * e) (x * f + y * g) (x * h + y * k) (x * p + y * q) =
      -(a ^ 2 * y ^ 3 * (b * (x * f + y * g) - c ^ 2 * y)) := by
  unfold symDet4 det3
  grind

end UniversalGeometricCuspObstructions

section ExactFarkasLPAndDavenportBounds

/-- Integer-scaled (x12) 5D weight vectors of all 30 entries (k, i, j) under SL_3 x SL_4. -/
def weight30_12 : Array (Int × Int × Int × Int × Int) := #[
  (-8, -4, -18, -12, -6), (-8, -4, -6, -12, -6), (-8, -4, -6, 0, -6), (-8, -4, -6, 0, 6),
  (-8, -4, 6, -12, -6),   (-8, -4, 6, 0, -6),    (-8, -4, 6, 0, 6),   (-8, -4, 6, 12, -6),
  (-8, -4, 6, 12, 6),     (-8, -4, 6, 12, 18),
  (4, -4, -18, -12, -6),  (4, -4, -6, -12, -6),  (4, -4, -6, 0, -6),  (4, -4, -6, 0, 6),
  (4, -4, 6, -12, -6),    (4, -4, 6, 0, -6),     (4, -4, 6, 0, 6),    (4, -4, 6, 12, -6),
  (4, -4, 6, 12, 6),      (4, -4, 6, 12, 18),
  (4, 8, -18, -12, -6),   (4, 8, -6, -12, -6),   (4, 8, -6, 0, -6),   (4, 8, -6, 0, 6),
  (4, 8, 6, -12, -6),     (4, 8, 6, 0, -6),      (4, 8, 6, 0, 6),     (4, 8, 6, 12, -6),
  (4, 8, 6, 12, 6),       (4, 8, 6, 12, 18)
]

/-- Exact integer-scaled (x12) Siegel Haar measure exponents (-2, -2, -3, -4, -3) * 12. -/
def haar5_12 : Int × Int × Int × Int × Int := (-24, -24, -36, -48, -36)

theorem farkas_duality_5d_soundness
    (D dimRem e0 e1 e2 e3 e4 u0 u1 u2 u3 u4 aT0 aT1 aT2 aT3 aT4 yb : Int)
    (hD : 0 < D)
    (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3) (hu4 : 0 ≤ u4)
    (hDual0 : D * e0 ≤ aT0) (hDual1 : D * e1 ≤ aT1) (hDual2 : D * e2 ≤ aT2)
    (hDual3 : D * e3 ≤ aT3) (hDual4 : D * e4 ≤ aT4)
    (hPrimal : aT0 * u0 + aT1 * u1 + aT2 * u2 + aT3 * u3 + aT4 * u4 ≤ yb)
    (hBound : 12 * D * dimRem + yb ≤ 336 * D) :
    D * (12 * dimRem + (e0 * u0 + e1 * u1 + e2 * u2 + e3 * u3 + e4 * u4)) ≤ 336 * D := by
  have h0 : D * e0 * u0 ≤ aT0 * u0 := Int.mul_le_mul_of_nonneg_right hDual0 hu0
  have h1 : D * e1 * u1 ≤ aT1 * u1 := Int.mul_le_mul_of_nonneg_right hDual1 hu1
  have h2 : D * e2 * u2 ≤ aT2 * u2 := Int.mul_le_mul_of_nonneg_right hDual2 hu2
  have h3 : D * e3 * u3 ≤ aT3 * u3 := Int.mul_le_mul_of_nonneg_right hDual3 hu3
  have h4 : D * e4 * u4 ≤ aT4 * u4 := Int.mul_le_mul_of_nonneg_right hDual4 hu4
  have hDist1 : D * (e0 * u0 + e1 * u1 + e2 * u2 + e3 * u3 + e4 * u4) =
      D * e0 * u0 + D * e1 * u1 + D * e2 * u2 + D * e3 * u3 + D * e4 * u4 := by grind
  have hDist2 : D * (12 * dimRem + (e0 * u0 + e1 * u1 + e2 * u2 + e3 * u3 + e4 * u4)) =
      12 * D * dimRem + D * (e0 * u0 + e1 * u1 + e2 * u2 + e3 * u3 + e4 * u4) := by grind
  omega

def all31FarkasCerts : List (List Nat × Int × List (Nat × Int)) :=
[
  ([0], 1, [(0, 1)]),
  ([0, 10], 1, []),
  ([0, 1], 1, [(1, 1)]),
  ([0, 1, 10], 7, [(1, 8), (20, 5)]),
  ([0, 1, 10, 11], 5, [(11, 2), (20, 4)]),
  ([0, 1, 2], 1, []),
  ([0, 1, 2, 10], 7, [(2, 1), (20, 5)]),
  ([0, 1, 2, 10, 11], 5, [(12, 3), (20, 4)]),
  ([0, 1, 2, 10, 11, 12], 2, [(13, 3), (14, 1), (20, 2)]),
  ([0, 1, 2, 3], 5, [(4, 6), (10, 2)]),
  ([0, 1, 2, 3, 10], 3, [(9, 4), (11, 1), (20, 4)]),
  ([0, 1, 2, 3, 10, 11], 3, [(4, 4), (12, 4), (20, 4)]),
  ([0, 1, 2, 3, 10, 11, 12], 3, [(4, 2), (6, 2), (13, 7), (20, 4)]),
  ([0, 1, 4], 1, []),
  ([0, 1, 4, 10], 1, []),
  ([0, 1, 4, 10, 11], 3, [(14, 1), (20, 2)]),
  ([0, 1, 2, 4], 1, [(3, 1)]),
  ([0, 1, 2, 4, 10], 11, [(3, 7), (4, 1), (20, 1)]),
  ([0, 1, 2, 4, 10, 11], 7, [(2, 1), (3, 6), (14, 3), (20, 4)]),
  ([0, 1, 2, 4, 10, 11, 12], 2, [(3, 2), (13, 1), (14, 3), (20, 2)]),
  ([0, 1, 2, 3, 4], 5, [(6, 4), (8, 7), (10, 2)]),
  ([0, 1, 2, 3, 4, 10], 3, [(5, 7), (11, 1), (20, 4)]),
  ([0, 1, 2, 3, 4, 10, 11], 3, [(5, 7), (12, 4), (20, 4)]),
  ([0, 1, 2, 3, 4, 10, 11, 12], 3, [(5, 5), (6, 2), (13, 7), (20, 4)]),
  ([0, 1, 2, 4, 5], 2, [(3, 3), (7, 1)]),
  ([0, 1, 2, 4, 5, 10], 5, [(3, 6), (7, 3), (11, 3)]),
  ([0, 1, 2, 4, 5, 10, 11], 10, [(3, 12), (7, 6), (14, 11), (20, 5)]),
  ([0, 1, 2, 4, 5, 10, 11, 12], 2, [(3, 3), (7, 1), (14, 4), (20, 2)]),
  ([0, 1, 2, 3, 4, 5], 5, [(6, 9), (7, 7), (20, 2)]),
  ([0, 1, 2, 3, 4, 5, 10], 3, [(6, 8), (7, 2), (13, 1), (20, 4)]),
  ([0, 1, 2, 3, 4, 5, 10, 11], 3, [(6, 9), (7, 1), (12, 4), (20, 4)])
]

def checkOneCert (cert : List Nat × Int × List (Nat × Int)) : Bool :=
  let (zIdxs, D, yList) := cert
  if D ≤ 0 then false else
  let dimRem : Int := 30 - Int.ofNat zIdxs.length
  let sumZ := zIdxs.foldl (fun acc r =>
    let w := weight30_12.getD r (0,0,0,0,0)
    (acc.1 + w.1, acc.2.1 + w.2.1, acc.2.2.1 + w.2.2.1, acc.2.2.2.1 + w.2.2.2.1, acc.2.2.2.2 + w.2.2.2.2)
  ) (0, 0, 0, 0, 0)
  let e0 := haar5_12.1 - sumZ.1
  let e1 := haar5_12.2.1 - sumZ.2.1
  let e2 := haar5_12.2.2.1 - sumZ.2.2.1
  let e3 := haar5_12.2.2.2.1 - sumZ.2.2.2.1
  let e4 := haar5_12.2.2.2.2 - sumZ.2.2.2.2
  let yNonNeg := yList.all (fun (_, v) => decide (0 ≤ v))
  let aTy := yList.foldl (fun acc (r, v) =>
    let w := weight30_12.getD r (0,0,0,0,0)
    let sgn : Int := if zIdxs.contains r then 1 else -1
    (acc.1 + v * sgn * w.1, acc.2.1 + v * sgn * w.2.1, acc.2.2.1 + v * sgn * w.2.2.1,
     acc.2.2.2.1 + v * sgn * w.2.2.2.1, acc.2.2.2.2 + v * sgn * w.2.2.2.2)
  ) (0, 0, 0, 0, 0)
  let yb := yList.foldl (fun acc (r, v) =>
    let br : Int := if zIdxs.contains r then -12 else 12
    acc + v * br
  ) (0 : Int)
  yNonNeg &&
  decide (D * e0 ≤ aTy.1) &&
  decide (D * e1 ≤ aTy.2.1) &&
  decide (D * e2 ≤ aTy.2.2.1) &&
  decide (D * e3 ≤ aTy.2.2.2.1) &&
  decide (D * e4 ≤ aTy.2.2.2.2) &&
  decide (12 * D * dimRem + yb ≤ 336 * D)

theorem all_31_generic_sl3_sl4_cusps_le_28_certified :
    all31FarkasCerts.length = 31 ∧
    all31FarkasCerts.all checkOneCert = true ∧

    (41 + 7 + 1 + 0 + 45 + 31 + 546 = 671) := by
  decide

end ExactFarkasLPAndDavenportBounds

end ThirdIntersection.Genus3SL3SL4CuspCuttingSpecZ
