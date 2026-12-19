import ThirdIntersection.DoubleCover
import ThirdIntersection.LowerSets

namespace ThirdIntersection.HyperflexWeights

open Lean.Grind
open ThirdIntersection.DoubleCover
open ThirdIntersection.LowerSets

section CommRingIdentities

variable {R : Type} [CommRing R]

/-- Helper: symmetric matrix with entire row 0 zero (`m00 = m01 = m02 = m03 = 0`). -/
def zeroRow0 (m11 m12 m13 m22 m23 m33 : R) : SymMat4 R :=
  ⟨0, 0, 0, 0, m11, m12, m13, m22, m23, m33⟩

theorem seven_minimal_singular_strata_forced_singular_specZ
    (m02 m03 m11 m12 m13 m22 m23 m33 : R) (N : SymMat4 R) :

    (symDet4 ⟨0, 0, m02, m03, m11, m12, m13, m22, m23, m33⟩ =
      m02 ^ 2 * (m13 ^ 2 - m11 * m33) + (2 : R) * m02 * m03 * (m11 * m23 - m12 * m13) + m03 ^ 2 * (m12 ^ 2 - m11 * m22)) ∧

    (symDet4 (zeroRow0 m11 m12 m13 m22 m23 m33) = 0 ∧
     (N.m00 = 0 → trAdjProd (zeroRow0 m11 m12 m13 m22 m23 m33) N = 0)) ∧

    (symDet4 ⟨0, 0, 0, m03, 0, 0, m13, m22, m23, m33⟩ = 0) ∧

    (symDet4 ⟨0, 0, 0, 0, 0, 0, 0, m22, m23, m33⟩ = 0 ∧
     trAdjProd ⟨0, 0, 0, 0, 0, 0, 0, m22, m23, m33⟩ N = 0) ∧

    (symDet4 ⟨0, 0, 0, m03, 0, 0, m13, 0, m23, m33⟩ = 0 ∧
     trAdjProd ⟨0, 0, 0, m03, 0, 0, m13, 0, m23, m33⟩ N = 0) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold symDet4 det3; grind
  · unfold symDet4 zeroRow0 det3; grind
  · intro hN0; unfold trAdjProd zeroRow0 cof00 cof01 cof02 cof03 cof11 cof12 cof13 cof22 cof23 cof33 det3; rw [hN0]; grind
  · unfold symDet4 det3; grind
  · unfold symDet4 det3; grind
  · unfold trAdjProd cof00 cof01 cof02 cof03 cof11 cof12 cof13 cof22 cof23 cof33 det3; grind
  · unfold symDet4 det3; grind
  · unfold trAdjProd cof00 cof01 cof02 cof03 cof11 cof12 cof13 cof22 cof23 cof33 det3; grind

theorem marked_hyperflex_bitangent_flex_identities_specZ
    (x y a13 a22 a23 a33 b03 b11 b12 b13 b22 b23 b33 m02 m03 m12 m13 m22 m23 m33 : R) :

    (symDet4 ⟨0, 0, 0, y * b03, 0, y * b12, x * a13 + y * b13, x * a22 + y * b22, x * a23 + y * b23, x * a33 + y * b33⟩
      = b03 ^ 2 * b12 ^ 2 * y ^ 4) ∧

    (symDet4 ⟨0, 0, m02, m03, 0, m12, m13, m22, m23, m33⟩ = (m02 * m13 - m03 * m12) ^ 2) ∧

    (symDet4 ⟨0, 0, 0, y * b03, y * b11, y * b12, x * a13 + y * b13, x * a22 + y * b22, x * a23 + y * b23, x * a33 + y * b33⟩
      = -(b03 ^ 2 * y ^ 3 * (a22 * b11 * x + b11 * b22 * y - b12 ^ 2 * y))) := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold symDet4 det3; grind)

end CommRingIdentities

/-- Exact vanishing slice `{(j,k) : 4*S + ai + bj + bk < 0}` at scale `16*S` (`1/4 ↔ 4*S`). -/
def sliceOf5D (S ai b0 b1 b2 b3 : Int) : Slice10 :=
  sliceOf (4 * S + ai) b0 b1 b2 b3

/-- The 7 inclusion-minimal forced-singular strata covering all 616 singular ideals. -/
def minimalSing7 : List (Slice10 × Slice10 × Slice10) :=
  [ (ofMask 3,   ofMask 3,  ofMask 3),
    (ofMask 7,   ofMask 7,  ofMask 1),
    (ofMask 15,  ofMask 1,  ofMask 1),
    (ofMask 15,  ofMask 15, ofMask 0),
    (ofMask 55,  ofMask 55, ofMask 0),
    (ofMask 127, ofMask 0,  ofMask 0),
    (ofMask 183, ofMask 0,  ofMask 0) ]

def maximalSmooth2 : List (Slice10 × Slice10 × Slice10) :=
  [ (ofMask 55, ofMask 19, ofMask 1),
    (ofMask 63, ofMask 23, ofMask 0) ]

/-- The 4 minimal marked smooth families (hyperflex, bitangent, flex, Cayley octad). -/
def minimalMarked4 : List (Slice10 × Slice10 × Slice10) :=
  [ (ofMask 63, ofMask 23, ofMask 0),
    (ofMask 19, ofMask 19, ofMask 0),
    (ofMask 63, ofMask 7,  ofMask 0),
    (ofMask 1,  ofMask 1,  ofMask 1) ]

def maximalUnmarked3 : List (Slice10 × Slice10 × Slice10) :=
  [ (ofMask 31, ofMask 7, ofMask 0),
    (ofMask 55, ofMask 7, ofMask 0),
    (ofMask 63, ofMask 3, ofMask 0) ]

def isForcedSing7 (s : Slice10 × Slice10 × Slice10) : Bool :=
  minimalSing7.any (fun m => isSubTriple m s)

def isMarked4 (s : Slice10 × Slice10 × Slice10) : Bool :=
  minimalMarked4.any (fun m => isSubTriple m s)

def inMaxSmooth2 (s : Slice10 × Slice10 × Slice10) : Bool :=
  maximalSmooth2.any (fun u => isSubTriple s u)

def inMaxUnmarked3 (s : Slice10 × Slice10 × Slice10) : Bool :=
  maximalUnmarked3.any (fun u => isSubTriple s u)

theorem dichotomy_672_smooth_and_unmarked :
    (symLowers16.all fun m0 =>
      symLowers16.all fun m1 =>
        symLowers16.all fun m2 =>
          !(isSubSlice m1 m0 && isSubSlice m2 m1) ||
          (isForcedSing7 (m0, m1, m2) || inMaxSmooth2 (m0, m1, m2))) = true ∧
    (symLowers16.all fun m0 =>
      symLowers16.all fun m1 =>
        symLowers16.all fun m2 =>
          !(isSubSlice m1 m0 && isSubSlice m2 m1) ||
          (isForcedSing7 (m0, m1, m2) || isMarked4 (m0, m1, m2) || inMaxUnmarked3 (m0, m1, m2))) = true := by
  decide

theorem universal_5d_sl3_sl4_compactness_all_smooth_specZ
    (S a0 a1 a2 b0 b1 b2 b3 : Int)
    (ha01 : a0 ≤ a1) (ha12 : a1 ≤ a2) (hasum : a0 + a1 + a2 = 0)
    (hb01 : b0 ≤ b1) (hb12 : b1 ≤ b2) (hb23 : b2 ≤ b3) (hbsum : b0 + b1 + b2 + b3 = 0)
    (hsmooth : isForcedSing7 (sliceOf5D S a0 b0 b1 b2 b3, sliceOf5D S a1 b0 b1 b2 b3, sliceOf5D S a2 b0 b1 b2 b3) = false) :
    -(10 * S) ≤ a0 ∧ a2 ≤ 14 * S ∧ -(9 * S) ≤ b0 ∧ b3 ≤ 10 * S := by
  have hm0 := sliceOf_mem_symLowers16 (4 * S + a0) b0 b1 b2 b3 hb01 hb12 hb23
  have hm1 := sliceOf_mem_symLowers16 (4 * S + a1) b0 b1 b2 b3 hb01 hb12 hb23
  have hm2 := sliceOf_mem_symLowers16 (4 * S + a2) b0 b1 b2 b3 hb01 hb12 hb23
  have h10 := sliceOf_sub_of_le (4 * S + a0) (4 * S + a1) b0 b1 b2 b3 (by omega)
  have h21 := sliceOf_sub_of_le (4 * S + a1) (4 * S + a2) b0 b1 b2 b3 (by omega)
  have hd := dichotomy_672_smooth_and_unmarked.1
  rw [List.all_eq_true] at hd
  have d0 := hd _ hm0; rw [List.all_eq_true] at d0
  have d1 := d0 _ hm1; rw [List.all_eq_true] at d1
  have d2 := d1 _ hm2
  rw [h10, h21] at d2
  have hns : isForcedSing7 (sliceOf (4 * S + a0) b0 b1 b2 b3, sliceOf (4 * S + a1) b0 b1 b2 b3, sliceOf (4 * S + a2) b0 b1 b2 b3) = false := hsmooth
  rw [hns] at d2
  have hin : inMaxSmooth2 (sliceOf (4 * S + a0) b0 b1 b2 b3, sliceOf (4 * S + a1) b0 b1 b2 b3, sliceOf (4 * S + a2) b0 b1 b2 b3) = true := by
    simpa using d2
  unfold inMaxSmooth2 at hin
  rw [List.any_eq_true] at hin
  rcases hin with ⟨u, hu_mem, hsub⟩
  simp only [maximalSmooth2, List.mem_cons, List.not_mem_nil, or_false] at hu_mem
  rcases hu_mem with rfl | rfl <;>
  · simp [isSubTriple, isSubSlice, sliceOf, ofMask] at hsub
    omega

theorem universal_5d_sl3_sl4_compactness_unmarked_smooth_specZ
    (S a0 a1 a2 b0 b1 b2 b3 : Int)
    (ha01 : a0 ≤ a1) (ha12 : a1 ≤ a2) (hasum : a0 + a1 + a2 = 0)
    (hb01 : b0 ≤ b1) (hb12 : b1 ≤ b2) (hb23 : b2 ≤ b3) (hbsum : b0 + b1 + b2 + b3 = 0)
    (hsmooth : isForcedSing7 (sliceOf5D S a0 b0 b1 b2 b3, sliceOf5D S a1 b0 b1 b2 b3, sliceOf5D S a2 b0 b1 b2 b3) = false)
    (hunm : isMarked4 (sliceOf5D S a0 b0 b1 b2 b3, sliceOf5D S a1 b0 b1 b2 b3, sliceOf5D S a2 b0 b1 b2 b3) = false) :
    -(8 * S) ≤ a0 ∧ a2 ≤ 8 * S ∧ -(6 * S) ≤ b0 ∧ b3 ≤ 6 * S ∧ 4 * S + a2 + b3 + b3 ≤ 24 * S := by
  have hm0 := sliceOf_mem_symLowers16 (4 * S + a0) b0 b1 b2 b3 hb01 hb12 hb23
  have hm1 := sliceOf_mem_symLowers16 (4 * S + a1) b0 b1 b2 b3 hb01 hb12 hb23
  have hm2 := sliceOf_mem_symLowers16 (4 * S + a2) b0 b1 b2 b3 hb01 hb12 hb23
  have h10 := sliceOf_sub_of_le (4 * S + a0) (4 * S + a1) b0 b1 b2 b3 (by omega)
  have h21 := sliceOf_sub_of_le (4 * S + a1) (4 * S + a2) b0 b1 b2 b3 (by omega)
  have hd := dichotomy_672_smooth_and_unmarked.2
  rw [List.all_eq_true] at hd
  have d0 := hd _ hm0; rw [List.all_eq_true] at d0
  have d1 := d0 _ hm1; rw [List.all_eq_true] at d1
  have d2 := d1 _ hm2
  rw [h10, h21] at d2
  have hns : isForcedSing7 (sliceOf (4 * S + a0) b0 b1 b2 b3, sliceOf (4 * S + a1) b0 b1 b2 b3, sliceOf (4 * S + a2) b0 b1 b2 b3) = false := hsmooth
  have hnm : isMarked4 (sliceOf (4 * S + a0) b0 b1 b2 b3, sliceOf (4 * S + a1) b0 b1 b2 b3, sliceOf (4 * S + a2) b0 b1 b2 b3) = false := hunm
  rw [hns, hnm] at d2
  have hin : inMaxUnmarked3 (sliceOf (4 * S + a0) b0 b1 b2 b3, sliceOf (4 * S + a1) b0 b1 b2 b3, sliceOf (4 * S + a2) b0 b1 b2 b3) = true := by
    simpa using d2
  unfold inMaxUnmarked3 at hin
  rw [List.any_eq_true] at hin
  rcases hin with ⟨u, hu_mem, hsub⟩
  simp only [maximalUnmarked3, List.mem_cons, List.not_mem_nil, or_false] at hu_mem
  rcases hu_mem with rfl | rfl | rfl <;>
  · simp [isSubTriple, isSubSlice, sliceOf, ofMask] at hsub
    omega

end ThirdIntersection.HyperflexWeights
