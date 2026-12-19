namespace ThirdIntersection.LowerSets

open Lean.Grind

/-- Exact 10-Boolean subset of `Sym^2([4])` representing vanishing entries of a symmetric 4x4 slice. -/
structure Slice10 where
  b00 : Bool
  b01 : Bool
  b02 : Bool
  b03 : Bool
  b11 : Bool
  b12 : Bool
  b13 : Bool
  b22 : Bool
  b23 : Bool
  b33 : Bool
deriving DecidableEq, Repr

/-- Convert a 10-bit integer mask to `Slice10`. -/
def ofMask (m : Nat) : Slice10 :=
  { b00 := ((m >>> 0) &&& 1) == 1
    b01 := ((m >>> 1) &&& 1) == 1
    b02 := ((m >>> 2) &&& 1) == 1
    b03 := ((m >>> 3) &&& 1) == 1
    b11 := ((m >>> 4) &&& 1) == 1
    b12 := ((m >>> 5) &&& 1) == 1
    b13 := ((m >>> 6) &&& 1) == 1
    b22 := ((m >>> 7) &&& 1) == 1
    b23 := ((m >>> 8) &&& 1) == 1
    b33 := ((m >>> 9) &&& 1) == 1 }

/-- Exact vanishing slice `{(j, k) : ai + b_j + b_k < 0}` for a cocharacter `(ai; b0..b3)`. -/
def sliceOf (ai b0 b1 b2 b3 : Int) : Slice10 :=
  { b00 := decide (ai + b0 + b0 < 0)
    b01 := decide (ai + b0 + b1 < 0)
    b02 := decide (ai + b0 + b2 < 0)
    b03 := decide (ai + b0 + b3 < 0)
    b11 := decide (ai + b1 + b1 < 0)
    b12 := decide (ai + b1 + b2 < 0)
    b13 := decide (ai + b1 + b3 < 0)
    b22 := decide (ai + b2 + b2 < 0)
    b23 := decide (ai + b2 + b3 < 0)
    b33 := decide (ai + b3 + b3 < 0) }

/-- Subset test `a ⊆ b` on `Slice10`. -/
def isSubSlice (a b : Slice10) : Bool :=
  (!a.b00 || b.b00) && (!a.b01 || b.b01) && (!a.b02 || b.b02) && (!a.b03 || b.b03) &&
  (!a.b11 || b.b11) && (!a.b12 || b.b12) && (!a.b13 || b.b13) &&
  (!a.b22 || b.b22) && (!a.b23 || b.b23) && (!a.b33 || b.b33)

/-- Subset test on triples of `Slice10`. -/
def isSubTriple (a b : Slice10 × Slice10 × Slice10) : Bool :=
  isSubSlice a.1 b.1 && isSubSlice a.2.1 b.2.1 && isSubSlice a.2.2 b.2.2

/-- Exact Hasse-diagram lower-set predicate on `Sym^2([4])`. -/
def isLowerSym (s : Slice10) : Bool :=
  (!s.b01 || s.b00) && (!s.b02 || s.b01) && (!s.b03 || s.b02) &&
  (!s.b11 || s.b01) && (!s.b12 || (s.b02 && s.b11)) && (!s.b13 || (s.b03 && s.b12)) &&
  (!s.b22 || s.b12) && (!s.b23 || (s.b13 && s.b22)) && (!s.b33 || s.b23)

/-- The exact 16 lower sets of `Sym^2([4])`. -/
def symLowers16 : List Slice10 :=
  [0, 1, 3, 7, 15, 19, 23, 31, 55, 63, 127, 183, 191, 255, 511, 1023].map ofMask

theorem isLowerSym_mem_symLowers16 (s : Slice10) (h : isLowerSym s = true) :
    s ∈ symLowers16 := by
  rcases s with ⟨b00, b01, b02, b03, b11, b12, b13, b22, b23, b33⟩
  unfold isLowerSym at h
  cases b00 <;> cases b01 <;> simp at h <;>
  cases b02 <;> cases b11 <;> simp at h <;>
  cases b03 <;> cases b12 <;> simp at h <;>
  cases b13 <;> cases b22 <;> simp at h <;>
  cases b23 <;> cases b33 <;> simp at h <;>
  decide

theorem sliceOf_mem_symLowers16 (ai b0 b1 b2 b3 : Int)
    (hb01 : b0 ≤ b1) (hb12 : b1 ≤ b2) (hb23 : b2 ≤ b3) :
    sliceOf ai b0 b1 b2 b3 ∈ symLowers16 := by
  apply isLowerSym_mem_symLowers16
  unfold isLowerSym sliceOf
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  omega

theorem sliceOf_sub_of_le (a0 a1 b0 b1 b2 b3 : Int) (ha : a0 ≤ a1) :
    isSubSlice (sliceOf a1 b0 b1 b2 b3) (sliceOf a0 b0 b1 b2 b3) = true := by
  unfold isSubSlice sliceOf
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  omega

end ThirdIntersection.LowerSets
