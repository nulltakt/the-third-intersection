namespace ThirdIntersection.UniversalSpecZ

class IsDomain (R : Type) [Lean.Grind.CommRing R] : Prop where
  one_ne_zero : (1 : R) ≠ 0
  mul_eq_zero : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0

/-- Projective point (x : y : z) in P^2(R). -/
structure Pt3 (R : Type) where
  x : R
  y : R
  z : R
  deriving Repr, DecidableEq

section CommRingUniversal
variable {R : Type} [Lean.Grind.CommRing R]

def ptZero : Pt3 R := ⟨0, 0, 0⟩

def ptCross (u v : Pt3 R) : Pt3 R :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

def ptDot (u v : Pt3 R) : R :=
  u.x * v.x + u.y * v.y + u.z * v.z

def ptScale (k : R) (P : Pt3 R) : Pt3 R :=
  ⟨k * P.x, k * P.y, k * P.z⟩

def ptAdd (u v : Pt3 R) : Pt3 R :=
  ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩

def ptSub (u v : Pt3 R) : Pt3 R :=
  ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩

def ptNegVec (u : Pt3 R) : Pt3 R :=
  ⟨-u.x, -u.y, -u.z⟩

def projEq (P Q : Pt3 R) : Prop :=
  ptCross P Q = ptZero

theorem ptCross_bac_cab (u v w : Pt3 R) :
    ptCross (ptCross u v) w =
      ptSub (ptScale (ptDot u w) v) (ptScale (ptDot v w) u) := by
  unfold ptCross ptDot ptSub ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩

theorem ptCross_cross_compat (a s w : Pt3 R) :
    ptCross (ptCross s w) (ptCross a s) = ptScale (-ptDot a (ptCross s w)) s ∧
    ptCross (ptCross s w) (ptCross a w) = ptScale (-ptDot a (ptCross s w)) w ∧
    ptCross (ptCross a s) (ptCross a w) = ptScale (ptDot a (ptCross s w)) a := by
  unfold ptCross ptDot ptScale
  refine ⟨?_, ?_, ?_⟩ <;> (simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩)

theorem ptDot_cross_self_left (u v : Pt3 R) : ptDot u (ptCross u v) = 0 := by
  unfold ptDot ptCross; grind

theorem ptDot_cross_self_right (u v : Pt3 R) : ptDot v (ptCross u v) = 0 := by
  unfold ptDot ptCross; grind

theorem ptDot_cross_cyclic (a b c : Pt3 R) : ptDot a (ptCross b c) = ptDot c (ptCross a b) := by
  unfold ptDot ptCross; grind

end CommRingUniversal

end ThirdIntersection.UniversalSpecZ
