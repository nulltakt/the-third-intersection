namespace ThirdIntersection.BhargavaHigher

structure CubicEl where
  c0 : Int
  c1 : Int
  c2 : Int
  deriving Repr, DecidableEq

def cubicOne : CubicEl := ⟨1, 0, 0⟩

/-- Delone-Faddeev 3x3x3 multiplication tensor on Z<1, w, t> for f(x,y) = ax^3 + bx^2y + cxy^2 + dy^3. -/
def cubicMul (a b c d : Int) (u v : CubicEl) : CubicEl :=
  ⟨u.c0 * v.c0 - a * c * (u.c1 * v.c1) - b * d * (u.c2 * v.c2) - a * d * (u.c1 * v.c2 + u.c2 * v.c1),
   u.c0 * v.c1 + u.c1 * v.c0 + b * (u.c1 * v.c1) + d * (u.c2 * v.c2),
   u.c0 * v.c2 + u.c2 * v.c0 - a * (u.c1 * v.c1) - c * (u.c2 * v.c2)⟩

def cubicTrace (b c : Int) (u : CubicEl) : Int :=
  3 * u.c0 + b * u.c1 - c * u.c2

def det3 (m00 m01 m02 m10 m11 m12 m20 m21 m22 : Int) : Int :=
  m00 * (m11 * m22 - m12 * m21) - m01 * (m10 * m22 - m12 * m20) + m02 * (m10 * m21 - m11 * m20)

/-- Trace-pairing Gram determinant disc(R_f) = det([Tr(e_i * e_j)]_{0 <= i,j <= 2}). -/
def cubicRingDisc (a b c d : Int) : Int :=
  let e0 : CubicEl := ⟨1, 0, 0⟩
  let e1 : CubicEl := ⟨0, 1, 0⟩
  let e2 : CubicEl := ⟨0, 0, 1⟩
  let tr (x y : CubicEl) := cubicTrace b c (cubicMul a b c d x y)
  det3 (tr e0 e0) (tr e0 e1) (tr e0 e2)
       (tr e1 e0) (tr e1 e1) (tr e1 e2)
       (tr e2 e0) (tr e2 e1) (tr e2 e2)

def binCubicDisc (a b c d : Int) : Int :=
  b * b * c * c - 4 * a * c * c * c - 4 * b * b * b * d - 27 * a * a * d * d + 18 * a * b * c * d

theorem delone_faddeev_bhargava_cubic_ring_tensor (a b c d : Int) (u v w : CubicEl) :
    cubicMul a b c d u v = cubicMul a b c d v u ∧
    cubicMul a b c d cubicOne u = u ∧
    cubicMul a b c d (cubicMul a b c d u v) w = cubicMul a b c d u (cubicMul a b c d v w) ∧
    cubicRingDisc a b c d = binCubicDisc a b c d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold cubicMul; simp only [CubicEl.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  · unfold cubicMul cubicOne; rcases u with ⟨u0, u1, u2⟩; simp only [CubicEl.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  · unfold cubicMul; simp only [CubicEl.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  · unfold cubicRingDisc cubicTrace cubicMul det3 binCubicDisc; grind

structure Sym3 where
  m00 : Int
  m01 : Int
  m02 : Int
  m11 : Int
  m12 : Int
  m22 : Int
  deriving Repr, DecidableEq

def sym3Det (M : Sym3) : Int :=
  det3 M.m00 M.m01 M.m02 M.m01 M.m11 M.m12 M.m02 M.m12 M.m22

def sym3LinComb (u v : Int) (A B : Sym3) : Sym3 :=
  ⟨u * A.m00 - v * B.m00, u * A.m01 - v * B.m01, u * A.m02 - v * B.m02,
   u * A.m11 - v * B.m11, u * A.m12 - v * B.m12, u * A.m22 - v * B.m22⟩

/-- Elementary SL_3(Z) congruence S_{01}(t)^T * M * S_{01}(t) (adding t * row/col 0 to row/col 1)
    and S_{02}(t)^T * M * S_{02}(t) and S_{12}(t)^T * M * S_{12}(t). -/
def sym3Cong01 (t : Int) (M : Sym3) : Sym3 :=
  ⟨M.m00,
   M.m01 + t * M.m00,
   M.m02,
   M.m11 + 2 * t * M.m01 + t * t * M.m00,
   M.m12 + t * M.m02,
   M.m22⟩

def sym3Cong02 (t : Int) (M : Sym3) : Sym3 :=
  ⟨M.m00,
   M.m01,
   M.m02 + t * M.m00,
   M.m11,
   M.m12 + t * M.m01,
   M.m22 + 2 * t * M.m02 + t * t * M.m00⟩

def sym3Cong12 (t : Int) (M : Sym3) : Sym3 :=
  ⟨M.m00,
   M.m01,
   M.m02 + t * M.m01,
   M.m11,
   M.m12 + t * M.m11,
   M.m22 + 2 * t * M.m12 + t * t * M.m11⟩

theorem bhargava_2x3x3_quartic_resolvent_sl3_invariance (A B : Sym3) (u v t : Int) :
    sym3Det (sym3LinComb u v (sym3Cong01 t A) (sym3Cong01 t B)) = sym3Det (sym3LinComb u v A B) ∧
    sym3Det (sym3LinComb u v (sym3Cong02 t A) (sym3Cong02 t B)) = sym3Det (sym3LinComb u v A B) ∧
    sym3Det (sym3LinComb u v (sym3Cong12 t A) (sym3Cong12 t B)) = sym3Det (sym3LinComb u v A B) := by
  unfold sym3Det det3 sym3LinComb sym3Cong01 sym3Cong02 sym3Cong12
  exact ⟨by grind, by grind, by grind⟩

end ThirdIntersection.BhargavaHigher
