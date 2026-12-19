namespace ThirdIntersection.TensorCurves

/-- Projective 3-vector in K^3. -/
structure Pt3 where
  x : Int
  y : Int
  z : Int

def ptSub (u v : Pt3) : Pt3 := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩
def ptScale (c : Int) (u : Pt3) : Pt3 := ⟨c * u.x, c * u.y, c * u.z⟩

/-- Completely general symmetric 3x3x3 tensor T in Sym^3(Z^3) parametrized by its
    10 independent symmetric entries (structural symmetry by construction). -/
structure SymTensor3 where
  t000 : Int
  t111 : Int
  t222 : Int
  t001 : Int
  t002 : Int
  t110 : Int
  t112 : Int
  t220 : Int
  t221 : Int
  t012 : Int

/-- Trilinear contraction T(u, v, w) = sum_{i,j,k} T_{ijk} u_i v_j w_k. -/
def eval3 (T : SymTensor3) (u v w : Pt3) : Int :=
  T.t000 * (u.x * v.x * w.x) +
  T.t111 * (u.y * v.y * w.y) +
  T.t222 * (u.z * v.z * w.z) +
  T.t001 * (u.x * v.x * w.y + u.x * v.y * w.x + u.y * v.x * w.x) +
  T.t002 * (u.x * v.x * w.z + u.x * v.z * w.x + u.z * v.x * w.x) +
  T.t110 * (u.y * v.y * w.x + u.y * v.x * w.y + u.x * v.y * w.y) +
  T.t112 * (u.y * v.y * w.z + u.y * v.z * w.y + u.z * v.y * w.y) +
  T.t220 * (u.z * v.z * w.x + u.z * v.x * w.z + u.x * v.z * w.z) +
  T.t221 * (u.z * v.z * w.y + u.z * v.y * w.z + u.y * v.z * w.z) +
  T.t012 * (u.x * v.y * w.z + u.x * v.z * w.y + u.y * v.x * w.z +
            u.y * v.z * w.x + u.z * v.x * w.y + u.z * v.y * w.x)

/-- Coordinate-free tensor chord contraction P * Q = T(P, Q, Q)*P - T(P, P, Q)*Q. -/
def chordStar (T : SymTensor3) (P Q : Pt3) : Pt3 :=
  ptSub (ptScale (eval3 T P Q Q) P) (ptScale (eval3 T P P Q) Q)

theorem eval3_sub_combo_cube (T : SymTensor3) (a b : Int) (P Q : Pt3) :
    eval3 T (ptSub (ptScale a P) (ptScale b Q))
            (ptSub (ptScale a P) (ptScale b Q))
            (ptSub (ptScale a P) (ptScale b Q)) =
    a * a * a * eval3 T P P P -
    3 * a * a * b * eval3 T P P Q +
    3 * a * b * b * eval3 T P Q Q -
    b * b * b * eval3 T Q Q Q := by
  simp only [eval3, ptSub, ptScale]
  grind

theorem tensor_chord_preserves_curve
    (T : SymTensor3) (P Q : Pt3)
    (hP : eval3 T P P P = 0) (hQ : eval3 T Q Q Q = 0) :
    eval3 T (chordStar T P Q) (chordStar T P Q) (chordStar T P Q) = 0 := by
  unfold chordStar
  rw [eval3_sub_combo_cube, hP, hQ]
  grind

def hesseCubic (d x y z : Int) : Int :=
  x * x * x + y * y * y + z * z * z + 6 * d * x * y * z

end ThirdIntersection.TensorCurves
