namespace ThirdIntersection.BhargavaBSD

structure Cube2 where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
  g : Int
  h : Int
  deriving Repr, DecidableEq

structure BinQuad where
  A : Int
  B : Int
  C : Int
  deriving Repr, DecidableEq

def BinQuad.disc (q : BinQuad) : Int := q.B * q.B - 4 * q.A * q.C
def BinQuad.eval (q : BinQuad) (x y : Int) : Int := q.A * x * x + q.B * x * y + q.C * y * y

/-- The 3 canonical binary quadratic forms sliced from a 2x2x2 tensor cube C:
    Q_i(x, y) = -det(x*M_i - y*N_i) = (-det M_i) x^2 + (det_cross) x y + (-det N_i) y^2. -/
def sliceQ1 (C : Cube2) : BinQuad :=
  ⟨-(C.a * C.d - C.b * C.c), (C.a * C.h + C.d * C.e - C.b * C.g - C.c * C.f), -(C.e * C.h - C.f * C.g)⟩

def sliceQ2 (C : Cube2) : BinQuad :=
  ⟨-(C.a * C.g - C.c * C.e), (C.a * C.h + C.g * C.b - C.c * C.f - C.e * C.d), -(C.b * C.h - C.d * C.f)⟩

def sliceQ3 (C : Cube2) : BinQuad :=
  ⟨-(C.a * C.f - C.e * C.b), (C.a * C.h + C.f * C.c - C.e * C.d - C.b * C.g), -(C.c * C.h - C.g * C.d)⟩

def cayleyHyperdet (C : Cube2) : Int :=
  (C.a * C.h - C.b * C.g - C.c * C.f + C.d * C.e) * (C.a * C.h - C.b * C.g - C.c * C.f + C.d * C.e) -
  4 * (C.a * C.d - C.b * C.c) * (C.e * C.h - C.f * C.g) +
  4 * (C.a * C.h - C.d * C.e) * (C.b * C.g - C.c * C.f) -
  4 * (C.a * C.h - C.d * C.e) * (C.b * C.g - C.c * C.f) +
  0

/-- Elementary SL_2(Z)^3 shear actions along each of the 3 tensor axes (parameter t in Z). -/
def shearMode1 (t : Int) (C : Cube2) : Cube2 :=
  ⟨C.a + t * C.e, C.b + t * C.f, C.c + t * C.g, C.d + t * C.h, C.e, C.f, C.g, C.h⟩

def shearMode2 (t : Int) (C : Cube2) : Cube2 :=
  ⟨C.a + t * C.b, C.b, C.c + t * C.d, C.d, C.e + t * C.f, C.f, C.g + t * C.h, C.h⟩

def shearMode3 (t : Int) (C : Cube2) : Cube2 :=
  ⟨C.a + t * C.c, C.b + t * C.d, C.c, C.d, C.e + t * C.g, C.f + t * C.h, C.g, C.h⟩

theorem bhargava_2x2x2_cube_cayley_hyperdeterminant_invariance (C : Cube2) (t : Int) :
    (sliceQ1 C).disc = (sliceQ2 C).disc ∧
    (sliceQ2 C).disc = (sliceQ3 C).disc ∧
    (sliceQ1 C).disc = cayleyHyperdet C ∧
    cayleyHyperdet (shearMode1 t C) = cayleyHyperdet C ∧
    cayleyHyperdet (shearMode2 t C) = cayleyHyperdet C ∧
    cayleyHyperdet (shearMode3 t C) = cayleyHyperdet C := by
  unfold sliceQ1 sliceQ2 sliceQ3 BinQuad.disc cayleyHyperdet shearMode1 shearMode2 shearMode3
  exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

def bhargavaGaussCube (a1 a2 b c : Int) : Cube2 :=
  ⟨0, a1, a2, -b, 1, 0, 0, -c⟩

theorem bhargava_2x2x2_gauss_composition_and_norm_law (a1 a2 b c x1 y1 x2 y2 : Int) :
    let C := bhargavaGaussCube a1 a2 b c
    let Q1 : BinQuad := ⟨a1, b, a2 * c⟩
    let Q2 : BinQuad := ⟨a2, b, a1 * c⟩
    let Qcomp : BinQuad := ⟨a1 * a2, b, c⟩
    sliceQ1 C = ⟨a1 * a2, -b, c⟩ ∧
    sliceQ2 C = Q2 ∧
    sliceQ3 C = Q1 ∧
    cayleyHyperdet C = b * b - 4 * a1 * a2 * c ∧
    Q1.eval x1 y1 * Q2.eval x2 y2 =
      Qcomp.eval (x1 * x2 - c * y1 * y2) (a1 * x1 * y2 + a2 * y1 * x2 + b * y1 * y2) := by
  dsimp only
  unfold bhargavaGaussCube sliceQ1 sliceQ2 sliceQ3 cayleyHyperdet BinQuad.eval
  refine ⟨?_, ?_, ?_, by grind, by grind⟩
  · simp only [BinQuad.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  · simp only [BinQuad.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  · simp only [BinQuad.mk.injEq]; exact ⟨by grind, by grind, by grind⟩

def det3 (a b c d e f g h i : Int) : Int :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

def det4 (M : Fin 4 → Fin 4 → Int) : Int :=
  let m00 := M ⟨0, by decide⟩ ⟨0, by decide⟩; let m01 := M ⟨0, by decide⟩ ⟨1, by decide⟩
  let m02 := M ⟨0, by decide⟩ ⟨2, by decide⟩; let m03 := M ⟨0, by decide⟩ ⟨3, by decide⟩
  let m10 := M ⟨1, by decide⟩ ⟨0, by decide⟩; let m11 := M ⟨1, by decide⟩ ⟨1, by decide⟩
  let m12 := M ⟨1, by decide⟩ ⟨2, by decide⟩; let m13 := M ⟨1, by decide⟩ ⟨3, by decide⟩
  let m20 := M ⟨2, by decide⟩ ⟨0, by decide⟩; let m21 := M ⟨2, by decide⟩ ⟨1, by decide⟩
  let m22 := M ⟨2, by decide⟩ ⟨2, by decide⟩; let m23 := M ⟨2, by decide⟩ ⟨3, by decide⟩
  let m30 := M ⟨3, by decide⟩ ⟨0, by decide⟩; let m31 := M ⟨3, by decide⟩ ⟨1, by decide⟩
  let m32 := M ⟨3, by decide⟩ ⟨2, by decide⟩; let m33 := M ⟨3, by decide⟩ ⟨3, by decide⟩
  m00 * det3 m11 m12 m13 m21 m22 m23 m31 m32 m33 -
  m01 * det3 m10 m12 m13 m20 m22 m23 m30 m32 m33 +
  m02 * det3 m10 m11 m13 m20 m21 m23 m30 m31 m33 -
  m03 * det3 m10 m11 m12 m20 m21 m22 m30 m31 m32

/-- Twisted Edwards 2x4x4 symmetric quadric-pencil matrix u*M_Q1 + v*M_Q2:
    Q1 = 2*(X*Y - Z*T),  Q2 = a*X^2 + Y^2 - Z^2 - d*T^2. -/
def edwardsPencilMat (a d u v : Int) : Fin 4 → Fin 4 → Int := fun i j =>
  match i.val, j.val with
  | 0, 0 => a * v | 0, 1 => u     | 1, 0 => u     | 1, 1 => v
  | 2, 2 => -v    | 2, 3 => -u    | 3, 2 => -u    | 3, 3 => -d * v
  | _, _ => 0

/-- Classical SL_2 quartic invariants I(f), J(f) for f(u,v) = c4*u^4 + c3*u^3*v + c2*u^2*v^2 + c1*u*v^3 + c0*v^4. -/
def quarticI (c4 c3 c2 c1 c0 : Int) : Int :=
  12 * c4 * c0 - 3 * c3 * c1 + c2 * c2

def quarticJ (c4 c3 c2 c1 c0 : Int) : Int :=
  72 * c4 * c2 * c0 + 9 * c3 * c2 * c1 - 27 * c4 * c1 * c1 - 27 * c0 * c3 * c3 - 2 * c2 * c2 * c2

theorem selmer4_edwards_2x4x4_pencil_invariant_quartic_and_disc (a d u v : Int) :
    det4 (edwardsPencilMat a d u v) = u * u * u * u - (a + d) * u * u * v * v + a * d * v * v * v * v ∧
    quarticI 1 0 (-(a + d)) 0 (a * d) = a * a + 14 * a * d + d * d ∧
    quarticJ 1 0 (-(a + d)) 0 (a * d) = 2 * (a + d) * (a * a - 34 * a * d + d * d) ∧
    4 * (quarticI 1 0 (-(a + d)) 0 (a * d)) ^ 3 - (quarticJ 1 0 (-(a + d)) 0 (a * d)) ^ 2 =
      432 * a * d * (a - d) ^ 4 := by
  unfold det4 det3 edwardsPencilMat quarticI quarticJ
  dsimp only
  exact ⟨by grind, by grind, by grind, by grind⟩

/-- Cleared-denominator point (X, Y, D) on E_n: (Y / D^3)^2 = (X / D^2)^3 - n^2 * (X / D^2)
    i.e.  Y^2 = X^3 - n^2 * X * D^4. -/
def congCurveEq (n X Y D : Int) : Int :=
  Y * Y - (X * X * X - n * n * X * D * D * D * D)

theorem congruent_number_triangle_and_4descent_quadric_bijection (n a b c s u v w t : Int) :
    (a * a + b * b = c * c → a * b = 2 * n * s * s →
      congCurveEq n (c * c) (c * (a * a - b * b)) (2 * s) = 0) ∧
    (u * u + v * v = 2 * w * w → u * u - v * v = 2 * n * t * t →
      congCurveEq n (w * w) (u * v * w) t = 0) := by
  unfold congCurveEq
  exact ⟨by intro h1 h2; grind, by intro h1 h2; grind⟩

end ThirdIntersection.BhargavaBSD
