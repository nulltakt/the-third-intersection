namespace ThirdIntersection.CubicSurfaceP3SpecZ

open Lean.Grind

/-- Arbitrary 20-parameter quaternary cubic surface F_3(x0, x1, x2, x3) over R. -/
structure CubicSurface20 (R : Type) where
  c000 : R
  c001 : R
  c002 : R
  c003 : R
  c011 : R
  c012 : R
  c013 : R
  c022 : R
  c023 : R
  c033 : R
  c111 : R
  c112 : R
  c113 : R
  c122 : R
  c123 : R
  c133 : R
  c222 : R
  c223 : R
  c233 : R
  c333 : R

section UniversalHess4

variable {R : Type} [CommRing R]

def h4d0 (F : CubicSurface20 R) (x0 x1 x2 x3 : R) : R := (3 : R) * F.c000 * x0 + F.c001 * x1 + F.c002 * x2 + F.c003 * x3
def h4d1 (F : CubicSurface20 R) (x0 x1 x2 x3 : R) : R := F.c011 * x0 + (3 : R) * F.c111 * x1 + F.c112 * x2 + F.c113 * x3
def h4d2 (F : CubicSurface20 R) (x0 x1 x2 x3 : R) : R := F.c022 * x0 + F.c122 * x1 + (3 : R) * F.c222 * x2 + F.c223 * x3
def h4d3 (F : CubicSurface20 R) (x0 x1 x2 x3 : R) : R := F.c033 * x0 + F.c133 * x1 + F.c233 * x2 + (3 : R) * F.c333 * x3

def h4a01 (F : CubicSurface20 R) (x0 x1 x2 x3 : R) : R := (2 : R) * F.c001 * x0 + (2 : R) * F.c011 * x1 + F.c012 * x2 + F.c013 * x3
def h4a02 (F : CubicSurface20 R) (x0 x1 x2 x3 : R) : R := (2 : R) * F.c002 * x0 + F.c012 * x1 + (2 : R) * F.c022 * x2 + F.c023 * x3
def h4a03 (F : CubicSurface20 R) (x0 x1 x2 x3 : R) : R := (2 : R) * F.c003 * x0 + F.c013 * x1 + F.c023 * x2 + (2 : R) * F.c033 * x3
def h4a12 (F : CubicSurface20 R) (x0 x1 x2 x3 : R) : R := F.c012 * x0 + (2 : R) * F.c112 * x1 + (2 : R) * F.c122 * x2 + F.c123 * x3
def h4a13 (F : CubicSurface20 R) (x0 x1 x2 x3 : R) : R := F.c013 * x0 + (2 : R) * F.c113 * x1 + F.c123 * x2 + (2 : R) * F.c133 * x3
def h4a23 (F : CubicSurface20 R) (x0 x1 x2 x3 : R) : R := F.c023 * x0 + F.c123 * x1 + (2 : R) * F.c223 * x2 + (2 : R) * F.c233 * x3

def pfHalfHess4 (F : CubicSurface20 R) (x0 x1 x2 x3 : R) : R :=
  F.c001 * F.c023 * x0 ^ 2 + F.c001 * F.c123 * x0 * x1 + (2 : R) * F.c001 * F.c223 * x0 * x2 + (2 : R) * F.c001 * F.c233 * x0 * x3 - (F.c002 * F.c013 * x0 ^ 2) - (2 : R) * F.c002 * F.c113 * x0 * x1 - (F.c002 * F.c123 * x0 * x2) - (2 : R) * F.c002 * F.c133 * x0 * x3 + F.c003 * F.c012 * x0 ^ 2 + (2 : R) * F.c003 * F.c112 * x0 * x1 + (2 : R) * F.c003 * F.c122 * x0 * x2 + F.c003 * F.c123 * x0 * x3 + F.c011 * F.c023 * x0 * x1 + F.c011 * F.c123 * x1 ^ 2 + (2 : R) * F.c011 * F.c223 * x1 * x2 + (2 : R) * F.c011 * F.c233 * x1 * x3 + F.c012 * F.c023 * x0 * x2 + F.c012 * F.c033 * x0 * x3 - (F.c012 * F.c113 * x1 ^ 2) - (F.c012 * F.c133 * x1 * x3) + F.c012 * F.c223 * x2 ^ 2 + F.c012 * F.c233 * x2 * x3 - (F.c013 * F.c022 * x0 * x2) + F.c013 * F.c112 * x1 ^ 2 + F.c013 * F.c122 * x1 * x2 + F.c013 * F.c123 * x1 * x3 + F.c013 * F.c223 * x2 * x3 + F.c013 * F.c233 * x3 ^ 2 - (2 : R) * F.c022 * F.c113 * x1 * x2 - (F.c022 * F.c123 * x2 ^ 2) - (2 : R) * F.c022 * F.c133 * x2 * x3 + F.c023 * F.c112 * x1 * x2 - (F.c023 * F.c113 * x1 * x3) + F.c023 * F.c122 * x2 ^ 2 - (F.c023 * F.c133 * x3 ^ 2) + (2 : R) * F.c033 * F.c112 * x1 * x3 + (2 : R) * F.c033 * F.c122 * x2 * x3 + F.c033 * F.c123 * x3 ^ 2

def detSym4Even (d0 d1 d2 d3 a01 a02 a03 a12 a13 a23 : R) : R :=
  let m00 := (2 : R) * d0; let m11 := (2 : R) * d1; let m22 := (2 : R) * d2; let m33 := (2 : R) * d3
  m00 * (m11 * (m22 * m33 - a23 * a23) - a12 * (a12 * m33 - a23 * a13) + a13 * (a12 * a23 - m22 * a13))
  - a01 * (a01 * (m22 * m33 - a23 * a23) - a12 * (a02 * m33 - a23 * a03) + a13 * (a02 * a23 - m22 * a03))
  + a02 * (a01 * (a12 * m33 - a13 * a23) - m11 * (a02 * m33 - a03 * a23) + a13 * (a02 * a13 - a12 * a03))
  - a03 * (a01 * (a12 * a23 - a13 * m22) - m11 * (a02 * a23 - a03 * m22) + a12 * (a02 * a13 - a12 * a03))

def psi4Sym (d0 d1 d2 d3 a01 a02 a03 a12 a13 a23 : R) : R :=
  -(a01 ^ 2 * d2 * d3) + a01 * a02 * a12 * d3 - a01 * a03 * a12 * a23 + a01 * a03 * a13 * d2
  - a02 ^ 2 * d1 * d3 + a02 * a03 * a23 * d1 - a03 ^ 2 * d1 * d2 - a12 ^ 2 * d0 * d3
  + a12 * a13 * a23 * d0 - a13 ^ 2 * d0 * d2 - a23 ^ 2 * d0 * d1 + (4 : R) * d0 * d1 * d2 * d3

/-- Full 4x4 Hessian determinant of an arbitrary 20-parameter quaternary cubic surface F_3. -/
def detHess4 (F : CubicSurface20 R) (x0 x1 x2 x3 : R) : R :=
  detSym4Even (h4d0 F x0 x1 x2 x3) (h4d1 F x0 x1 x2 x3) (h4d2 F x0 x1 x2 x3) (h4d3 F x0 x1 x2 x3)
    (h4a01 F x0 x1 x2 x3) (h4a02 F x0 x1 x2 x3) (h4a03 F x0 x1 x2 x3)
    (h4a12 F x0 x1 x2 x3) (h4a13 F x0 x1 x2 x3) (h4a23 F x0 x1 x2 x3)

def hess4Int (F : CubicSurface20 R) (x0 x1 x2 x3 : R) : R :=
  (pfHalfHess4 F x0 x1 x2 x3) ^ 2 +
  psi4Sym (h4d0 F x0 x1 x2 x3) (h4d1 F x0 x1 x2 x3) (h4d2 F x0 x1 x2 x3) (h4d3 F x0 x1 x2 x3)
    (h4a01 F x0 x1 x2 x3) (h4a02 F x0 x1 x2 x3) (h4a03 F x0 x1 x2 x3)
    (h4a12 F x0 x1 x2 x3) (h4a13 F x0 x1 x2 x3) (h4a23 F x0 x1 x2 x3)

set_option maxHeartbeats 4000000 in

theorem cubic_surface_pfaffian_hess4_even_specZ (F : CubicSurface20 R) (x0 x1 x2 x3 : R) :
    h4a01 F x0 x1 x2 x3 * h4a23 F x0 x1 x2 x3
    - h4a02 F x0 x1 x2 x3 * h4a13 F x0 x1 x2 x3
    + h4a03 F x0 x1 x2 x3 * h4a12 F x0 x1 x2 x3 =
      (2 : R) * pfHalfHess4 F x0 x1 x2 x3 := by
  unfold h4a01 h4a02 h4a03 h4a12 h4a13 h4a23 pfHalfHess4
  grind

set_option maxHeartbeats 2000000 in
theorem sym4_even_det_eq_pfaff_sq_plus_4psi (d0 d1 d2 d3 a01 a02 a03 a12 a13 a23 : R) :
    detSym4Even d0 d1 d2 d3 a01 a02 a03 a12 a13 a23 =
      (a01 * a23 - a02 * a13 + a03 * a12) ^ 2 + (4 : R) * psi4Sym d0 d1 d2 d3 a01 a02 a03 a12 a13 a23 := by
  unfold detSym4Even psi4Sym
  grind

theorem cubic_surface_det_hess4_eq_4_hess4Int_specZ (F : CubicSurface20 R) (x0 x1 x2 x3 : R) :
    detHess4 F x0 x1 x2 x3 = (4 : R) * hess4Int F x0 x1 x2 x3 := by
  unfold detHess4 hess4Int
  rw [sym4_even_det_eq_pfaff_sq_plus_4psi]
  rw [cubic_surface_pfaffian_hess4_even_specZ]
  grind

theorem fermat_cubic_surface_27_lines_lie_on_surface (a b s t : R)
    (ha : a ^ 3 = 1) (hb : b ^ 3 = 1) :
    let Fsurf := fun x y z w : R => x ^ 3 + y ^ 3 + z ^ 3 + w ^ 3

    Fsurf (-(a * s)) s (-(b * t)) t = 0 ∧

    Fsurf (-(a * s)) (-(b * t)) s t = 0 ∧

    Fsurf (-(a * s)) (-(b * t)) t s = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem fermat_tritangent_plane_factorization (z w om : R) (hom : om ^ 2 + om + 1 = 0) :
    z ^ 3 + w ^ 3 = (z + w) * (z + om * w) * (z + om ^ 2 * w) := by
  have hom3 : om ^ 3 = 1 := by
    calc om ^ 3 = om * (om ^ 2 + om + 1) - (om ^ 2 + om + 1) + 1 := by grind
      _ = 1 := by rw [hom]; grind
  have h : (z + w) * (z + om * w) * (z + om ^ 2 * w) =
      z ^ 3 + (1 + om + om ^ 2) * z ^ 2 * w + (om + om ^ 2 + om ^ 3) * z * w ^ 2 + om ^ 3 * w ^ 3 := by grind
  rw [h, hom3]
  grind

end UniversalHess4

end ThirdIntersection.CubicSurfaceP3SpecZ
