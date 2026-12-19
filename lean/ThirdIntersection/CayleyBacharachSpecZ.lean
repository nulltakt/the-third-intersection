import ThirdIntersection.GeneralCubicSklyaninSpecZ

namespace ThirdIntersection.CayleyBacharachSpecZ

open ThirdIntersection.UniversalSpecZ
open ThirdIntersection.GeneralCubicSpecZ

section CommRingCB
variable {R : Type} [CRing R]

/-- Linear combination operations on 10-parameter ternary cubics. -/
def cubicScale (k : R) (F : Cubic10 R) : Cubic10 R :=
  { c300 := k * F.c300, c210 := k * F.c210, c201 := k * F.c201, c120 := k * F.c120,
    c111 := k * F.c111, c102 := k * F.c102, c030 := k * F.c030, c021 := k * F.c021,
    c012 := k * F.c012, c003 := k * F.c003 }

def cubicAdd (F G : Cubic10 R) : Cubic10 R :=
  { c300 := F.c300 + G.c300, c210 := F.c210 + G.c210, c201 := F.c201 + G.c201,
    c120 := F.c120 + G.c120, c111 := F.c111 + G.c111, c102 := F.c102 + G.c102,
    c030 := F.c030 + G.c030, c021 := F.c021 + G.c021, c012 := F.c012 + G.c012,
    c003 := F.c003 + G.c003 }

def cubicSub (F G : Cubic10 R) : Cubic10 R :=
  { c300 := F.c300 - G.c300, c210 := F.c210 - G.c210, c201 := F.c201 - G.c201,
    c120 := F.c120 - G.c120, c111 := F.c111 - G.c111, c102 := F.c102 - G.c102,
    c030 := F.c030 - G.c030, c021 := F.c021 - G.c021, c012 := F.c012 - G.c012,
    c003 := F.c003 - G.c003 }

def cubicZero : Cubic10 R := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Exact 10-parameter ternary cubic representing the product of 3 linear forms (L1.X)*(L2.X)*(L3.X). -/
def cubicOfLineProd (L1 L2 L3 : Pt3 R) : Cubic10 R :=
  { c300 := L1.x * L2.x * L3.x
    c210 := L1.x * L2.x * L3.y + L1.x * L2.y * L3.x + L1.y * L2.x * L3.x
    c201 := L1.x * L2.x * L3.z + L1.x * L2.z * L3.x + L1.z * L2.x * L3.x
    c120 := L1.x * L2.y * L3.y + L1.y * L2.x * L3.y + L1.y * L2.y * L3.x
    c111 := L1.x * L2.y * L3.z + L1.x * L2.z * L3.y + L1.y * L2.x * L3.z
              + L1.y * L2.z * L3.x + L1.z * L2.x * L3.y + L1.z * L2.y * L3.x
    c102 := L1.x * L2.z * L3.z + L1.z * L2.x * L3.z + L1.z * L2.z * L3.x
    c030 := L1.y * L2.y * L3.y
    c021 := L1.y * L2.y * L3.z + L1.y * L2.z * L3.y + L1.z * L2.y * L3.y
    c012 := L1.y * L2.z * L3.z + L1.z * L2.y * L3.z + L1.z * L2.z * L3.y
    c003 := L1.z * L2.z * L3.z }

/-- Exact 27-term symmetric trilinear form Tri_H(U, V, W) = [u*v*w] H(u*U + v*V + w*W). -/
def cTri (H : Cubic10 R) (U V W : Pt3 R) : R :=
  6 * U.x * V.x * W.x * H.c300
    + 2 * (U.x * V.x * W.y + U.x * V.y * W.x + U.y * V.x * W.x) * H.c210
    + 2 * (U.x * V.x * W.z + U.x * V.z * W.x + U.z * V.x * W.x) * H.c201
    + 2 * (U.x * V.y * W.y + U.y * V.x * W.y + U.y * V.y * W.x) * H.c120
    + (U.x * V.y * W.z + U.x * V.z * W.y + U.y * V.x * W.z
        + U.y * V.z * W.x + U.z * V.x * W.y + U.z * V.y * W.x) * H.c111
    + 2 * (U.x * V.z * W.z + U.z * V.x * W.z + U.z * V.z * W.x) * H.c102
    + 6 * U.y * V.y * W.y * H.c030
    + 2 * (U.y * V.y * W.z + U.y * V.z * W.y + U.z * V.y * W.y) * H.c021
    + 2 * (U.y * V.z * W.z + U.z * V.y * W.z + U.z * V.z * W.y) * H.c012
    + 6 * U.z * V.z * W.z * H.c003

theorem cEval_cubicScale (k : R) (F : Cubic10 R) (P : Pt3 R) :
    cEval (cubicScale k F) P = k * cEval F P := by
  unfold cEval cubicScale; grind

theorem cEval_cubicSub (F G : Cubic10 R) (P : Pt3 R) :
    cEval (cubicSub F G) P = cEval F P - cEval G P := by
  unfold cEval cubicSub; grind

theorem cPol_cubicScale (k : R) (F : Cubic10 R) (U V : Pt3 R) :
    cPol (cubicScale k F) U V = k * cPol F U V := by
  unfold cPol cGrad cubicScale ptDot; grind

theorem cPol_cubicSub (F G : Cubic10 R) (U V : Pt3 R) :
    cPol (cubicSub F G) U V = cPol F U V - cPol G U V := by
  unfold cPol cGrad cubicSub ptDot; grind

theorem cPol_scale_left (F : Cubic10 R) (k : R) (U V : Pt3 R) :
    cPol F (ptScale k U) V = k * k * cPol F U V := by
  unfold cPol cGrad ptScale ptDot; grind

theorem cPol_scale_right (F : Cubic10 R) (k : R) (U V : Pt3 R) :
    cPol F U (ptScale k V) = k * cPol F U V := by
  unfold cPol cGrad ptScale ptDot; grind

theorem cEval_lineProd (L1 L2 L3 X : Pt3 R) :
    cEval (cubicOfLineProd L1 L2 L3) X = ptDot L1 X * ptDot L2 X * ptDot L3 X := by
  unfold cEval cubicOfLineProd ptDot; grind

theorem cPol_lineProd (L1 L2 L3 U V : Pt3 R) :
    cPol (cubicOfLineProd L1 L2 L3) U V =
      ptDot L1 U * ptDot L2 U * ptDot L3 V
      + ptDot L1 U * ptDot L2 V * ptDot L3 U
      + ptDot L1 V * ptDot L2 U * ptDot L3 U := by
  unfold cPol cGrad cubicOfLineProd ptDot; grind

set_option maxHeartbeats 400000 in

theorem cEval_trilinear (H : Cubic10 R) (u v w : R) (A B C : Pt3 R) :
    cEval H (ptAdd (ptAdd (ptScale u A) (ptScale v B)) (ptScale w C)) =
      u * u * u * cEval H A + v * v * v * cEval H B + w * w * w * cEval H C
      + u * u * v * cPol H A B + u * u * w * cPol H A C
      + v * v * u * cPol H B A + v * v * w * cPol H B C
      + w * w * u * cPol H C A + w * w * v * cPol H C B
      + u * v * w * cTri H A B C := by
  unfold cEval cPol cGrad cTri ptAdd ptScale ptDot; grind

set_option maxHeartbeats 600000 in

theorem cPol_trilinear (H : Cubic10 R) (u1 v1 w1 u2 v2 w2 : R) (A B C : Pt3 R) :
    cPol H (ptAdd (ptAdd (ptScale u1 A) (ptScale v1 B)) (ptScale w1 C))
           (ptAdd (ptAdd (ptScale u2 A) (ptScale v2 B)) (ptScale w2 C)) =
      3 * u1 * u1 * u2 * cEval H A + 3 * v1 * v1 * v2 * cEval H B + 3 * w1 * w1 * w2 * cEval H C
      + (u1 * u1 * v2 + 2 * u1 * u2 * v1) * cPol H A B
      + (u1 * u1 * w2 + 2 * u1 * u2 * w1) * cPol H A C
      + (v1 * v1 * u2 + 2 * v1 * v2 * u1) * cPol H B A
      + (v1 * v1 * w2 + 2 * v1 * v2 * w1) * cPol H B C
      + (w1 * w1 * u2 + 2 * w1 * w2 * u1) * cPol H C A
      + (w1 * w1 * v2 + 2 * w1 * w2 * v1) * cPol H C B
      + (u1 * v1 * w2 + u1 * v2 * w1 + u2 * v1 * w1) * cTri H A B C := by
  unfold cPol cGrad cEval cTri ptAdd ptScale ptDot; grind

theorem cramer_adjugate_expansion (L1 L2 L0 X : Pt3 R) :
    ptScale (ptDot L0 (ptCross L1 L2)) X =
      ptAdd (ptAdd (ptScale (ptDot L1 X) (ptCross L2 L0))
                   (ptScale (ptDot L2 X) (ptCross L0 L1)))
            (ptScale (ptDot L0 X) (ptCross L1 L2)) := by
  unfold ptScale ptAdd ptDot ptCross
  simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩

def BinZero (H : Cubic10 R) (U V : Pt3 R) : Prop :=
  cEval H U = 0 ∧ cPol H U V = 0 ∧ cPol H V U = 0 ∧ cEval H V = 0

def BinProp (F G : Cubic10 R) (U V : Pt3 R) : Prop :=
  ∃ mu nu : R, mu ≠ 0 ∧ BinZero (cubicSub (cubicScale mu F) (cubicScale nu G)) U V

theorem cubic10_trilinear_and_2line_factorization_specZ (H : Cubic10 R) (L1 L2 L0 : Pt3 R)
    (hL1 : BinZero H (ptCross L0 L1) (ptCross L1 L2))
    (hL2 : BinZero H (ptCross L2 L0) (ptCross L1 L2)) :
    let Delta := ptDot L0 (ptCross L1 L2)
    let A := ptCross L2 L0
    let B := ptCross L0 L1
    let C := ptCross L1 L2
    let N := ptAdd (ptAdd (ptScale (cPol H A B) L1) (ptScale (cPol H B A) L2)) (ptScale (cTri H A B C) L0)
    (∀ X : Pt3 R, Delta * Delta * Delta * cEval H X = ptDot L1 X * ptDot L2 X * ptDot N X) ∧
    (∀ X Y : Pt3 R, Delta * Delta * Delta * cPol H X Y = cPol (cubicOfLineProd L1 L2 N) X Y) := by
  intro Delta A B C N
  have hNX : ∀ X : Pt3 R, ptDot N X =
      cPol H A B * ptDot L1 X + cPol H B A * ptDot L2 X + cTri H A B C * ptDot L0 X := by
    intro X; unfold N ptDot ptAdd ptScale; grind
  constructor
  · intro X
    have hcr := cramer_adjugate_expansion L1 L2 L0 X
    have hev := congrArg (cEval H) hcr
    rw [cEval_scale, cEval_trilinear] at hev
    change Delta * Delta * Delta * cEval H X = _ at hev
    rw [hL2.1, hL1.1, hL1.2.2.2, hL2.2.1, hL2.2.2.1, hL1.2.1, hL1.2.2.1] at hev
    rw [hev, hNX X]; grind
  · intro X Y
    have hcrX := cramer_adjugate_expansion L1 L2 L0 X
    have hcrY := cramer_adjugate_expansion L1 L2 L0 Y
    have hpol : cPol H (ptScale Delta X) (ptScale Delta Y) =
        cPol H (ptAdd (ptAdd (ptScale (ptDot L1 X) A) (ptScale (ptDot L2 X) B)) (ptScale (ptDot L0 X) C))
               (ptAdd (ptAdd (ptScale (ptDot L1 Y) A) (ptScale (ptDot L2 Y) B)) (ptScale (ptDot L0 Y) C)) := by
      rw [hcrX, hcrY]
    rw [cPol_scale_left, cPol_scale_right, cPol_trilinear] at hpol
    rw [hL2.1, hL1.1, hL1.2.2.2, hL2.2.1, hL2.2.2.1, hL1.2.1, hL1.2.2.1] at hpol
    rw [cPol_lineProd, hNX X, hNX Y]
    have hlhs : Delta * Delta * Delta * cPol H X Y = Delta * Delta * (Delta * cPol H X Y) := by grind
    rw [hlhs, hpol]; grind

end CommRingCB

section DomainCB
variable {R : Type} [CRing R] [IsDomain R]

private theorem domain_ne_zero_mul (a b : R) (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h; rcases IsDomain.mul_eq_zero a b h with h0 | h0
  · exact ha h0
  · exact hb h0

private theorem pt_nonzero_coord (P : Pt3 R) (hP : P ≠ ptZero) : P.x ≠ 0 ∨ P.y ≠ 0 ∨ P.z ≠ 0 := by
  apply Classical.byContradiction; intro h
  apply hP
  have hx : P.x = 0 := Classical.byContradiction (fun hx => h (Or.inl hx))
  have hy : P.y = 0 := Classical.byContradiction (fun hy => h (Or.inr (Or.inl hy)))
  have hz : P.z = 0 := Classical.byContradiction (fun hz => h (Or.inr (Or.inr hz)))
  cases P; unfold ptZero; simp only [Pt3.mk.injEq]; exact ⟨hx, hy, hz⟩

private theorem domain_cube_ne_zero (a : R) (ha : a ≠ 0) : a * a * a ≠ 0 :=
  domain_ne_zero_mul (a * a) a (domain_ne_zero_mul a a ha ha) ha

private theorem ptScale_cancel (k : R) (V : Pt3 R) (hk : k ≠ 0) (h : ptScale k V = ptZero) :
    V = ptZero := by
  unfold ptScale ptZero at h; simp only [Pt3.mk.injEq] at h
  cases V; unfold ptZero; simp only [Pt3.mk.injEq]
  exact ⟨(IsDomain.mul_eq_zero _ _ h.1).resolve_left hk,
         (IsDomain.mul_eq_zero _ _ h.2.1).resolve_left hk,
         (IsDomain.mul_eq_zero _ _ h.2.2).resolve_left hk⟩

private theorem projEq_symm (U V : Pt3 R) (h : projEq U V) : projEq V U := by
  unfold projEq ptCross ptZero at h ⊢; simp only [Pt3.mk.injEq] at h ⊢
  exact ⟨by grind, by grind, by grind⟩

private theorem projEq_trans (U V W : Pt3 R) (hUV : projEq U V) (hVW : projEq V W) (hV : V ≠ ptZero) :
    projEq U W := by
  unfold projEq at hUV hVW ⊢
  rcases pt_nonzero_coord V hV with hx | hy | hz
  · apply ptScale_cancel V.x _ hx
    unfold ptCross ptZero at hUV hVW ⊢; unfold ptScale
    simp only [Pt3.mk.injEq] at hUV hVW ⊢; exact ⟨by grind, by grind, by grind⟩
  · apply ptScale_cancel V.y _ hy
    unfold ptCross ptZero at hUV hVW ⊢; unfold ptScale
    simp only [Pt3.mk.injEq] at hUV hVW ⊢; exact ⟨by grind, by grind, by grind⟩
  · apply ptScale_cancel V.z _ hz
    unfold ptCross ptZero at hUV hVW ⊢; unfold ptScale
    simp only [Pt3.mk.injEq] at hUV hVW ⊢; exact ⟨by grind, by grind, by grind⟩

private theorem ptDot_comm (u v : Pt3 R) : ptDot u v = ptDot v u := by
  unfold ptDot; grind

private theorem ptDot_cross_left (u v : Pt3 R) : ptDot (ptCross u v) u = 0 := by
  rw [ptDot_comm]; exact ptDot_cross_self_left u v

private theorem ptDot_cross_right (u v : Pt3 R) : ptDot (ptCross u v) v = 0 := by
  rw [ptDot_comm]; exact ptDot_cross_self_right u v

private theorem projEq_of_perp_two (U L1 L2 : Pt3 R) (h1 : ptDot L1 U = 0) (h2 : ptDot L2 U = 0) :
    projEq U (ptCross L1 L2) := by
  unfold projEq ptCross ptZero; unfold ptDot at h1 h2
  simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩

private theorem projEq_of_perp_two_r (U L1 L2 : Pt3 R) (h1 : ptDot U L1 = 0) (h2 : ptDot U L2 = 0) :
    projEq U (ptCross L1 L2) :=
  projEq_of_perp_two U L1 L2 (by rw [ptDot_comm]; exact h1) (by rw [ptDot_comm]; exact h2)

private theorem in_plane_span (U V W : Pt3 R) (hUV : ptCross U V ≠ ptZero)
    (hW : ptDot (ptCross U V) W = 0) :
    ∃ d al be : R, d ≠ 0 ∧ ptScale d W = ptAdd (ptScale al U) (ptScale be V) := by
  rcases pt_nonzero_coord (ptCross U V) hUV with hx | hy | hz
  · refine ⟨(ptCross U V).x, W.y * V.z - W.z * V.y, U.y * W.z - U.z * W.y, hx, ?_⟩
    unfold ptCross ptDot at hW; unfold ptCross ptScale ptAdd
    simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  · refine ⟨(ptCross U V).y, W.z * V.x - W.x * V.z, U.z * W.x - U.x * W.z, hy, ?_⟩
    unfold ptCross ptDot at hW; unfold ptCross ptScale ptAdd
    simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  · refine ⟨(ptCross U V).z, W.x * V.y - W.y * V.x, U.x * W.y - U.y * W.x, hz, ?_⟩
    unfold ptCross ptDot at hW; unfold ptCross ptScale ptAdd
    simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩

theorem binZero_basis_change (H : Cubic10 R) (U V P Q : Pt3 R)
    (hUV : ptCross U V ≠ ptZero) (hH : BinZero H U V)
    (hP : ptDot (ptCross U V) P = 0) (hQ : ptDot (ptCross U V) Q = 0) :
    BinZero H P Q := by
  rcases in_plane_span U V P hUV hP with ⟨d1, a1, b1, hd1, hsp1⟩
  rcases in_plane_span U V Q hUV hQ with ⟨d2, a2, b2, hd2, hsp2⟩
  have hEP : cEval H P = 0 := by
    have he := congrArg (cEval H) hsp1
    rw [cEval_scale, cEval_polarization, hH.1, hH.2.1, hH.2.2.1, hH.2.2.2] at he
    have he' : d1 * d1 * d1 * cEval H P = 0 := by grind
    exact (IsDomain.mul_eq_zero _ _ he').resolve_left (domain_cube_ne_zero d1 hd1)
  have hEQ : cEval H Q = 0 := by
    have he := congrArg (cEval H) hsp2
    rw [cEval_scale, cEval_polarization, hH.1, hH.2.1, hH.2.2.1, hH.2.2.2] at he
    have he' : d2 * d2 * d2 * cEval H Q = 0 := by grind
    exact (IsDomain.mul_eq_zero _ _ he').resolve_left (domain_cube_ne_zero d2 hd2)
  have hpol_bin : ∀ (r1 s1 r2 s2 : R),
      cPol H (ptAdd (ptScale r1 U) (ptScale s1 V)) (ptAdd (ptScale r2 U) (ptScale s2 V)) = 0 := by
    intro r1 s1 r2 s2
    have h0 := cPol_trilinear H r1 s1 0 r2 s2 0 U V ptZero
    have hsimp1 : ptAdd (ptAdd (ptScale r1 U) (ptScale s1 V)) (ptScale 0 ptZero) =
        ptAdd (ptScale r1 U) (ptScale s1 V) := by
      unfold ptAdd ptScale ptZero; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
    have hsimp2 : ptAdd (ptAdd (ptScale r2 U) (ptScale s2 V)) (ptScale 0 ptZero) =
        ptAdd (ptScale r2 U) (ptScale s2 V) := by
      unfold ptAdd ptScale ptZero; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
    rw [hsimp1, hsimp2, hH.1, hH.2.1, hH.2.2.1, hH.2.2.2] at h0
    rw [h0]; grind
  have hPQ : cPol H P Q = 0 := by
    have hp : cPol H (ptScale d1 P) (ptScale d2 Q) = 0 := by
      rw [hsp1, hsp2]; exact hpol_bin a1 b1 a2 b2
    rw [cPol_scale_left, cPol_scale_right] at hp
    have hp' : (d1 * d1 * d2) * cPol H P Q = 0 := by grind
    exact (IsDomain.mul_eq_zero _ _ hp').resolve_left
      (domain_ne_zero_mul (d1 * d1) d2 (domain_ne_zero_mul d1 d1 hd1 hd1) hd2)
  have hQP : cPol H Q P = 0 := by
    have hp : cPol H (ptScale d2 Q) (ptScale d1 P) = 0 := by
      rw [hsp1, hsp2]; exact hpol_bin a2 b2 a1 b1
    rw [cPol_scale_left, cPol_scale_right] at hp
    have hp' : (d2 * d2 * d1) * cPol H Q P = 0 := by grind
    exact (IsDomain.mul_eq_zero _ _ hp').resolve_left
      (domain_ne_zero_mul (d2 * d2) d1 (domain_ne_zero_mul d2 d2 hd2 hd2) hd1)
  exact ⟨hEP, hPQ, hQP, hEQ⟩

/-- Line-level Binary Proportionality: F and G are proportional as binary cubics on line L. -/
def BinPropOnLine (F G : Cubic10 R) (L : Pt3 R) : Prop :=
  ∃ U V : Pt3 R, ptCross U V ≠ ptZero ∧ ptCross (ptCross U V) L = ptZero ∧ BinProp F G U V

theorem binProp_of_binPropOnLine (F G : Cubic10 R) (L P Q : Pt3 R)
    (hLne : L ≠ ptZero) (hProp : BinPropOnLine F G L)
    (hLP : ptDot L P = 0) (hLQ : ptDot L Q = 0) :
    BinProp F G P Q := by
  rcases hProp with ⟨U, V, hUVne, hUVL, mu, nu, hmu, hBZ⟩
  have hd_zero : ∀ W : Pt3 R, ptDot L W = 0 → ptDot (ptCross U V) W = 0 := by
    intro W hLW
    rcases pt_nonzero_coord L hLne with hx | hy | hz
    · have h0 : L.x * ptDot (ptCross U V) W = 0 := by
        unfold ptZero at hUVL; unfold ptCross at hUVL ⊢; unfold ptDot at hLW ⊢; simp only [Pt3.mk.injEq] at hUVL; grind
      exact (IsDomain.mul_eq_zero _ _ h0).resolve_left hx
    · have h0 : L.y * ptDot (ptCross U V) W = 0 := by
        unfold ptZero at hUVL; unfold ptCross at hUVL ⊢; unfold ptDot at hLW ⊢; simp only [Pt3.mk.injEq] at hUVL; grind
      exact (IsDomain.mul_eq_zero _ _ h0).resolve_left hy
    · have h0 : L.z * ptDot (ptCross U V) W = 0 := by
        unfold ptZero at hUVL; unfold ptCross at hUVL ⊢; unfold ptDot at hLW ⊢; simp only [Pt3.mk.injEq] at hUVL; grind
      exact (IsDomain.mul_eq_zero _ _ h0).resolve_left hz
  exact ⟨mu, nu, hmu, binZero_basis_change _ U V P Q hUVne hBZ (hd_zero P hLP) (hd_zero Q hLQ)⟩

private theorem binZero_elim_Z (F G : Cubic10 R) (P Z : Pt3 R)
    (hProp : BinProp F G P Z) :
    BinZero (cubicSub (cubicScale (cEval G Z) F) (cubicScale (cEval F Z) G)) P Z := by
  rcases hProp with ⟨mu, nu, hmu, h0, h1, h2, h3⟩
  rw [cEval_cubicSub, cEval_cubicScale, cEval_cubicScale] at h0 h3
  rw [cPol_cubicSub, cPol_cubicScale, cPol_cubicScale] at h1 h2
  have hrel : mu * cEval F Z = nu * cEval G Z := by grind
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cEval_cubicSub, cEval_cubicScale, cEval_cubicScale]
    have hm : mu * (cEval G Z * cEval F P - cEval F Z * cEval G P) = 0 := by grind
    exact (IsDomain.mul_eq_zero _ _ hm).resolve_left hmu
  · rw [cPol_cubicSub, cPol_cubicScale, cPol_cubicScale]
    have hm : mu * (cEval G Z * cPol F P Z - cEval F Z * cPol G P Z) = 0 := by grind
    exact (IsDomain.mul_eq_zero _ _ hm).resolve_left hmu
  · rw [cPol_cubicSub, cPol_cubicScale, cPol_cubicScale]
    have hm : mu * (cEval G Z * cPol F Z P - cEval F Z * cPol G Z P) = 0 := by grind
    exact (IsDomain.mul_eq_zero _ _ hm).resolve_left hmu
  · rw [cEval_cubicSub, cEval_cubicScale, cEval_cubicScale]; grind

def ThirdLineCondition (F : Cubic10 R) (L1 L2 L3 M1 M2 M3 : Pt3 R) : Prop :=
  (∃ P4 P6 : Pt3 R,
      ptCross P4 P6 ≠ ptZero ∧
      ptDot L3 P4 = 0 ∧ ptDot L3 P6 = 0 ∧
      ptDot L1 P4 ≠ 0 ∧ ptDot L2 P4 ≠ 0 ∧
      ptDot L1 P6 ≠ 0 ∧ ptDot L2 P6 ≠ 0 ∧
      cEval F P4 = 0 ∧ cEval F P6 = 0 ∧
      cEval (cubicOfLineProd M1 M2 M3) P4 = 0 ∧ cEval (cubicOfLineProd M1 M2 M3) P6 = 0)
  ∨
  (∃ C3 : Pt3 R,
      ptCross L3 (cGrad F C3) = ptZero ∧
      ptDot L1 C3 ≠ 0 ∧ ptDot L2 C3 ≠ 0 ∧
      cEval F C3 = 0 ∧ ptDot M1 C3 = 0 ∧ ptDot M2 C3 = 0)

theorem cubic10_universal_cayley_bacharach_syzygy_specZ (F : Cubic10 R)
    (L1 L2 L3 M1 M2 M3 : Pt3 R)
    (hL12 : ptCross L1 L2 ≠ ptZero)
    (hL3ne : L3 ≠ ptZero)
    (hZnotM : ptDot M1 (ptCross L1 L2) ≠ 0 ∧ ptDot M2 (ptCross L1 L2) ≠ 0 ∧ ptDot M3 (ptCross L1 L2) ≠ 0)
    (hProp1 : BinPropOnLine F (cubicOfLineProd M1 M2 M3) L1)
    (hProp2 : BinPropOnLine F (cubicOfLineProd M1 M2 M3) L2)
    (hL3cond : ThirdLineCondition F L1 L2 L3 M1 M2 M3) :
    ∃ al be ga : R, al ≠ 0 ∧
      (∀ X : Pt3 R,
        al * cEval F X + be * (ptDot L1 X * ptDot L2 X * ptDot L3 X)
          + ga * (ptDot M1 X * ptDot M2 X * ptDot M3 X) = 0) ∧
      cEval F (ptCross L3 M3) = 0 ∧
      (cEval F (ptCross L1 L2) ≠ 0 → ga ≠ 0) ∧
      (LineFree F → be ≠ 0) := by
  let Z := ptCross L1 L2
  let G := cubicOfLineProd M1 M2 M3
  have hL1ne : L1 ≠ ptZero := by
    intro h0; apply hL12; rw [h0]; unfold ptCross ptZero
    simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  have hL2ne : L2 ≠ ptZero := by
    intro h0; apply hL12; rw [h0]; unfold ptCross ptZero
    simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  have hGZ : cEval G Z ≠ 0 := by
    unfold G; rw [cEval_lineProd]
    exact domain_ne_zero_mul _ _ (domain_ne_zero_mul _ _ hZnotM.1 hZnotM.2.1) hZnotM.2.2
  have hL0ex : ∃ L0 : Pt3 R, ptDot L0 Z ≠ 0 := by
    rcases pt_nonzero_coord Z hL12 with hx | hy | hz
    · exact ⟨⟨1, 0, 0⟩, by unfold ptDot; grind⟩
    · exact ⟨⟨0, 1, 0⟩, by unfold ptDot; grind⟩
    · exact ⟨⟨0, 0, 1⟩, by unfold ptDot; grind⟩
  rcases hL0ex with ⟨L0, hDelta⟩
  let Delta := ptDot L0 Z
  let A := ptCross L2 L0
  let B := ptCross L0 L1
  let H := cubicSub (cubicScale (cEval G Z) F) (cubicScale (cEval F Z) G)
  have hL1B : ptDot L1 B = 0 := by unfold B; exact ptDot_cross_self_right L0 L1
  have hL1Z : ptDot L1 Z = 0 := by unfold Z; exact ptDot_cross_self_left L1 L2
  have hL2A : ptDot L2 A = 0 := by unfold A; exact ptDot_cross_self_left L2 L0
  have hL2Z : ptDot L2 Z = 0 := by unfold Z; exact ptDot_cross_self_right L1 L2
  have hBZ1 : BinZero H B Z :=
    binZero_elim_Z F G B Z (binProp_of_binPropOnLine F G L1 B Z hL1ne hProp1 hL1B hL1Z)
  have hBZ2 : BinZero H A Z :=
    binZero_elim_Z F G A Z (binProp_of_binPropOnLine F G L2 A Z hL2ne hProp2 hL2A hL2Z)
  have hfac := cubic10_trilinear_and_2line_factorization_specZ H L1 L2 L0 hBZ1 hBZ2
  let N := ptAdd (ptAdd (ptScale (cPol H A B) L1) (ptScale (cPol H B A) L2)) (ptScale (cTri H A B Z) L0)
  have hEvalN : ∀ X : Pt3 R, Delta * Delta * Delta * cEval H X = ptDot L1 X * ptDot L2 X * ptDot N X := hfac.1
  have hPolN : ∀ X Y : Pt3 R, Delta * Delta * Delta * cPol H X Y = cPol (cubicOfLineProd L1 L2 N) X Y := hfac.2
  have hNL3 : ptCross N L3 = ptZero := by
    rcases hL3cond with ⟨P4, P6, h46, hL34, hL36, h14, h24, h16, h26, hF4, hF6, hG4, hG6⟩ |
                        ⟨C3, hL3gr, h1C, h2C, hFC, hM1C, hM2C⟩
    · have hN4 : ptDot N P4 = 0 := by
        have hH4 : cEval H P4 = 0 := by
          unfold H; rw [cEval_cubicSub, cEval_cubicScale, cEval_cubicScale, hF4, hG4]; grind
        have he := hEvalN P4; rw [hH4] at he
        have he' : (ptDot L1 P4 * ptDot L2 P4) * ptDot N P4 = 0 := by grind
        exact (IsDomain.mul_eq_zero _ _ he').resolve_left (domain_ne_zero_mul _ _ h14 h24)
      have hN6 : ptDot N P6 = 0 := by
        have hH6 : cEval H P6 = 0 := by
          unfold H; rw [cEval_cubicSub, cEval_cubicScale, cEval_cubicScale, hF6, hG6]; grind
        have he := hEvalN P6; rw [hH6] at he
        have he' : (ptDot L1 P6 * ptDot L2 P6) * ptDot N P6 = 0 := by grind
        exact (IsDomain.mul_eq_zero _ _ he').resolve_left (domain_ne_zero_mul _ _ h16 h26)
      have hcr1 : projEq N (ptCross P4 P6) := projEq_of_perp_two_r N P4 P6 hN4 hN6
      have hcr2 : projEq (ptCross P4 P6) L3 := projEq_symm L3 (ptCross P4 P6) (projEq_of_perp_two_r L3 P4 P6 hL34 hL36)
      exact projEq_trans N (ptCross P4 P6) L3 hcr1 hcr2 h46
    · have hGC : cEval G C3 = 0 := by unfold G; rw [cEval_lineProd, hM1C]; grind
      have hHC : cEval H C3 = 0 := by
        unfold H; rw [cEval_cubicSub, cEval_cubicScale, cEval_cubicScale, hFC, hGC]; grind
      have hNC : ptDot N C3 = 0 := by
        have he := hEvalN C3; rw [hHC] at he
        have he' : (ptDot L1 C3 * ptDot L2 C3) * ptDot N C3 = 0 := by grind
        exact (IsDomain.mul_eq_zero _ _ he').resolve_left (domain_ne_zero_mul _ _ h1C h2C)
      have hGradRel : ∀ Y : Pt3 R,
          (ptDot L1 C3 * ptDot L2 C3) * ptDot N Y = Delta * Delta * Delta * cEval G Z * ptDot (cGrad F C3) Y := by
        intro Y
        have hp := hPolN C3 Y
        rw [cPol_lineProd, hNC] at hp
        have hPG : cPol G C3 Y = 0 := by unfold G; rw [cPol_lineProd, hM1C, hM2C]; grind
        have hPH : cPol H C3 Y = cEval G Z * ptDot (cGrad F C3) Y := by
          unfold H; rw [cPol_cubicSub, cPol_cubicScale, cPol_cubicScale, hPG]; unfold cPol; grind
        rw [hPH] at hp; grind
      have hVecEq : ptScale (ptDot L1 C3 * ptDot L2 C3) N =
          ptScale (Delta * Delta * Delta * cEval G Z) (cGrad F C3) := by
        have hx := hGradRel ⟨1, 0, 0⟩
        have hy := hGradRel ⟨0, 1, 0⟩
        have hz := hGradRel ⟨0, 0, 1⟩
        have hNx : ptDot N ⟨1, 0, 0⟩ = N.x := by unfold ptDot; grind
        have hNy : ptDot N ⟨0, 1, 0⟩ = N.y := by unfold ptDot; grind
        have hNz : ptDot N ⟨0, 0, 1⟩ = N.z := by unfold ptDot; grind
        have hGx : ptDot (cGrad F C3) ⟨1, 0, 0⟩ = (cGrad F C3).x := by unfold ptDot; grind
        have hGy : ptDot (cGrad F C3) ⟨0, 1, 0⟩ = (cGrad F C3).y := by unfold ptDot; grind
        have hGz : ptDot (cGrad F C3) ⟨0, 0, 1⟩ = (cGrad F C3).z := by unfold ptDot; grind
        rw [hNx, hGx] at hx; rw [hNy, hGy] at hy; rw [hNz, hGz] at hz
        unfold ptScale; simp only [Pt3.mk.injEq]; exact ⟨hx, hy, hz⟩
      apply ptScale_cancel (ptDot L1 C3 * ptDot L2 C3) (ptCross N L3) (domain_ne_zero_mul _ _ h1C h2C)
      have h1 : ptScale (ptDot L1 C3 * ptDot L2 C3) (ptCross N L3) =
          ptCross (ptScale (ptDot L1 C3 * ptDot L2 C3) N) L3 := by
        unfold ptCross ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
      rw [h1, hVecEq]
      unfold ptCross ptZero at hL3gr ⊢; unfold ptScale
      simp only [Pt3.mk.injEq] at hL3gr ⊢; exact ⟨by grind, by grind, by grind⟩
  have hScaleNL3 : ∃ kL kN : R, kL ≠ 0 ∧ ptScale kL N = ptScale kN L3 := by
    rcases pt_nonzero_coord L3 hL3ne with hx | hy | hz
    · refine ⟨L3.x, N.x, hx, ?_⟩
      unfold ptCross ptZero at hNL3; unfold ptScale
      simp only [Pt3.mk.injEq] at hNL3 ⊢; exact ⟨by grind, by grind, by grind⟩
    · refine ⟨L3.y, N.y, hy, ?_⟩
      unfold ptCross ptZero at hNL3; unfold ptScale
      simp only [Pt3.mk.injEq] at hNL3 ⊢; exact ⟨by grind, by grind, by grind⟩
    · refine ⟨L3.z, N.z, hz, ?_⟩
      unfold ptCross ptZero at hNL3; unfold ptScale
      simp only [Pt3.mk.injEq] at hNL3 ⊢; exact ⟨by grind, by grind, by grind⟩
  rcases hScaleNL3 with ⟨kL, kN, hkL, hNL3eq⟩
  let al := kL * (Delta * Delta * Delta) * cEval G Z
  let be := -kN
  let ga := -(kL * (Delta * Delta * Delta) * cEval F Z)
  have hal : al ≠ 0 := domain_ne_zero_mul _ _ (domain_ne_zero_mul _ _ hkL (domain_cube_ne_zero Delta hDelta)) hGZ
  have hsyz : ∀ X : Pt3 R,
      al * cEval F X + be * (ptDot L1 X * ptDot L2 X * ptDot L3 X)
        + ga * (ptDot M1 X * ptDot M2 X * ptDot M3 X) = 0 := by
    intro X
    have he := hEvalN X
    unfold H at he
    rw [cEval_cubicSub, cEval_cubicScale, cEval_cubicScale] at he
    have hdotN : kL * ptDot N X = kN * ptDot L3 X := by
      have := congrArg (fun V => ptDot V X) hNL3eq
      unfold ptScale at this; unfold ptDot at this ⊢; grind
    have hGeq : cEval G X = ptDot M1 X * ptDot M2 X * ptDot M3 X := cEval_lineProd M1 M2 M3 X
    rw [hGeq] at he
    change (kL * (Delta * Delta * Delta) * cEval G Z) * cEval F X
         + (-kN) * (ptDot L1 X * ptDot L2 X * ptDot L3 X)
         + (-(kL * (Delta * Delta * Delta) * cEval F Z)) * (ptDot M1 X * ptDot M2 X * ptDot M3 X) = 0
    grind
  have h9th : cEval F (ptCross L3 M3) = 0 := by
    have h := hsyz (ptCross L3 M3)
    rw [ptDot_cross_self_left L3 M3, ptDot_cross_self_right L3 M3] at h
    have h' : al * cEval F (ptCross L3 M3) = 0 := by grind
    exact (IsDomain.mul_eq_zero _ _ h').resolve_left hal
  have hga : cEval F Z ≠ 0 → ga ≠ 0 := by
    intro hFZ h0
    have h1 : kL * (Delta * Delta * Delta) * cEval F Z = 0 := by unfold ga at h0; grind
    exact domain_ne_zero_mul _ _ (domain_ne_zero_mul _ _ hkL (domain_cube_ne_zero Delta hDelta)) hFZ h1
  have hbe : LineFree F → be ≠ 0 := by
    intro hLF h0
    have hM1ne : M1 ≠ ptZero := by
      intro hm; apply hZnotM.1; rw [hm]; unfold ptDot ptZero; grind
    have hexUV : ∃ U V : Pt3 R, ptCross U V ≠ ptZero ∧ ptDot M1 U = 0 ∧ ptDot M1 V = 0 := by
      rcases pt_nonzero_coord M1 hM1ne with hx | hy | hz
      · refine ⟨⟨-M1.y, M1.x, 0⟩, ⟨-M1.z, 0, M1.x⟩, ?_, by unfold ptDot; grind, by unfold ptDot; grind⟩
        intro hcr; unfold ptCross ptZero at hcr; simp only [Pt3.mk.injEq] at hcr
        exact domain_ne_zero_mul M1.x M1.x hx hx (by grind)
      · refine ⟨⟨M1.y, -M1.x, 0⟩, ⟨0, -M1.z, M1.y⟩, ?_, by unfold ptDot; grind, by unfold ptDot; grind⟩
        intro hcr; unfold ptCross ptZero at hcr; simp only [Pt3.mk.injEq] at hcr
        exact domain_ne_zero_mul M1.y M1.y hy hy (by grind)
      · refine ⟨⟨M1.z, 0, -M1.x⟩, ⟨0, M1.z, -M1.y⟩, ?_, by unfold ptDot; grind, by unfold ptDot; grind⟩
        intro hcr; unfold ptCross ptZero at hcr; simp only [Pt3.mk.injEq] at hcr
        exact domain_ne_zero_mul M1.z M1.z hz hz (by grind)
    rcases hexUV with ⟨U, V, hUVne, hMU, hMV⟩
    rcases hLF U V hUVne with ⟨r, s, hne⟩
    have hX := hsyz (ptAdd (ptScale r U) (ptScale s V))
    have hMX : ptDot M1 (ptAdd (ptScale r U) (ptScale s V)) = 0 := by
      unfold ptDot ptAdd ptScale at *; grind
    rw [h0, hMX] at hX
    have h0' : al * cEval F (ptAdd (ptScale r U) (ptScale s V)) = 0 := by grind
    exact hne ((IsDomain.mul_eq_zero _ _ h0').resolve_left hal)
  exact ⟨al, be, ga, hal, hsyz, h9th, hga, hbe⟩

noncomputable def starLine (F : Cubic10 R) (U V : Pt3 R) : Pt3 R :=
  open Classical in
  if ptCross U V = ptZero then cGrad F U else ptCross U V

theorem starLine_ne_zero (F : Cubic10 R) (U V : Pt3 R) (hSmU : cGrad F U ≠ ptZero) :
    starLine F U V ≠ ptZero := by
  unfold starLine
  by_cases h : ptCross U V = ptZero
  · simp only [h, ↓reduceIte]; exact hSmU
  · simp only [h, ↓reduceIte]; exact h

theorem starLine_dots (F : Cubic10 R) (U V : Pt3 R)
    (hLF : LineFree F) (hU : cEval F U = 0) (hV : cEval F V = 0) :
    ptDot (starLine F U V) U = 0 ∧
    ptDot (starLine F U V) V = 0 ∧
    ptDot (starLine F U V) (starPt F U V) = 0 := by
  unfold starLine starPt
  by_cases hcr : ptCross U V = ptZero
  · simp only [hcr, ↓reduceIte]
    have ht2 : theta2 F U V = ptZero := (cubic10_exact_chord_law_specZ F U V hLF hU hV).mpr hcr
    simp only [ht2, ↓reduceIte]
    have hdotU : ptDot (cGrad F U) U = 0 := by rw [cGrad_dot_self, hU]; grind
    have hdotV : ptDot (cGrad F U) V = 0 := by
      by_cases hU0 : U = ptZero
      · rw [hU0]; unfold cGrad ptDot ptZero; grind
      · rcases pt_nonzero_coord U hU0 with hx | hy | hz
        · have hsc : ptScale U.x V = ptScale V.x U := by
            unfold ptCross ptZero at hcr; unfold ptScale
            simp only [Pt3.mk.injEq] at hcr ⊢; exact ⟨by grind, by grind, by grind⟩
          have hd := congrArg (ptDot (cGrad F U)) hsc
          unfold ptDot ptScale at hd; rw [show (cGrad F U).x * (V.x * U.x) + (cGrad F U).y * (V.x * U.y) + (cGrad F U).z * (V.x * U.z) = V.x * ptDot (cGrad F U) U by unfold ptDot; grind, hdotU] at hd
          have h0 : U.x * ptDot (cGrad F U) V = 0 := by unfold ptDot; grind
          exact (IsDomain.mul_eq_zero _ _ h0).resolve_left hx
        · have hsc : ptScale U.y V = ptScale V.y U := by
            unfold ptCross ptZero at hcr; unfold ptScale
            simp only [Pt3.mk.injEq] at hcr ⊢; exact ⟨by grind, by grind, by grind⟩
          have hd := congrArg (ptDot (cGrad F U)) hsc
          unfold ptDot ptScale at hd; rw [show (cGrad F U).x * (V.y * U.x) + (cGrad F U).y * (V.y * U.y) + (cGrad F U).z * (V.y * U.z) = V.y * ptDot (cGrad F U) U by unfold ptDot; grind, hdotU] at hd
          have h0 : U.y * ptDot (cGrad F U) V = 0 := by unfold ptDot; grind
          exact (IsDomain.mul_eq_zero _ _ h0).resolve_left hy
        · have hsc : ptScale U.z V = ptScale V.z U := by
            unfold ptCross ptZero at hcr; unfold ptScale
            simp only [Pt3.mk.injEq] at hcr ⊢; exact ⟨by grind, by grind, by grind⟩
          have hd := congrArg (ptDot (cGrad F U)) hsc
          unfold ptDot ptScale at hd; rw [show (cGrad F U).x * (V.z * U.x) + (cGrad F U).y * (V.z * U.y) + (cGrad F U).z * (V.z * U.z) = V.z * ptDot (cGrad F U) U by unfold ptDot; grind, hdotU] at hd
          have h0 : U.z * ptDot (cGrad F U) V = 0 := by unfold ptDot; grind
          exact (IsDomain.mul_eq_zero _ _ h0).resolve_left hz
    have hdotT : ptDot (cGrad F U) (theta1 F U V) = 0 := by
      by_cases hU0 : U = ptZero
      · rw [hU0]; unfold cGrad ptDot ptZero; grind
      · have hdiag : ptDot (cGrad F U) (theta1 F U U) = 0 := by
          unfold theta1; rw [cRowS_diag]; exact ptDot_cross_self_left _ _
        rcases pt_nonzero_coord U hU0 with hx | hy | hz
        · have hsc : ptScale U.x V = ptScale V.x U := by
            unfold ptCross ptZero at hcr; unfold ptScale
            simp only [Pt3.mk.injEq] at hcr ⊢; exact ⟨by grind, by grind, by grind⟩
          have ht := congrArg (theta1 F U) hsc; rw [theta1_scale_right, theta1_scale_right] at ht
          have hd := congrArg (ptDot (cGrad F U)) ht
          unfold ptScale at hd; unfold ptDot at hd hdiag
          have h3 : (U.x * U.x) * ptDot (cGrad F U) (theta1 F U V) = 0 := by unfold ptDot; grind
          exact (IsDomain.mul_eq_zero _ _ h3).resolve_left (domain_ne_zero_mul U.x U.x hx hx)
        · have hsc : ptScale U.y V = ptScale V.y U := by
            unfold ptCross ptZero at hcr; unfold ptScale
            simp only [Pt3.mk.injEq] at hcr ⊢; exact ⟨by grind, by grind, by grind⟩
          have ht := congrArg (theta1 F U) hsc; rw [theta1_scale_right, theta1_scale_right] at ht
          have hd := congrArg (ptDot (cGrad F U)) ht
          unfold ptScale at hd; unfold ptDot at hd hdiag
          have h3 : (U.y * U.y) * ptDot (cGrad F U) (theta1 F U V) = 0 := by unfold ptDot; grind
          exact (IsDomain.mul_eq_zero _ _ h3).resolve_left (domain_ne_zero_mul U.y U.y hy hy)
        · have hsc : ptScale U.z V = ptScale V.z U := by
            unfold ptCross ptZero at hcr; unfold ptScale
            simp only [Pt3.mk.injEq] at hcr ⊢; exact ⟨by grind, by grind, by grind⟩
          have ht := congrArg (theta1 F U) hsc; rw [theta1_scale_right, theta1_scale_right] at ht
          have hd := congrArg (ptDot (cGrad F U)) ht
          unfold ptScale at hd; unfold ptDot at hd hdiag
          have h3 : (U.z * U.z) * ptDot (cGrad F U) (theta1 F U V) = 0 := by unfold ptDot; grind
          exact (IsDomain.mul_eq_zero _ _ h3).resolve_left (domain_ne_zero_mul U.z U.z hz hz)
    exact ⟨hdotU, hdotV, hdotT⟩
  · simp only [hcr, ↓reduceIte]
    have ht2ne : theta2 F U V ≠ ptZero := fun h => hcr ((cubic10_exact_chord_law_specZ F U V hLF hU hV).mp h)
    simp only [ht2ne, ↓reduceIte]
    exact ⟨ptDot_cross_left U V, ptDot_cross_right U V, by unfold theta2; exact ptDot_cross_self_left _ _⟩

private theorem tangent_binProp_z (F : Cubic10 R) (M1 M2 M3 U : Pt3 R)
    (hU : cEval F U = 0) (hSmU : cGrad F U ≠ ptZero) (hz : U.z ≠ 0)
    (hM1U : ptDot M1 U = 0) (hM2U : ptDot M2 U = 0) (hM3T : ptDot M3 (theta1 F U U) = 0)
    (hNotAll : ptDot M1 (tanVz F U) ≠ 0 ∧ ptDot M2 (tanVz F U) ≠ 0 ∧
               (ptDot M3 U ≠ 0 ∨ ptDot M3 (tanVz F U) ≠ 0)) :
    BinPropOnLine F (cubicOfLineProd M1 M2 M3) (cGrad F U) := by
  let Vz := tanVz F U
  have hVzU : ptCross Vz U = ptScale (-U.z) (cGrad F U) := by
    have hgr := cGrad_dot_self F U; rw [hU] at hgr
    unfold ptDot at hgr; unfold Vz tanVz ptCross ptScale
    simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  have hUVne : ptCross U Vz ≠ ptZero := by
    intro h0; apply hSmU; apply ptScale_cancel (-U.z) _ (by intro h; exact hz (by grind))
    rw [← hVzU]; unfold ptCross ptZero at h0 ⊢; simp only [Pt3.mk.injEq] at h0 ⊢; exact ⟨by grind, by grind, by grind⟩
  have hUVgr : ptCross (ptCross U Vz) (cGrad F U) = ptZero := by
    have h1 : ptCross U Vz = ptScale U.z (cGrad F U) := by
      have hgr := cGrad_dot_self F U; rw [hU] at hgr
      unfold ptDot at hgr; unfold Vz tanVz ptCross ptScale
      simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
    rw [h1]; unfold ptCross ptScale ptZero; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  have hpolUV : cPol F U Vz = 0 := by unfold cPol Vz tanVz ptDot; grind
  have hI2 := cubic10_tangent_hessian_I2 F U; rw [hU] at hI2
  have hpolVU : cPol F Vz U = -(U.z * U.z * cHess F U) := by unfold Vz; grind
  have hI1 := cubic10_tangent_closure_I1 F U; rw [hU] at hI1
  have hFV : cEval F Vz = U.z * U.z * (theta1 F U U).z := by unfold Vz; grind
  have hcomb := cubic10_tangent_linear_combination F U hU
  have hrel : (theta1 F U U).z * ptDot M3 U + cHess F U * ptDot M3 Vz = 0 := by
    have hd := congrArg (ptDot M3) hcomb
    have hL : ptDot M3 (ptScale U.z (theta1 F U U)) = 0 := by
      unfold ptScale; unfold ptDot at hM3T ⊢; grind
    rw [hL] at hd
    unfold ptAdd ptScale at hd; unfold Vz at *; unfold ptDot at hd ⊢; grind
  refine ⟨U, Vz, hUVne, hUVgr, ?_⟩
  rcases hNotAll.2.2 with h3U | h3V
  · refine ⟨ptDot M1 Vz * ptDot M2 Vz * ptDot M3 U, -(U.z * U.z * cHess F U),
      domain_ne_zero_mul _ _ (domain_ne_zero_mul _ _ hNotAll.1 hNotAll.2.1) h3U, ?_, ?_, ?_, ?_⟩
    · rw [cEval_cubicSub, cEval_cubicScale, cEval_cubicScale, cEval_lineProd, hU, hM1U]; grind
    · rw [cPol_cubicSub, cPol_cubicScale, cPol_cubicScale, cPol_lineProd, hpolUV, hM1U, hM2U]; grind
    · rw [cPol_cubicSub, cPol_cubicScale, cPol_cubicScale, cPol_lineProd, hpolVU, hM1U, hM2U]; grind
    · rw [cEval_cubicSub, cEval_cubicScale, cEval_cubicScale, cEval_lineProd, hFV]; grind
  · refine ⟨ptDot M1 Vz * ptDot M2 Vz * ptDot M3 Vz, U.z * U.z * (theta1 F U U).z,
      domain_ne_zero_mul _ _ (domain_ne_zero_mul _ _ hNotAll.1 hNotAll.2.1) h3V, ?_, ?_, ?_, ?_⟩
    · rw [cEval_cubicSub, cEval_cubicScale, cEval_cubicScale, cEval_lineProd, hU, hM1U]; grind
    · rw [cPol_cubicSub, cPol_cubicScale, cPol_cubicScale, cPol_lineProd, hpolUV, hM1U, hM2U]; grind
    · rw [cPol_cubicSub, cPol_cubicScale, cPol_cubicScale, cPol_lineProd, hpolVU, hM1U, hM2U]; grind
    · rw [cEval_cubicSub, cEval_cubicScale, cEval_cubicScale, cEval_lineProd, hFV]; grind

private theorem binPropOnLine_of_cycCubic (F : Cubic10 R) (M1 M2 M3 L : Pt3 R)
    (h : BinPropOnLine (cycCubic F) (cubicOfLineProd (cycPt M1) (cycPt M2) (cycPt M3)) (cycPt L)) :
    BinPropOnLine F (cubicOfLineProd M1 M2 M3) L := by
  rcases h with ⟨U, V, hUVne, hUVL, mu, nu, hmu, h0, h1, h2, h3⟩
  let U' := invCycPt U
  let V' := invCycPt V
  have hcu : cycPt U' = U := by cases U; rfl
  have hcv : cycPt V' = V := by cases V; rfl
  have hUVne' : ptCross U' V' ≠ ptZero := by
    intro hz; apply hUVne; unfold U' V' invCycPt at hz; unfold ptCross ptZero at hz ⊢
    simp only [Pt3.mk.injEq] at hz ⊢; exact ⟨by grind, by grind, by grind⟩
  have hUVL' : ptCross (ptCross U' V') L = ptZero := by
    unfold U' V' invCycPt; unfold cycPt at hUVL; unfold ptCross ptZero at hUVL ⊢
    simp only [Pt3.mk.injEq] at hUVL ⊢; exact ⟨by grind, by grind, by grind⟩
  have hevF : ∀ P, cEval (cycCubic F) (cycPt P) = cEval F P :=
    fun P => (cubic10_integral_hessian_mod23_and_cyclic_symmetry F P P).2.2.1
  have hpolF : ∀ P Q, cPol (cycCubic F) (cycPt P) (cycPt Q) = cPol F P Q := by
    intro P Q; unfold cPol
    rw [(cubic10_integral_hessian_mod23_and_cyclic_symmetry F P P).2.2.2.1]
    unfold ptDot cycPt; grind
  have hdotC : ∀ A B : Pt3 R, ptDot (cycPt A) (cycPt B) = ptDot A B := by
    intro A B; unfold ptDot cycPt; grind
  refine ⟨U', V', hUVne', hUVL', mu, nu, hmu, ?_, ?_, ?_, ?_⟩
  · rw [← hcu] at h0
    rw [cEval_cubicSub, cEval_cubicScale, cEval_cubicScale, hevF, cEval_lineProd, hdotC, hdotC, hdotC] at h0
    rw [cEval_cubicSub, cEval_cubicScale, cEval_cubicScale, cEval_lineProd]; exact h0
  · rw [← hcu, ← hcv] at h1
    rw [cPol_cubicSub, cPol_cubicScale, cPol_cubicScale, hpolF, cPol_lineProd,
        hdotC, hdotC, hdotC, hdotC, hdotC, hdotC] at h1
    rw [cPol_cubicSub, cPol_cubicScale, cPol_cubicScale, cPol_lineProd]; exact h1
  · rw [← hcu, ← hcv] at h2
    rw [cPol_cubicSub, cPol_cubicScale, cPol_cubicScale, hpolF, cPol_lineProd,
        hdotC, hdotC, hdotC, hdotC, hdotC, hdotC] at h2
    rw [cPol_cubicSub, cPol_cubicScale, cPol_cubicScale, cPol_lineProd]; exact h2
  · rw [← hcv] at h3
    rw [cEval_cubicSub, cEval_cubicScale, cEval_cubicScale, hevF, cEval_lineProd, hdotC, hdotC, hdotC] at h3
    rw [cEval_cubicSub, cEval_cubicScale, cEval_cubicScale, cEval_lineProd]; exact h3

private theorem tangent_binProp_any (F : Cubic10 R) (M1 M2 M3 U : Pt3 R)
    (hU : cEval F U = 0) (hSmU : cGrad F U ≠ ptZero)
    (hM1U : ptDot M1 U = 0) (hM2U : ptDot M2 U = 0) (hM3T : ptDot M3 (theta1 F U U) = 0)
    (hM1ne : ptCross M1 (cGrad F U) ≠ ptZero)
    (hM2ne : ptCross M2 (cGrad F U) ≠ ptZero)
    (hM3ne : ptCross M3 (cGrad F U) ≠ ptZero) :
    BinPropOnLine F (cubicOfLineProd M1 M2 M3) (cGrad F U) := by
  have hUne : U ≠ ptZero := by
    intro h0; subst h0; apply hSmU; unfold cGrad ptZero; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  have hHelper : ∀ (F' : Cubic10 R) (N1 N2 N3 P : Pt3 R),
      cEval F' P = 0 → cGrad F' P ≠ ptZero → P.z ≠ 0 →
      ptDot N1 P = 0 → ptDot N2 P = 0 → ptDot N3 (theta1 F' P P) = 0 →
      ptCross N1 (cGrad F' P) ≠ ptZero → ptCross N2 (cGrad F' P) ≠ ptZero → ptCross N3 (cGrad F' P) ≠ ptZero →
      BinPropOnLine F' (cubicOfLineProd N1 N2 N3) (cGrad F' P) := by
    intro F' N1 N2 N3 P hFP hSmP hPz h1P h2P h3T h1ne h2ne h3ne
    have hPVz : ptCross P (tanVz F' P) = ptScale P.z (cGrad F' P) := by
      have hgr := cGrad_dot_self F' P; rw [hFP] at hgr
      unfold ptDot at hgr; unfold tanVz ptCross ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
    have hDotVz : ∀ M : Pt3 R, ptCross M (cGrad F' P) ≠ ptZero → ptDot M P = 0 → ptDot M (tanVz F' P) ≠ 0 := by
      intro M hMne hMP hMV
      have h0 : projEq M (ptCross P (tanVz F' P)) := projEq_of_perp_two_r M P (tanVz F' P) hMP hMV
      rw [hPVz] at h0
      apply hMne; apply ptScale_cancel P.z _ hPz
      unfold projEq at h0; unfold ptCross ptScale ptZero at h0 ⊢
      simp only [Pt3.mk.injEq] at h0 ⊢; exact ⟨by grind, by grind, by grind⟩
    have hN3UV : ptDot N3 P ≠ 0 ∨ ptDot N3 (tanVz F' P) ≠ 0 := by
      apply Classical.byContradiction; intro h
      have ha : ptDot N3 P = 0 := Classical.byContradiction (fun x => h (Or.inl x))
      have hb : ptDot N3 (tanVz F' P) = 0 := Classical.byContradiction (fun x => h (Or.inr x))
      exact hDotVz N3 h3ne ha hb
    exact tangent_binProp_z F' N1 N2 N3 P hFP hSmP hPz h1P h2P h3T
      ⟨hDotVz N1 h1ne h1P, hDotVz N2 h2ne h2P, hN3UV⟩
  have hdotC : ∀ A B : Pt3 R, ptDot (cycPt A) (cycPt B) = ptDot A B := fun A B => by unfold ptDot cycPt; grind
  have hcrC : ∀ A B : Pt3 R, ptCross A B ≠ ptZero → ptCross (cycPt A) (cycPt B) ≠ ptZero := by
    intro A B hne h0; apply hne; unfold cycPt at h0; unfold ptCross ptZero at h0 ⊢
    simp only [Pt3.mk.injEq] at h0 ⊢; exact ⟨by grind, by grind, by grind⟩
  rcases pt_nonzero_coord U hUne with hx | hy | hz
  · have hs1 := cubic10_integral_hessian_mod23_and_cyclic_symmetry F U U
    have hs2 := cubic10_integral_hessian_mod23_and_cyclic_symmetry (cycCubic F) (cycPt U) (cycPt U)
    apply binPropOnLine_of_cycCubic F M1 M2 M3 (cGrad F U)
    apply binPropOnLine_of_cycCubic (cycCubic F) (cycPt M1) (cycPt M2) (cycPt M3) (cycPt (cGrad F U))
    rw [← hs1.2.2.2.1, ← hs2.2.2.2.1]
    apply hHelper (cycCubic (cycCubic F)) (cycPt (cycPt M1)) (cycPt (cycPt M2)) (cycPt (cycPt M3)) (cycPt (cycPt U))
    · rw [hs2.2.2.1, hs1.2.2.1, hU]
    · rw [hs2.2.2.2.1, hs1.2.2.2.1]; intro h0; apply hSmU; unfold cycPt at h0; unfold ptZero at h0 ⊢
      cases hG : cGrad F U; rw [hG] at h0; simp only [Pt3.mk.injEq] at h0 ⊢; exact ⟨h0.2.2, h0.1, h0.2.1⟩
    · exact hx
    · rw [hdotC, hdotC]; exact hM1U
    · rw [hdotC, hdotC]; exact hM2U
    · rw [hs2.2.2.2.2.2.2.2, hs1.2.2.2.2.2.2.2, hdotC, hdotC]; exact hM3T
    · rw [hs2.2.2.2.1, hs1.2.2.2.1]; exact hcrC _ _ (hcrC _ _ hM1ne)
    · rw [hs2.2.2.2.1, hs1.2.2.2.1]; exact hcrC _ _ (hcrC _ _ hM2ne)
    · rw [hs2.2.2.2.1, hs1.2.2.2.1]; exact hcrC _ _ (hcrC _ _ hM3ne)
  · have hs1 := cubic10_integral_hessian_mod23_and_cyclic_symmetry F U U
    apply binPropOnLine_of_cycCubic F M1 M2 M3 (cGrad F U)
    rw [← hs1.2.2.2.1]
    apply hHelper (cycCubic F) (cycPt M1) (cycPt M2) (cycPt M3) (cycPt U)
    · rw [hs1.2.2.1, hU]
    · rw [hs1.2.2.2.1]; intro h0; apply hSmU; unfold cycPt at h0; unfold ptZero at h0 ⊢
      cases hG : cGrad F U; rw [hG] at h0; simp only [Pt3.mk.injEq] at h0 ⊢; exact ⟨h0.2.1, h0.2.2, h0.1⟩
    · exact hy
    · rw [hdotC]; exact hM1U
    · rw [hdotC]; exact hM2U
    · rw [hs1.2.2.2.2.2.2.2, hdotC]; exact hM3T
    · rw [hs1.2.2.2.1]; exact hcrC _ _ hM1ne
    · rw [hs1.2.2.2.1]; exact hcrC _ _ hM2ne
    · rw [hs1.2.2.2.1]; exact hcrC _ _ hM3ne
  · exact hHelper F M1 M2 M3 U hU hSmU hz hM1U hM2U hM3T hM1ne hM2ne hM3ne

theorem cubic10_exact_chord_and_tangent_binary_splitting_specZ (F : Cubic10 R) (M1 M2 M3 U V : Pt3 R)
    (hLF : LineFree F) (hU : cEval F U = 0) (hSmU : cGrad F U ≠ ptZero)
    (hV : cEval F V = 0) (hVne : V ≠ ptZero)
    (hM1U : ptDot M1 U = 0) (hM2V : ptDot M2 V = 0) (hM3W : ptDot M3 (starPt F U V) = 0)
    (hM1ne : ptCross M1 (starLine F U V) ≠ ptZero)
    (hM2ne : ptCross M2 (starLine F U V) ≠ ptZero)
    (hM3ne : ptCross M3 (starLine F U V) ≠ ptZero) :
    BinPropOnLine F (cubicOfLineProd M1 M2 M3) (starLine F U V) := by
  by_cases hcr : ptCross U V = ptZero
  · have hsl : starLine F U V = cGrad F U := by unfold starLine; simp only [hcr, ↓reduceIte]
    rw [hsl] at hM1ne hM2ne hM3ne ⊢
    have hst : starPt F U V = theta1 F U V := by
      unfold starPt
      have hz : theta2 F U V = ptZero := (cubic10_exact_chord_law_specZ F U V hLF hU hV).mpr hcr
      simp only [hz, ↓reduceIte]
    rw [hst] at hM3W
    have hM2U : ptDot M2 U = 0 := by
      rcases pt_nonzero_coord V hVne with hx | hy | hz
      · have hsc : ptScale V.x U = ptScale U.x V := by
          unfold ptCross ptZero at hcr; unfold ptScale; simp only [Pt3.mk.injEq] at hcr ⊢; exact ⟨by grind, by grind, by grind⟩
        have hd := congrArg (ptDot M2) hsc; unfold ptScale at hd; unfold ptDot at hd hM2V
        have h0 : V.x * ptDot M2 U = 0 := by unfold ptDot; grind
        exact (IsDomain.mul_eq_zero _ _ h0).resolve_left hx
      · have hsc : ptScale V.y U = ptScale U.y V := by
          unfold ptCross ptZero at hcr; unfold ptScale; simp only [Pt3.mk.injEq] at hcr ⊢; exact ⟨by grind, by grind, by grind⟩
        have hd := congrArg (ptDot M2) hsc; unfold ptScale at hd; unfold ptDot at hd hM2V
        have h0 : V.y * ptDot M2 U = 0 := by unfold ptDot; grind
        exact (IsDomain.mul_eq_zero _ _ h0).resolve_left hy
      · have hsc : ptScale V.z U = ptScale U.z V := by
          unfold ptCross ptZero at hcr; unfold ptScale; simp only [Pt3.mk.injEq] at hcr ⊢; exact ⟨by grind, by grind, by grind⟩
        have hd := congrArg (ptDot M2) hsc; unfold ptScale at hd; unfold ptDot at hd hM2V
        have h0 : V.z * ptDot M2 U = 0 := by unfold ptDot; grind
        exact (IsDomain.mul_eq_zero _ _ h0).resolve_left hz
    have hM3T : ptDot M3 (theta1 F U U) = 0 := by
      rcases pt_nonzero_coord V hVne with hx | hy | hz
      · have hsc : ptScale V.x U = ptScale U.x V := by
          unfold ptCross ptZero at hcr; unfold ptScale; simp only [Pt3.mk.injEq] at hcr ⊢; exact ⟨by grind, by grind, by grind⟩
        have ht := congrArg (theta1 F U) hsc; rw [theta1_scale_right, theta1_scale_right] at ht
        have hd := congrArg (ptDot M3) ht; unfold ptScale at hd; unfold ptDot at hd hM3W
        have h0 : (V.x * V.x) * ptDot M3 (theta1 F U U) = 0 := by unfold ptDot; grind
        exact (IsDomain.mul_eq_zero _ _ h0).resolve_left (domain_ne_zero_mul V.x V.x hx hx)
      · have hsc : ptScale V.y U = ptScale U.y V := by
          unfold ptCross ptZero at hcr; unfold ptScale; simp only [Pt3.mk.injEq] at hcr ⊢; exact ⟨by grind, by grind, by grind⟩
        have ht := congrArg (theta1 F U) hsc; rw [theta1_scale_right, theta1_scale_right] at ht
        have hd := congrArg (ptDot M3) ht; unfold ptScale at hd; unfold ptDot at hd hM3W
        have h0 : (V.y * V.y) * ptDot M3 (theta1 F U U) = 0 := by unfold ptDot; grind
        exact (IsDomain.mul_eq_zero _ _ h0).resolve_left (domain_ne_zero_mul V.y V.y hy hy)
      · have hsc : ptScale V.z U = ptScale U.z V := by
          unfold ptCross ptZero at hcr; unfold ptScale; simp only [Pt3.mk.injEq] at hcr ⊢; exact ⟨by grind, by grind, by grind⟩
        have ht := congrArg (theta1 F U) hsc; rw [theta1_scale_right, theta1_scale_right] at ht
        have hd := congrArg (ptDot M3) ht; unfold ptScale at hd; unfold ptDot at hd hM3W
        have h0 : (V.z * V.z) * ptDot M3 (theta1 F U U) = 0 := by unfold ptDot; grind
        exact (IsDomain.mul_eq_zero _ _ h0).resolve_left (domain_ne_zero_mul V.z V.z hz hz)
    exact tangent_binProp_any F M1 M2 M3 U hU hSmU hM1U hM2U hM3T hM1ne hM2ne hM3ne
  · have hsl : starLine F U V = ptCross U V := by unfold starLine; simp only [hcr, ↓reduceIte]
    have hst : starPt F U V = theta2 F U V := by
      unfold starPt
      have hne : theta2 F U V ≠ ptZero := fun h => hcr ((cubic10_exact_chord_law_specZ F U V hLF hU hV).mp h)
      simp only [hne, ↓reduceIte]
    rw [hsl] at hM1ne hM2ne hM3ne ⊢
    rw [hst, theta2_explicit_pol] at hM3W
    have hM1V : ptDot M1 V ≠ 0 := fun h0 => hM1ne (projEq_of_perp_two_r M1 U V hM1U h0)
    have hM2U : ptDot M2 U ≠ 0 := fun h0 => hM2ne (projEq_of_perp_two_r M2 U V h0 hM2V)
    have hM3UV : ptDot M3 U ≠ 0 ∨ ptDot M3 V ≠ 0 := by
      apply Classical.byContradiction; intro h
      have h1 : ptDot M3 U = 0 := Classical.byContradiction (fun hx => h (Or.inl hx))
      have h2 : ptDot M3 V = 0 := Classical.byContradiction (fun hy => h (Or.inr hy))
      exact hM3ne (projEq_of_perp_two_r M3 U V h1 h2)
    have hrel : cPol F U V * ptDot M3 V = cPol F V U * ptDot M3 U := by
      unfold ptDot ptSub ptScale at hM3W; unfold ptDot; grind
    refine ⟨U, V, hcr, by unfold ptCross ptZero; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩, ?_⟩
    rcases hM3UV with h3U | h3V
    · refine ⟨ptDot M1 V * ptDot M2 U * ptDot M3 U, cPol F U V,
        domain_ne_zero_mul _ _ (domain_ne_zero_mul _ _ hM1V hM2U) h3U, ?_, ?_, ?_, ?_⟩
      · rw [cEval_cubicSub, cEval_cubicScale, cEval_cubicScale, cEval_lineProd, hU, hM1U]; grind
      · rw [cPol_cubicSub, cPol_cubicScale, cPol_cubicScale, cPol_lineProd, hM1U, hM2V]; grind
      · rw [cPol_cubicSub, cPol_cubicScale, cPol_cubicScale, cPol_lineProd, hM1U, hM2V]; grind
      · rw [cEval_cubicSub, cEval_cubicScale, cEval_cubicScale, cEval_lineProd, hV, hM2V]; grind
    · refine ⟨ptDot M1 V * ptDot M2 U * ptDot M3 V, cPol F V U,
        domain_ne_zero_mul _ _ (domain_ne_zero_mul _ _ hM1V hM2U) h3V, ?_, ?_, ?_, ?_⟩
      · rw [cEval_cubicSub, cEval_cubicScale, cEval_cubicScale, cEval_lineProd, hU, hM1U]; grind
      · rw [cPol_cubicSub, cPol_cubicScale, cPol_cubicScale, cPol_lineProd, hM1U, hM2V]; grind
      · rw [cPol_cubicSub, cPol_cubicScale, cPol_cubicScale, cPol_lineProd, hM1U, hM2V]; grind
      · rw [cEval_cubicSub, cEval_cubicScale, cEval_cubicScale, cEval_lineProd, hV, hM2V]; grind

def CBNonDegenerate (F : Cubic10 R) (O A B C : Pt3 R) : Prop :=
  let P5 := starPt F A B
  let P6 := starPt F O P5
  let P7 := starPt F B C
  let P8 := starPt F O P7
  let L1 := starLine F A B
  let L2 := starLine F O P7
  let L3 := starLine F P6 C
  let M1 := starLine F B C
  let M2 := starLine F O P5
  let M3 := starLine F A P8
  let Lpt := starPt F P6 C
  let Rpt := starPt F A P8
  let Z := ptCross L1 L2
  Z ≠ ptZero ∧ cEval F Z ≠ 0 ∧
  ptDot M1 Z ≠ 0 ∧ ptDot M2 Z ≠ 0 ∧ ptDot M3 Z ≠ 0 ∧
  ptCross M1 L1 ≠ ptZero ∧ ptCross M2 L1 ≠ ptZero ∧ ptCross M3 L1 ≠ ptZero ∧
  ptCross M1 L2 ≠ ptZero ∧ ptCross M2 L2 ≠ ptZero ∧ ptCross M3 L2 ≠ ptZero ∧
  ptDot L1 P6 ≠ 0 ∧ ptDot L2 P6 ≠ 0 ∧ ptDot L1 C ≠ 0 ∧ ptDot L2 C ≠ 0 ∧
  ptCross L3 M3 ≠ ptZero ∧
  ptDot M1 Lpt ≠ 0 ∧ ptDot M2 Lpt ≠ 0 ∧ ptDot L1 Rpt ≠ 0 ∧ ptDot L2 Rpt ≠ 0

private theorem cGrad_projEq_of_projEq (F : Cubic10 R) (P Q : Pt3 R)
    (hPne : P ≠ ptZero) (hPQ : projEq P Q) :
    projEq (cGrad F P) (cGrad F Q) := by
  have hsc_grad : ∀ (k : R) (V : Pt3 R), cGrad F (ptScale k V) = ptScale (k * k) (cGrad F V) := by
    intro k V; unfold cGrad ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  rcases pt_nonzero_coord P hPne with hx | hy | hz
  · have hsc : ptScale P.x Q = ptScale Q.x P := by
      unfold projEq ptCross ptZero at hPQ; unfold ptScale
      simp only [Pt3.mk.injEq] at hPQ ⊢; exact ⟨by grind, by grind, by grind⟩
    have hg := congrArg (cGrad F) hsc; rw [hsc_grad, hsc_grad] at hg
    apply ptScale_cancel (P.x * P.x) _ (domain_ne_zero_mul P.x P.x hx hx)
    have h1 : ptScale (P.x * P.x) (ptCross (cGrad F P) (cGrad F Q)) =
        ptCross (cGrad F P) (ptScale (P.x * P.x) (cGrad F Q)) := by
      unfold ptCross ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
    rw [h1, hg]; unfold ptCross ptScale ptZero; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  · have hsc : ptScale P.y Q = ptScale Q.y P := by
      unfold projEq ptCross ptZero at hPQ; unfold ptScale
      simp only [Pt3.mk.injEq] at hPQ ⊢; exact ⟨by grind, by grind, by grind⟩
    have hg := congrArg (cGrad F) hsc; rw [hsc_grad, hsc_grad] at hg
    apply ptScale_cancel (P.y * P.y) _ (domain_ne_zero_mul P.y P.y hy hy)
    have h1 : ptScale (P.y * P.y) (ptCross (cGrad F P) (cGrad F Q)) =
        ptCross (cGrad F P) (ptScale (P.y * P.y) (cGrad F Q)) := by
      unfold ptCross ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
    rw [h1, hg]; unfold ptCross ptScale ptZero; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  · have hsc : ptScale P.z Q = ptScale Q.z P := by
      unfold projEq ptCross ptZero at hPQ; unfold ptScale
      simp only [Pt3.mk.injEq] at hPQ ⊢; exact ⟨by grind, by grind, by grind⟩
    have hg := congrArg (cGrad F) hsc; rw [hsc_grad, hsc_grad] at hg
    apply ptScale_cancel (P.z * P.z) _ (domain_ne_zero_mul P.z P.z hz hz)
    have h1 : ptScale (P.z * P.z) (ptCross (cGrad F P) (cGrad F Q)) =
        ptCross (cGrad F P) (ptScale (P.z * P.z) (cGrad F Q)) := by
      unfold ptCross ptScale; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
    rw [h1, hg]; unfold ptCross ptScale ptZero; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩

theorem cubic10_cayley_bacharach_nonflex_associativity_specZ (F : Cubic10 R) (O A B C : Pt3 R)
    (hSmF : SmoothCubic F)
    (hO : cEval F O = 0) (hOne : O ≠ ptZero)
    (hA : cEval F A = 0) (hAne : A ≠ ptZero)
    (hB : cEval F B = 0) (hBne : B ≠ ptZero)
    (hC : cEval F C = 0) (hCne : C ≠ ptZero)
    (hCB : CBNonDegenerate F O A B C) :
    projEq (addO F O (addO F O A B) C) (addO F O A (addO F O B C)) := by
  have hLF := hSmF.1
  have hSmO := hSmF.2 O hO hOne; have hSmA := hSmF.2 A hA hAne
  have hSmB := hSmF.2 B hB hBne; have hSmC := hSmF.2 C hC hCne
  let P5 := starPt F A B
  have hP5 : cEval F P5 = 0 := starPt_on_curve F A B hLF hA hB
  have hP5ne : P5 ≠ ptZero := starPt_ne_zero F A B hLF hA hSmA hB hSmB
  have hSmP5 := hSmF.2 P5 hP5 hP5ne
  let P6 := starPt F O P5
  have hP6 : cEval F P6 = 0 := starPt_on_curve F O P5 hLF hO hP5
  have hP6ne : P6 ≠ ptZero := starPt_ne_zero F O P5 hLF hO hSmO hP5 hSmP5
  have hSmP6 := hSmF.2 P6 hP6 hP6ne
  let P7 := starPt F B C
  have hP7 : cEval F P7 = 0 := starPt_on_curve F B C hLF hB hC
  have hP7ne : P7 ≠ ptZero := starPt_ne_zero F B C hLF hB hSmB hC hSmC
  have hSmP7 := hSmF.2 P7 hP7 hP7ne
  let P8 := starPt F O P7
  have hP8 : cEval F P8 = 0 := starPt_on_curve F O P7 hLF hO hP7
  have hP8ne : P8 ≠ ptZero := starPt_ne_zero F O P7 hLF hO hSmO hP7 hSmP7
  have hSmP8 := hSmF.2 P8 hP8 hP8ne
  let L1 := starLine F A B; let L2 := starLine F O P7; let L3 := starLine F P6 C
  let M1 := starLine F B C; let M2 := starLine F O P5; let M3 := starLine F A P8
  let Lpt := starPt F P6 C; let Rpt := starPt F A P8
  have hLpt : cEval F Lpt = 0 := starPt_on_curve F P6 C hLF hP6 hC
  have hLptne : Lpt ≠ ptZero := starPt_ne_zero F P6 C hLF hP6 hSmP6 hC hSmC
  have hRpt : cEval F Rpt = 0 := starPt_on_curve F A P8 hLF hA hP8
  have hRptne : Rpt ≠ ptZero := starPt_ne_zero F A P8 hLF hA hSmA hP8 hSmP8
  have hM1dots := starLine_dots F B C hLF hB hC
  have hM2dots := starLine_dots F O P5 hLF hO hP5
  have hM3dots := starLine_dots F A P8 hLF hA hP8
  have hL3dots := starLine_dots F P6 C hLF hP6 hC
  have hProp1 : BinPropOnLine F (cubicOfLineProd M1 M2 M3) L1 := by
    have hbp := cubic10_exact_chord_and_tangent_binary_splitting_specZ F M3 M1 M2 A B hLF hA hSmA hB hBne
      hM3dots.1 hM1dots.1 hM2dots.2.1 hCB.2.2.2.2.2.2.2.1 hCB.2.2.2.2.2.1 hCB.2.2.2.2.2.2.1
    have hord : cubicOfLineProd M3 M1 M2 = cubicOfLineProd M1 M2 M3 := by
      unfold cubicOfLineProd; simp only [Cubic10.mk.injEq]
      exact ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩
    rw [← hord]; exact hbp
  have hProp2 : BinPropOnLine F (cubicOfLineProd M1 M2 M3) L2 := by
    have hbp := cubic10_exact_chord_and_tangent_binary_splitting_specZ F M2 M1 M3 O P7 hLF hO hSmO hP7 hP7ne
      hM2dots.1 hM1dots.2.2 hM3dots.2.1 hCB.2.2.2.2.2.2.2.2.2.1 hCB.2.2.2.2.2.2.2.2.1 hCB.2.2.2.2.2.2.2.2.2.2.1
    have hord : cubicOfLineProd M2 M1 M3 = cubicOfLineProd M1 M2 M3 := by
      unfold cubicOfLineProd; simp only [Cubic10.mk.injEq]
      exact ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩
    rw [← hord]; exact hbp
  have hL3cond : ThirdLineCondition F L1 L2 L3 M1 M2 M3 := by
    by_cases h6C : ptCross P6 C = ptZero
    · right
      have hL3eq : L3 = cGrad F P6 := by unfold L3 starLine; simp only [h6C, ↓reduceIte]
      have hM2C : ptDot M2 C = 0 := by
        have hM2P6 : ptDot M2 P6 = 0 := hM2dots.2.2
        rcases pt_nonzero_coord P6 hP6ne with hx | hy | hz
        · have hsc : ptScale P6.x C = ptScale C.x P6 := by
            unfold ptCross ptZero at h6C; unfold ptScale; simp only [Pt3.mk.injEq] at h6C ⊢; exact ⟨by grind, by grind, by grind⟩
          have hd := congrArg (ptDot M2) hsc; unfold ptScale at hd; unfold ptDot at hd hM2P6
          have h0 : P6.x * ptDot M2 C = 0 := by unfold ptDot; grind
          exact (IsDomain.mul_eq_zero _ _ h0).resolve_left hx
        · have hsc : ptScale P6.y C = ptScale C.y P6 := by
            unfold ptCross ptZero at h6C; unfold ptScale; simp only [Pt3.mk.injEq] at h6C ⊢; exact ⟨by grind, by grind, by grind⟩
          have hd := congrArg (ptDot M2) hsc; unfold ptScale at hd; unfold ptDot at hd hM2P6
          have h0 : P6.y * ptDot M2 C = 0 := by unfold ptDot; grind
          exact (IsDomain.mul_eq_zero _ _ h0).resolve_left hy
        · have hsc : ptScale P6.z C = ptScale C.z P6 := by
            unfold ptCross ptZero at h6C; unfold ptScale; simp only [Pt3.mk.injEq] at h6C ⊢; exact ⟨by grind, by grind, by grind⟩
          have hd := congrArg (ptDot M2) hsc; unfold ptScale at hd; unfold ptDot at hd hM2P6
          have h0 : P6.z * ptDot M2 C = 0 := by unfold ptDot; grind
          exact (IsDomain.mul_eq_zero _ _ h0).resolve_left hz
      refine ⟨C, ?_, hCB.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hCB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hC, hM1dots.2.1, hM2C⟩
      rw [hL3eq]; exact cGrad_projEq_of_projEq F P6 C hP6ne h6C
    · left
      refine ⟨P6, C, h6C, hL3dots.1, hL3dots.2.1,
        hCB.2.2.2.2.2.2.2.2.2.2.2.1, hCB.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hCB.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hCB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hP6, hC, ?_, ?_⟩
      · rw [cEval_lineProd, hM2dots.2.2]; grind
      · rw [cEval_lineProd, hM1dots.2.1]; grind
  have hSyz := cubic10_universal_cayley_bacharach_syzygy_specZ F L1 L2 L3 M1 M2 M3
    hCB.1 (starLine_ne_zero F P6 C hSmP6) ⟨hCB.2.2.1, hCB.2.2.2.1, hCB.2.2.2.2.1⟩ hProp1 hProp2 hL3cond
  rcases hSyz with ⟨al, be, ga, _hal, hsyz, _h9th, hga, hbe⟩
  have hgaNe : ga ≠ 0 := hga hCB.2.1
  have hbeNe : be ≠ 0 := hbe hLF
  have hM3L : ptDot M3 Lpt = 0 := by
    have h := hsyz Lpt; rw [hLpt, hL3dots.2.2] at h
    have h' : (ga * ptDot M1 Lpt * ptDot M2 Lpt) * ptDot M3 Lpt = 0 := by grind
    exact (IsDomain.mul_eq_zero _ _ h').resolve_left
      (domain_ne_zero_mul _ _ (domain_ne_zero_mul _ _ hgaNe hCB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        hCB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hL_Q9 : projEq Lpt (ptCross L3 M3) := projEq_of_perp_two Lpt L3 M3 hL3dots.2.2 hM3L
  have hL3R : ptDot L3 Rpt = 0 := by
    have h := hsyz Rpt; rw [hRpt, hM3dots.2.2] at h
    have h' : (be * ptDot L1 Rpt * ptDot L2 Rpt) * ptDot L3 Rpt = 0 := by grind
    exact (IsDomain.mul_eq_zero _ _ h').resolve_left
      (domain_ne_zero_mul _ _ (domain_ne_zero_mul _ _ hbeNe hCB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        hCB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  have hR_Q9 : projEq Rpt (ptCross L3 M3) := projEq_of_perp_two Rpt L3 M3 hL3R hM3dots.2.2
  have hLR : projEq Lpt Rpt :=
    projEq_trans Lpt (ptCross L3 M3) Rpt hL_Q9 (projEq_symm _ _ hR_Q9) hCB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold addO
  exact starPt_projEq_right F O Lpt Rpt hLF hO hSmO hLpt (hSmF.2 _ hLpt hLptne) hRpt (hSmF.2 _ hRpt hRptne) hLR

theorem cubic10_unconditional_cancellation_specZ (F : Cubic10 R) (O X Y T : Pt3 R)
    (hSmF : SmoothCubic F)
    (hO : cEval F O = 0) (hOne : O ≠ ptZero)
    (hX : cEval F X = 0) (hXne : X ≠ ptZero)
    (hY : cEval F Y = 0) (hYne : Y ≠ ptZero)
    (hT : cEval F T = 0) (hTne : T ≠ ptZero)
    (heq : projEq (addO F O X T) (addO F O Y T)) :
    projEq X Y := by
  have hLF := hSmF.1
  have hSmO := hSmF.2 O hO hOne; have hSmX := hSmF.2 X hX hXne
  have hSmY := hSmF.2 Y hY hYne; have hSmT := hSmF.2 T hT hTne
  have hXT := starPt_on_curve F X T hLF hX hT
  have hXTne := starPt_ne_zero F X T hLF hX hSmX hT hSmT
  have hYT := starPt_on_curve F Y T hLF hY hT
  have hYTne := starPt_ne_zero F Y T hLF hY hSmY hT hSmT
  have hOXT := starPt_on_curve F O (starPt F X T) hLF hO hXT
  have hOXTne := starPt_ne_zero F O (starPt F X T) hLF hO hSmO hXT (hSmF.2 _ hXT hXTne)
  have hOYT := starPt_on_curve F O (starPt F Y T) hLF hO hYT
  have hOYTne := starPt_ne_zero F O (starPt F Y T) hLF hO hSmO hYT (hSmF.2 _ hYT hYTne)
  have hs1 := starPt_projEq_right F O (addO F O X T) (addO F O Y T) hLF hO hSmO
    hOXT (hSmF.2 _ hOXT hOXTne) hOYT (hSmF.2 _ hOYT hOYTne) heq
  have hiX := cubic10_chord_tangent_involution_specZ F O (starPt F X T) hSmF hO hOne hXT hXTne
  have hiY := cubic10_chord_tangent_involution_specZ F O (starPt F Y T) hSmF hO hOne hYT hYTne
  have hXTYT : projEq (starPt F X T) (starPt F Y T) :=
    projEq_trans _ (starPt F O (addO F O Y T)) _
      (projEq_trans _ (starPt F O (addO F O X T)) _ (projEq_symm _ _ hiX) hs1
        (starPt_ne_zero F O _ hLF hO hSmO hOXT (hSmF.2 _ hOXT hOXTne)))
      hiY (starPt_ne_zero F O _ hLF hO hSmO hOYT (hSmF.2 _ hOYT hOYTne))
  have hTX := starPt_on_curve F T X hLF hT hX
  have hTXne := starPt_ne_zero F T X hLF hT hSmT hX hSmX
  have hTY := starPt_on_curve F T Y hLF hT hY
  have hTYne := starPt_ne_zero F T Y hLF hT hSmT hY hSmY
  have hc1 := starPt_projEq_right F T (starPt F T X) (starPt F X T) hLF hT hSmT
    hTX (hSmF.2 _ hTX hTXne) hXT (hSmF.2 _ hXT hXTne) (starPt_comm F X T hX hT)
  have hc2 := starPt_projEq_right F T (starPt F X T) (starPt F Y T) hLF hT hSmT
    hXT (hSmF.2 _ hXT hXTne) hYT (hSmF.2 _ hYT hYTne) hXTYT
  have hc3 := starPt_projEq_right F T (starPt F Y T) (starPt F T Y) hLF hT hSmT
    hYT (hSmF.2 _ hYT hYTne) hTY (hSmF.2 _ hTY hTYne) (projEq_symm _ _ (starPt_comm F Y T hY hT))
  have hTTX := cubic10_chord_tangent_involution_specZ F T X hSmF hT hTne hX hXne
  have hTTY := cubic10_chord_tangent_involution_specZ F T Y hSmF hT hTne hY hYne
  have hm1 := projEq_trans X (starPt F T (starPt F T X)) (starPt F T (starPt F X T))
    (projEq_symm _ _ hTTX) hc1 (starPt_ne_zero F T _ hLF hT hSmT hTX (hSmF.2 _ hTX hTXne))
  have hm2 := projEq_trans X (starPt F T (starPt F X T)) (starPt F T (starPt F Y T))
    hm1 hc2 (starPt_ne_zero F T _ hLF hT hSmT hXT (hSmF.2 _ hXT hXTne))
  have hm3 := projEq_trans X (starPt F T (starPt F Y T)) (starPt F T (starPt F T Y))
    hm2 hc3 (starPt_ne_zero F T _ hLF hT hSmT hYT (hSmF.2 _ hYT hYTne))
  exact projEq_trans X (starPt F T (starPt F T Y)) Y hm3 hTTY
    (starPt_ne_zero F T _ hLF hT hSmT hTY (hSmF.2 _ hTY hTYne))

/-- Projective congruence of `addO` in BOTH arguments. -/
theorem addO_projEq_congr (F : Cubic10 R) (O P1 P2 Q1 Q2 : Pt3 R)
    (hSmF : SmoothCubic F)
    (hO : cEval F O = 0) (hOne : O ≠ ptZero)
    (hP1 : cEval F P1 = 0) (hP1ne : P1 ≠ ptZero)
    (hP2 : cEval F P2 = 0) (hP2ne : P2 ≠ ptZero)
    (hQ1 : cEval F Q1 = 0) (hQ1ne : Q1 ≠ ptZero)
    (hQ2 : cEval F Q2 = 0) (hQ2ne : Q2 ≠ ptZero)
    (hPeq : projEq P1 P2) (hQeq : projEq Q1 Q2) :
    projEq (addO F O P1 Q1) (addO F O P2 Q2) := by
  have hLF := hSmF.1
  have hSmO := hSmF.2 O hO hOne; have hSmP1 := hSmF.2 P1 hP1 hP1ne; have hSmP2 := hSmF.2 P2 hP2 hP2ne
  have hSmQ1 := hSmF.2 Q1 hQ1 hQ1ne; have hSmQ2 := hSmF.2 Q2 hQ2 hQ2ne
  have h1 := starPt_projEq_right F P1 Q1 Q2 hLF hP1 hSmP1 hQ1 hSmQ1 hQ2 hSmQ2 hQeq
  have h2 := starPt_comm F Q2 P1 hQ2 hP1
  have h3 := starPt_projEq_right F Q2 P1 P2 hLF hQ2 hSmQ2 hP1 hSmP1 hP2 hSmP2 hPeq
  have h4 := starPt_comm F P2 Q2 hP2 hQ2
  have hs1 := starPt_ne_zero F P1 Q2 hLF hP1 hSmP1 hQ2 hSmQ2
  have hs2 := starPt_ne_zero F Q2 P1 hLF hQ2 hSmQ2 hP1 hSmP1
  have hs3 := starPt_ne_zero F Q2 P2 hLF hQ2 hSmQ2 hP2 hSmP2
  have hPQ : projEq (starPt F P1 Q1) (starPt F P2 Q2) :=
    projEq_trans _ (starPt F Q2 P2) _
      (projEq_trans _ (starPt F Q2 P1) _
        (projEq_trans _ (starPt F P1 Q2) _ h1 h2 hs1) h3 hs2) h4 hs3
  unfold addO
  have h11 := starPt_on_curve F P1 Q1 hLF hP1 hQ1
  have h11ne := starPt_ne_zero F P1 Q1 hLF hP1 hSmP1 hQ1 hSmQ1
  have h22 := starPt_on_curve F P2 Q2 hLF hP2 hQ2
  have h22ne := starPt_ne_zero F P2 Q2 hLF hP2 hSmP2 hQ2 hSmQ2
  exact starPt_projEq_right F O _ _ hLF hO hSmO h11 (hSmF.2 _ h11 h11ne) h22 (hSmF.2 _ h22 h22ne) hPQ

theorem cubic10_T_translation_bootstrap_specZ (F : Cubic10 R) (O A B C T : Pt3 R)
    (hSmF : SmoothCubic F)
    (hO : cEval F O = 0) (hOne : O ≠ ptZero)
    (hA : cEval F A = 0) (hAne : A ≠ ptZero)
    (hB : cEval F B = 0) (hBne : B ≠ ptZero)
    (hC : cEval F C = 0) (hCne : C ≠ ptZero)
    (hT : cEval F T = 0) (hTne : T ≠ ptZero)
    (hCB1 : CBNonDegenerate F O T A B)
    (hCB2 : CBNonDegenerate F O (addO F O T A) B C)
    (hCB3 : CBNonDegenerate F O T (addO F O A B) C)
    (hCB4 : CBNonDegenerate F O T A (addO F O B C)) :
    projEq (addO F O (addO F O A B) C) (addO F O A (addO F O B C)) := by
  have gO := fun P Q hP hPne hQ hQne => cubic10_nonflex_pointed_group_axioms_specZ F O P Q hSmF hO hOne hP hPne hQ hQne
  let AB := addO F O A B; let BC := addO F O B C; let TA := addO F O T A
  have hAB := (gO A B hA hAne hB hBne).2.1; have hABne := (gO A B hA hAne hB hBne).1
  have hBC := (gO B C hB hBne hC hCne).2.1; have hBCne := (gO B C hB hBne hC hCne).1
  have hTA := (gO T A hT hTne hA hAne).2.1; have hTAne := (gO T A hT hTne hA hAne).1
  let AB_C := addO F O AB C; let A_BC := addO F O A BC
  have hAB_C := (gO AB C hAB hABne hC hCne).2.1; have hAB_Cne := (gO AB C hAB hABne hC hCne).1
  have hA_BC := (gO A BC hA hAne hBC hBCne).2.1; have hA_BCne := (gO A BC hA hAne hBC hBCne).1
  let TA_B := addO F O TA B; let T_AB := addO F O T AB
  have hTA_B := (gO TA B hTA hTAne hB hBne).2.1; have hTA_Bne := (gO TA B hTA hTAne hB hBne).1
  have hT_AB := (gO T AB hT hTne hAB hABne).2.1; have hT_ABne := (gO T AB hT hTne hAB hABne).1
  have ha1 : projEq TA_B T_AB := cubic10_cayley_bacharach_nonflex_associativity_specZ F O T A B hSmF hO hOne hT hTne hA hAne hB hBne hCB1
  have ha2 : projEq (addO F O TA_B C) (addO F O TA BC) := cubic10_cayley_bacharach_nonflex_associativity_specZ F O TA B C hSmF hO hOne hTA hTAne hB hBne hC hCne hCB2
  have ha3 : projEq (addO F O T_AB C) (addO F O T AB_C) := cubic10_cayley_bacharach_nonflex_associativity_specZ F O T AB C hSmF hO hOne hT hTne hAB hABne hC hCne hCB3
  have ha4 : projEq (addO F O TA BC) (addO F O T A_BC) := cubic10_cayley_bacharach_nonflex_associativity_specZ F O T A BC hSmF hO hOne hT hTne hA hAne hBC hBCne hCB4
  have hcongr : projEq (addO F O T_AB C) (addO F O TA_B C) :=
    addO_projEq_congr F O T_AB TA_B C C hSmF hO hOne hT_AB hT_ABne hTA_B hTA_Bne hC hCne hC hCne
      (projEq_symm _ _ ha1) (by unfold projEq ptCross ptZero; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩)
  have hT_eq : projEq (addO F O T AB_C) (addO F O T A_BC) := by
    have s1 := projEq_trans _ (addO F O T_AB C) (addO F O TA_B C) (projEq_symm _ _ ha3) hcongr (gO T_AB C hT_AB hT_ABne hC hCne).1
    have s2 := projEq_trans _ (addO F O TA_B C) (addO F O TA BC) s1 ha2 (gO TA_B C hTA_B hTA_Bne hC hCne).1
    exact projEq_trans _ (addO F O TA BC) _ s2 ha4 (gO TA BC hTA hTAne hBC hBCne).1
  have hCommL := (gO T AB_C hT hTne hAB_C hAB_Cne).2.2.1
  have hCommR := (gO A_BC T hA_BC hA_BCne hT hTne).2.2.1
  have hFlip : projEq (addO F O AB_C T) (addO F O A_BC T) :=
    projEq_trans _ (addO F O T A_BC) _
      (projEq_trans _ (addO F O T AB_C) _ hCommL hT_eq (gO T AB_C hT hTne hAB_C hAB_Cne).1)
      hCommR (gO T A_BC hT hTne hA_BC hA_BCne).1
  exact cubic10_unconditional_cancellation_specZ F O AB_C A_BC T hSmF hO hOne hAB_C hAB_Cne hA_BC hA_BCne hT hTne hFlip

end DomainCB

section IncidenceChecks

def char0ExactSyzygyCheck : Bool :=
  let F : Cubic10 Int := fermatCubic 1 1 (-9)
  let L1 : Pt3 Int := ⟨31, 13, -57⟩
  let L2 : Pt3 Int := ⟨1, 1, -3⟩
  let L3 : Pt3 Int := ⟨289, 400, -441⟩
  let M1 : Pt3 Int := ⟨-1, -4, 9⟩
  let M2 : Pt3 Int := ⟨709, 43, -1461⟩
  let M3 : Pt3 Int := ⟨-7, -7, 3⟩
  let syz := cubicAdd (cubicSub (cubicScale 3996 F) (cubicOfLineProd L1 L2 L3)) (cubicOfLineProd M1 M2 M3)
  let Q9 := ptCross L3 M3
  syz == cubicZero && cEval F Q9 == 0 && Q9 != ptZero

def char3Exhaustive343AssocCheck : Bool :=
  let add := f9Add; let sub := f9Sub; let mul := f9Mul
  let m3 := fun a b c => mul (mul a b) c
  let m4 := fun a b c d => mul (m3 a b c) d
  let c : Cubic10 Nat := ⟨1, 3, 1, 2, 3, 1, 2, 1, 3, 2⟩
  let evalF := fun (P : Pt3 Nat) =>
    add (add (add (add (m4 c.c300 P.x P.x P.x) (m4 c.c210 P.x P.x P.y))
                  (add (m4 c.c201 P.x P.x P.z) (m4 c.c120 P.x P.y P.y)))
             (add (add (m4 c.c111 P.x P.y P.z) (m4 c.c102 P.x P.z P.z))
                  (add (m4 c.c030 P.y P.y P.y) (m4 c.c021 P.y P.y P.z))))
        (add (m4 c.c012 P.y P.z P.z) (m4 c.c003 P.z P.z P.z))
  let w : Cubic10 Nat :=
    { c300 := sub (add (add (m3 c.c012 c.c210 c.c300) (m3 c.c021 c.c201 c.c300))
                       (add (m3 c.c102 c.c120 c.c300) (m3 c.c111 c.c201 c.c210)))
                  (add (add (m3 c.c102 c.c210 c.c210) (m3 c.c111 c.c111 c.c300)) (m3 c.c120 c.c201 c.c201))
      c210 := sub (add (m3 c.c012 c.c120 c.c300) (m3 c.c021 c.c201 c.c210))
                  (add (m3 c.c021 c.c111 c.c300) (m3 c.c030 c.c201 c.c201))
      c201 := sub (add (m3 c.c012 c.c201 c.c210) (m3 c.c021 c.c102 c.c300))
                  (add (m3 c.c003 c.c210 c.c210) (m3 c.c012 c.c111 c.c300))
      c120 := sub (add (m3 c.c021 c.c120 c.c201) (m3 c.c030 c.c102 c.c210))
                  (add (m3 c.c021 c.c021 c.c300) (m3 c.c030 c.c111 c.c201))
      c111 := sub (add (m3 c.c012 c.c120 c.c201) (m3 c.c021 c.c102 c.c210))
                  (add (add (m3 c.c003 c.c120 c.c210) (m3 c.c012 c.c021 c.c300)) (m3 c.c030 c.c102 c.c201))
      c102 := sub (add (m3 c.c003 c.c120 c.c201) (m3 c.c012 c.c102 c.c210))
                  (add (m3 c.c003 c.c111 c.c210) (m3 c.c012 c.c012 c.c300))
      c030 := sub (add (add (m3 c.c012 c.c030 c.c210) (m3 c.c021 c.c030 c.c201))
                       (add (m3 c.c021 c.c111 c.c120) (m3 c.c030 c.c102 c.c120)))
                  (add (add (m3 c.c012 c.c120 c.c120) (m3 c.c021 c.c021 c.c210)) (m3 c.c030 c.c111 c.c111))
      c021 := sub (add (m3 c.c012 c.c030 c.c201) (m3 c.c021 c.c102 c.c120))
                  (add (m3 c.c003 c.c120 c.c120) (m3 c.c030 c.c102 c.c111))
      c012 := sub (add (m3 c.c003 c.c021 c.c210) (m3 c.c012 c.c102 c.c120))
                  (add (m3 c.c003 c.c111 c.c120) (m3 c.c030 c.c102 c.c102))
      c003 := sub (add (add (m3 c.c003 c.c012 c.c210) (m3 c.c003 c.c021 c.c201))
                       (add (m3 c.c003 c.c102 c.c120) (m3 c.c012 c.c102 c.c111)))
                  (add (add (m3 c.c003 c.c111 c.c111) (m3 c.c012 c.c012 c.c201)) (m3 c.c021 c.c102 c.c102)) }
  let rS := fun (P Q : Pt3 Nat) =>
    Pt3.mk
      (add (add (mul c.c210 (add (mul P.x Q.y) (mul P.y Q.x)))
                (mul c.c201 (add (mul P.x Q.z) (mul P.z Q.x))))
           (add (add (m3 c.c120 P.y Q.y) (m3 c.c111 P.y Q.z)) (m3 c.c102 P.z Q.z)))
      (add (add (m3 c.c210 P.x Q.x) (mul c.c120 (add (mul P.x Q.y) (mul P.y Q.x))))
           (add (add (m3 c.c111 P.z Q.x) (mul c.c021 (add (mul P.y Q.z) (mul P.z Q.y))))
                (m3 c.c012 P.z Q.z)))
      (add (add (m3 c.c201 P.x Q.x) (m3 c.c111 P.x Q.y))
           (add (add (mul c.c102 (add (mul P.x Q.z) (mul P.z Q.x))) (m3 c.c021 P.y Q.y))
                (mul c.c012 (add (mul P.y Q.z) (mul P.z Q.y)))))
  let rW := fun (P Q : Pt3 Nat) =>
    Pt3.mk
      (add (add (add (m3 w.c300 P.x Q.x) (mul w.c210 (add (mul P.x Q.y) (mul P.y Q.x))))
                (add (mul w.c201 (add (mul P.x Q.z) (mul P.z Q.x))) (m3 w.c120 P.y Q.y)))
           (add (m3 w.c111 P.y Q.z) (m3 w.c102 P.z Q.z)))
      (add (add (add (m3 w.c210 P.x Q.x) (mul w.c120 (add (mul P.x Q.y) (mul P.y Q.x))))
                (add (m3 w.c111 P.z Q.x) (m3 w.c030 P.y Q.y)))
           (add (mul w.c021 (add (mul P.y Q.z) (mul P.z Q.y))) (m3 w.c012 P.z Q.z)))
      (add (add (add (m3 w.c201 P.x Q.x) (m3 w.c111 P.x Q.y))
                (add (mul w.c102 (add (mul P.x Q.z) (mul P.z Q.x))) (m3 w.c021 P.y Q.y)))
           (add (mul w.c012 (add (mul P.y Q.z) (mul P.z Q.y))) (m3 w.c003 P.z Q.z)))
  let cr := fun (u v : Pt3 Nat) =>
    Pt3.mk (sub (mul u.y v.z) (mul u.z v.y))
           (sub (mul u.z v.x) (mul u.x v.z))
           (sub (mul u.x v.y) (mul u.y v.x))
  let isZ := fun (P : Pt3 Nat) => P.x == 0 && P.y == 0 && P.z == 0
  let star := fun P Q =>
    let t2 := cr (cr P Q) (rS P Q)
    if !isZ t2 then t2 else cr (rS P Q) (rW P Q)
  let pts := ((List.range 9).flatMap fun x =>
      (List.range 9).filterMap fun y => if evalF ⟨x, y, 1⟩ == 0 then some ⟨x, y, 1⟩ else none) ++
    (((List.range 9).map (fun x => Pt3.mk x 1 0) ++ [Pt3.mk 1 0 0]).filter fun P => evalF P == 0)
  match pts.find? (fun P => !isZ (cr (star P P) P)) with
  | none => false
  | some O =>
    let addF := fun P Q => star O (star P Q)
    pts.length == 7 && pts.all fun A => pts.all fun B => pts.all fun C =>
      let L := addF (addF A B) C
      let R := addF A (addF B C)
      !isZ L && isZ (cr L R)

def char2NonFlex216AssocCheck : Bool :=
  let add := fun a b => a ^^^ b
  let mul := gf16Mul
  let m3 := fun a b c => mul (mul a b) c
  let m4 := fun a b c d => mul (m3 a b c) d
  let c : Cubic10 Nat := ⟨1, 2, 3, 5, 7, 11, 13, 6, 9, 4⟩
  let evalF := fun (P : Pt3 Nat) =>
    add (add (add (add (m4 c.c300 P.x P.x P.x) (m4 c.c210 P.x P.x P.y))
                  (add (m4 c.c201 P.x P.x P.z) (m4 c.c120 P.x P.y P.y)))
             (add (add (m4 c.c111 P.x P.y P.z) (m4 c.c102 P.x P.z P.z))
                  (add (m4 c.c030 P.y P.y P.y) (m4 c.c021 P.y P.y P.z))))
        (add (m4 c.c012 P.y P.z P.z) (m4 c.c003 P.z P.z P.z))
  let w : Cubic10 Nat :=
    { c300 := add (add (add (m3 c.c012 c.c210 c.c300) (m3 c.c021 c.c201 c.c300))
                       (add (m3 c.c102 c.c210 c.c210) (m3 c.c111 c.c111 c.c300)))
                  (add (m3 c.c111 c.c201 c.c210) (m3 c.c120 c.c201 c.c201))
      c210 := add (add (m3 c.c012 c.c120 c.c300) (m3 c.c021 c.c111 c.c300))
                  (add (add (m3 c.c021 c.c201 c.c210) (m3 c.c030 c.c102 c.c300)) (m3 c.c030 c.c201 c.c201))
      c201 := add (add (m3 c.c003 c.c120 c.c300) (m3 c.c003 c.c210 c.c210))
                  (add (add (m3 c.c012 c.c111 c.c300) (m3 c.c012 c.c201 c.c210)) (m3 c.c021 c.c102 c.c300))
      c120 := add (add (m3 c.c012 c.c030 c.c300) (m3 c.c021 c.c021 c.c300))
                  (add (add (m3 c.c021 c.c120 c.c201) (m3 c.c030 c.c102 c.c210)) (m3 c.c030 c.c111 c.c201))
      c111 := add (add (add (m3 c.c003 c.c030 c.c300) (m3 c.c003 c.c120 c.c210))
                       (add (m3 c.c012 c.c021 c.c300) (m3 c.c012 c.c120 c.c201)))
                  (add (m3 c.c021 c.c102 c.c210) (m3 c.c030 c.c102 c.c201))
      c102 := add (add (m3 c.c003 c.c021 c.c300) (m3 c.c003 c.c111 c.c210))
                  (add (add (m3 c.c003 c.c120 c.c201) (m3 c.c012 c.c012 c.c300)) (m3 c.c012 c.c102 c.c210))
      c030 := add (add (add (m3 c.c012 c.c120 c.c120) (m3 c.c021 c.c021 c.c210))
                       (add (m3 c.c021 c.c030 c.c201) (m3 c.c021 c.c111 c.c120)))
                  (add (m3 c.c030 c.c102 c.c120) (m3 c.c030 c.c111 c.c111))
      c021 := add (add (m3 c.c003 c.c030 c.c210) (m3 c.c003 c.c120 c.c120))
                  (add (add (m3 c.c012 c.c030 c.c201) (m3 c.c021 c.c102 c.c120)) (m3 c.c030 c.c102 c.c111))
      c012 := add (add (m3 c.c003 c.c021 c.c210) (m3 c.c003 c.c030 c.c201))
                  (add (add (m3 c.c003 c.c111 c.c120) (m3 c.c012 c.c102 c.c120)) (m3 c.c030 c.c102 c.c102))
      c003 := add (add (add (m3 c.c003 c.c012 c.c210) (m3 c.c003 c.c102 c.c120))
                       (add (m3 c.c003 c.c111 c.c111) (m3 c.c012 c.c012 c.c201)))
                  (add (m3 c.c012 c.c102 c.c111) (m3 c.c021 c.c102 c.c102)) }
  let rS := fun (P Q : Pt3 Nat) =>
    Pt3.mk
      (add (add (add (m3 c.c300 P.x Q.x) (mul c.c210 (add (mul P.x Q.y) (mul P.y Q.x))))
                (add (mul c.c201 (add (mul P.x Q.z) (mul P.z Q.x))) (m3 c.c120 P.y Q.y)))
           (add (m3 c.c111 P.y Q.z) (m3 c.c102 P.z Q.z)))
      (add (add (add (m3 c.c210 P.x Q.x) (mul c.c120 (add (mul P.x Q.y) (mul P.y Q.x))))
                (add (m3 c.c111 P.z Q.x) (m3 c.c030 P.y Q.y)))
           (add (mul c.c021 (add (mul P.y Q.z) (mul P.z Q.y))) (m3 c.c012 P.z Q.z)))
      (add (add (add (m3 c.c201 P.x Q.x) (m3 c.c111 P.x Q.y))
                (add (mul c.c102 (add (mul P.x Q.z) (mul P.z Q.x))) (m3 c.c021 P.y Q.y)))
           (add (mul c.c012 (add (mul P.y Q.z) (mul P.z Q.y))) (m3 c.c003 P.z Q.z)))
  let rW := fun (P Q : Pt3 Nat) =>
    Pt3.mk
      (add (add (add (m3 w.c300 P.x Q.x) (mul w.c210 (add (mul P.x Q.y) (mul P.y Q.x))))
                (add (mul w.c201 (add (mul P.x Q.z) (mul P.z Q.x))) (m3 w.c120 P.y Q.y)))
           (add (m3 w.c111 P.y Q.z) (m3 w.c102 P.z Q.z)))
      (add (add (add (m3 w.c210 P.x Q.x) (mul w.c120 (add (mul P.x Q.y) (mul P.y Q.x))))
                (add (m3 w.c111 P.z Q.x) (m3 w.c030 P.y Q.y)))
           (add (mul w.c021 (add (mul P.y Q.z) (mul P.z Q.y))) (m3 w.c012 P.z Q.z)))
      (add (add (add (m3 w.c201 P.x Q.x) (m3 w.c111 P.x Q.y))
                (add (mul w.c102 (add (mul P.x Q.z) (mul P.z Q.x))) (m3 w.c021 P.y Q.y)))
           (add (mul w.c012 (add (mul P.y Q.z) (mul P.z Q.y))) (m3 w.c003 P.z Q.z)))
  let cr := fun (u v : Pt3 Nat) =>
    Pt3.mk (add (mul u.y v.z) (mul u.z v.y))
           (add (mul u.z v.x) (mul u.x v.z))
           (add (mul u.x v.y) (mul u.y v.x))
  let isZ := fun (P : Pt3 Nat) => P.x == 0 && P.y == 0 && P.z == 0
  let star := fun P Q =>
    let t2 := cr (cr P Q) (rS P Q)
    if !isZ t2 then t2 else cr (rS P Q) (rW P Q)
  let pts := ((List.range 16).flatMap fun x =>
      (List.range 16).filterMap fun y => if evalF ⟨x, y, 1⟩ == 0 then some ⟨x, y, 1⟩ else none).take 6
  match pts.find? (fun P => !isZ (cr (star P P) P)) with
  | none => false
  | some O =>
    let addF := fun P Q => star O (star P Q)
    pts.length == 6 && pts.all fun A => pts.all fun B => pts.all fun C =>
      let L := addF (addF A B) C
      let R := addF A (addF B C)
      !isZ L && isZ (cr L R)

def char17NonFlex216AssocCheck : Bool :=
  let p : Int := 17
  let m := fun (a : Int) => a % p
  let redPt := fun (P : Pt3 Int) => Pt3.mk (m P.x) (m P.y) (m P.z)
  let c : Cubic10 Int := ⟨1, 2, 3, 5, 7, 11, 13, 4, 6, 1⟩
  let isZ := fun (P : Pt3 Int) => P.x == 0 && P.y == 0 && P.z == 0
  let star := fun P Q =>
    let t2 := redPt (theta2 c P Q)
    if !isZ t2 then t2 else redPt (theta1 c P Q)
  let pts := ((List.range 17).flatMap fun x =>
      (List.range 17).filterMap fun y =>
        let P : Pt3 Int := ⟨Int.ofNat x, Int.ofNat y, 1⟩
        if m (cEval c P) == 0 then some P else none).take 6
  let O : Pt3 Int := ⟨4, 9, 1⟩
  let addF := fun P Q => star O (star P Q)
  pts.length == 6 && !isZ (redPt (ptCross (star O O) O)) &&
    pts.all fun A => pts.all fun B => pts.all fun C =>
      let L := addF (addF A B) C
      let R := addF A (addF B C)
      !isZ L && isZ (redPt (ptCross L R))

theorem finite_incidence_checks :
    char0ExactSyzygyCheck = true ∧
    char3Exhaustive343AssocCheck = true ∧
    char2NonFlex216AssocCheck = true ∧
    char17NonFlex216AssocCheck = true := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end IncidenceChecks

end ThirdIntersection.CayleyBacharachSpecZ
