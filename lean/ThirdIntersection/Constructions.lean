import ThirdIntersection.CayleyBacharachSpecZ

namespace ThirdIntersection
open Lean.Grind
variable {R : Type} [CommRing R]

def symmetricBlock (p u h q v j l m n r : R) : Prop :=
  l*j*u - m*j*p + n*h*v - r*v = 0 ∧
  m*h - m*j - r*p*v + r*q*u = 0 ∧
  -l*h*v + m*h*q - n*j*u + r*u = 0 ∧
  l*q - m*v + n*p - r*j*p = 0 ∧
  l*(1-h*j) = n*(u*v-p*q) ∧
  l*p - m*u + n*q - r*h*q = 0

theorem edwards_solves_block (k p u q v : R)
    (hp : p^2 + u^2 = 1 + (k*p*u)^2) (hq : q^2 + v^2 = 1 + (k*q*v)^2) :
    let h := k*p*u
    let j := k*q*v
    let A := p*v + q*u
    let B := u*v - p*q
    let C := 1-h*j
    let D := 1+h*j
    symmetricBlock p u h q v j (B*D) (A*C) (C*D) (k*A*B) := by
  dsimp only [symmetricBlock]
  exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

theorem recover_middle_weights (p u h q v j l m n r : R)
    (hs : symmetricBlock p u h q v j l m n r) :
    let C := 1-h*j
    let B := u*v-p*q
    let K := j*p
    let J := v^2-K^2
    let L := B*j*u+C*h*v
    let M := B*q+C*p
    C*l = B*n ∧ C*J*m = n*(v*M-K*L) ∧ C*J*r = n*(v*L-K*M) := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hs
  clear h13 h14 h34
  dsimp only
  exact ⟨by grind, by grind, by grind⟩

theorem triangle_doubling (x y n : R) (h : y^2 = x^3 - n^2*x) :
    let a := x^2-n^2
    let b := 2*n*x
    let c := x^2+n^2
    let t := 3*x^2-n^2
    a^2 + b^2 = c^2 ∧ a*b = 2*n*y^2 ∧
    t^2 - 8*x*y^2 = c^2 ∧
    t*(4*x*y^2-c^2) - 8*y^4 = c*(a^2-b^2) := by
  dsimp only
  exact ⟨by grind, by grind, by grind, by grind⟩

variable {G : Type} [IntModule G]

theorem residual_sum (d₀ d₁ d₂ d₃ e l : G)
    (first : d₁ + d₂ + e = l + d₀) (second : d₃ + e = l) :
    d₃ - d₀ = (d₁ - d₀) + (d₂ - d₀) := by grind

theorem tangent_cover (p q r s h : G)
    (hp : p + p + r = h) (hq : q + q + s = h) :
    (p - r) - (q - s) = (p - q) + (p - q) + (p - q) := by grind

theorem covering_difference (n : Int) (a b h : G) :
    (n • a - h) - (n • b - h) = n • (a - b) := by
  rw [IntModule.zsmul_sub]
  grind

open ThirdIntersection.UniversalSpecZ ThirdIntersection.GeneralCubicSpecZ ThirdIntersection.CayleyBacharachSpecZ

variable {R : Type} [CRing R] [IsDomain R] {F : Cubic10 R} {O A B C : Pt3 R}

def OnCubic (F : Cubic10 R) (P : Pt3 R) : Prop := cEval F P = 0 ∧ P ≠ ptZero

theorem not_cb_at_origin (hF : LineFree F) (hO : cEval F O = 0) (hB : cEval F B = 0)
    (X : Pt3 R) : ¬ CBNonDegenerate F O X B O := by
  have hz := (starLine_dots F O _ hF hO (starPt_on_curve F B O hF hB hO)).1
  simp only [CBNonDegenerate, hz, ne_eq, not_true_eq_false, and_false, false_and, not_false_eq_true]

private theorem same_point {P Q T : Pt3 R} (hT : T ≠ ptZero)
    (hP : projEq P T) (hQ : projEq Q T) : projEq P Q := by
  have cancel (a : R) (ha : a ≠ 0) (z : R) (hz : a*z = 0) : z = 0 :=
    (IsDomain.mul_eq_zero a z hz).resolve_left ha
  have nz : T.x ≠ 0 ∨ T.y ≠ 0 ∨ T.z ≠ 0 := by
    cases T
    unfold ptZero at hT
    grind
  unfold projEq ptCross ptZero at hP hQ ⊢
  simp only [Pt3.mk.injEq] at hP hQ ⊢
  rcases nz with hn | hn | hn <;>
    refine ⟨cancel _ hn _ ?_, cancel _ hn _ ?_, cancel _ hn _ ?_⟩ <;> grind only

theorem addO_assoc_at_origin (hF : SmoothCubic F) (hO : OnCubic F O)
    (hA : OnCubic F A) (hB : OnCubic F B) :
    projEq (addO F O (addO F O A B) O) (addO F O A (addO F O B O)) := by
  have law := cubic10_nonflex_pointed_group_axioms_specZ F O
  have ab := law A B hF hO.1 hO.2 hA.1 hA.2 hB.1 hB.2
  have bo := law B O hF hO.1 hO.2 hB.1 hB.2 hO.1 hO.2
  have left := law (addO F O A B) O hF hO.1 hO.2 ab.2.1 ab.1 hO.1 hO.2
  have hAA : projEq A A := by
    simp only [projEq, ptCross, ptZero, Pt3.mk.injEq]
    exact ⟨by grind only, by grind only, by grind only⟩
  exact same_point ab.1 left.2.2.2.1 (addO_projEq_congr F O A A _ B hF hO.1 hO.2
    hA.1 hA.2 hA.1 hA.2 bo.2.1 bo.1 hB.1 hB.2 hAA bo.2.2.2.1)

theorem addO_assoc_of_line_class {G : Type} [Lean.Grind.IntModule G]
    (hF : SmoothCubic F) (cl : Pt3 R → G) (H : G)
    (line : ∀ P Q, OnCubic F P → OnCubic F Q → cl P + cl Q + cl (starPt F P Q) = H)
    (unique : ∀ P Q, OnCubic F P → OnCubic F Q → cl P = cl Q → projEq P Q)
    (hO : OnCubic F O) (hA : OnCubic F A) (hB : OnCubic F B) (hC : OnCubic F C) :
    projEq (addO F O (addO F O A B) C) (addO F O A (addO F O B C)) := by
  have cut {P Q : Pt3 R} (hp : OnCubic F P) (hq : OnCubic F Q) :
      OnCubic F (starPt F P Q) :=
    ⟨starPt_on_curve F P Q hF.1 hp.1 hq.1,
     starPt_ne_zero F P Q hF.1 hp.1 (hF.2 _ hp.1 hp.2) hq.1 (hF.2 _ hq.1 hq.2)⟩
  have sum {P Q : Pt3 R} (hp : OnCubic F P) (hq : OnCubic F Q) :
      OnCubic F (addO F O P Q) ∧
      cl (addO F O P Q) - cl O = (cl P - cl O) + (cl Q - cl O) := by
    have first := line P Q hp hq
    have second := line O _ hO (cut hp hq)
    exact ⟨cut hO (cut hp hq), residual_sum _ _ _ _ (cl (starPt F P Q)) (H - cl O)
      (by grind) (by unfold addO; grind)⟩
  obtain ⟨hab, ab⟩ := sum hA hB
  obtain ⟨hbc, bc⟩ := sum hB hC
  obtain ⟨hl, left⟩ := sum hab hC
  obtain ⟨hr, right⟩ := sum hA hbc
  exact unique _ _ hl hr (by grind)

theorem kernel_operations {A : Type} [IntModule A] (r d : A → A → A)
    (line : ∀ x y, x + y + r x y = 0) (difference : ∀ x y, d x y + y = x)
    (x y : A) :
    r 0 x = -x ∧ r 0 (r x y) = x + y ∧ d x (r x x) = x + x + x := by
  have := line 0 x
  have := line x y
  have := line 0 (r x y)
  have := line x x
  have := difference x (r x x)
  clear line difference
  grind

theorem residual_maps {A B : Type} [IntModule A] [IntModule B] (f : A → B) :
    (∀ x y, f (-(x+y)) = -(f x + f y)) ↔
      f 0 + f 0 + f 0 = 0 ∧
      (∀ x y, f (x+y) - f 0 = (f x - f 0) + (f y - f 0)) := by
  constructor
  · intro h
    have h0 := h 0 0
    rw [show -(0 + 0 : A) = 0 by grind] at h0
    refine ⟨by grind, ?_⟩
    intro x y
    have h1 := h 0 (-(x+y))
    rw [show -(0 + -(x+y)) = x+y by grind, h x y] at h1
    rw [h1]
    clear h h0 h1
    grind
  · rintro ⟨h0,h⟩ x y
    have h1 := h (x+y) (-(x+y))
    rw [show x+y + -(x+y) = 0 by grind] at h1
    have h2 := h x y
    clear h
    calc
      _ = ((f (x+y)-f 0) + (f (-(x+y))-f 0)) - (f (x+y)-f 0) + f 0 := by grind
      _ = (f 0 + f 0 + f 0) - (f x + f y) := by rw [← h1, h2]; grind
      _ = _ := by rw [h0]; grind

theorem residual_cover (n : Int) (d r h : G) :
    (n - 1) • d + r = h ↔ d - r = n • d - h := by
  rw [IntModule.sub_zsmul, IntModule.one_zsmul]
  grind

end ThirdIntersection
