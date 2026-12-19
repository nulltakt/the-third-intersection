import ThirdIntersection.GeneralCubicSklyaninSpecZ

namespace ThirdIntersection
open ThirdIntersection.UniversalSpecZ ThirdIntersection.GeneralCubicSpecZ

theorem hesse_moore_rows {R : Type} [Lean.Grind.CommRing R] (d : R) (P Q : Pt3 R) :
    let U : Pt3 R := ⟨Q.x * P.x, Q.y * P.y, Q.z * P.z⟩
    let V : Pt3 R := ⟨Q.y * P.z, Q.z * P.x, Q.x * P.y⟩
    let Z : Pt3 R := ⟨Q.z * P.y, Q.x * P.z, Q.y * P.x⟩
    ptCross P Q = ptSub Z V ∧
    cRowS (hesseCubic d) P Q = ptAdd (ptScale 3 U) (ptScale d Z) ∧
    cRowW (hesseCubic d) P Q = ptSub (ptScale 9 Z) (ptScale (d^2) U) ∧
    ptDot (⟨0,-1,1⟩ : Pt3 R) (ptCross ⟨3,0,d⟩ ⟨-d^2,0,9⟩) = 27 + d^3 := by
  simp [ptCross, ptSub, cRowS, cRowW, ptScale, ptAdd, ptDot, hesseCubic, wCoeffs]
  grind

end ThirdIntersection
