import ThirdIntersection.EllipticTensorGeometry

namespace ThirdIntersection.HesseSymmetries

open ThirdIntersection.TensorCurves

def hesseAdd (P Q : Pt3) : Pt3 :=
  ⟨P.y * P.y * Q.x * Q.z - P.x * P.z * Q.y * Q.y,
   P.x * P.x * Q.y * Q.z - P.y * P.z * Q.x * Q.x,
   P.z * P.z * Q.x * Q.y - P.x * P.y * Q.z * Q.z⟩

/-- Weyl-Heisenberg 3x3 shift S and clock T_w matrices on Pt3. -/
def weylS (P : Pt3) : Pt3 := ⟨P.y, P.z, P.x⟩
def weylT (w : Int) (P : Pt3) : Pt3 := ⟨P.x, w * P.y, w * w * P.z⟩

theorem weyl_heisenberg_weil_pairing_e3 (d w : Int) (P : Pt3) :
    hesseCubic d (weylS P).x (weylS P).y (weylS P).z = hesseCubic d P.x P.y P.z ∧
    hesseCubic d (weylT w P).x (weylT w P).y (weylT w P).z - hesseCubic d P.x P.y P.z =
      (w * w * w - 1) * (P.y * P.y * P.y + (w * w * w + 1) * P.z * P.z * P.z + 6 * d * P.x * P.y * P.z) ∧
    ptSub (weylS (weylT w P)) (ptScale w (weylT w (weylS P))) = ⟨0, 0, (1 - w * w * w) * P.x⟩ := by
  unfold hesseCubic weylS weylT ptSub ptScale
  cases P
  refine ⟨by grind, by grind, ?_⟩
  simp only [Pt3.mk.injEq]
  exact ⟨by grind, by grind, by grind⟩

end ThirdIntersection.HesseSymmetries
