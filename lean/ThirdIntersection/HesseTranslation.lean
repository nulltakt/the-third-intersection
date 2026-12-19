import ThirdIntersection.HesseSymmetries

namespace ThirdIntersection.TensorAssociativity

open ThirdIntersection.TensorCurves
open ThirdIntersection.HesseSymmetries

def ptCross (u v : Pt3) : Pt3 :=
  ⟨u.y * v.z - u.z * v.y,
   u.z * v.x - u.x * v.z,
   u.x * v.y - u.y * v.x⟩

theorem weyl_heisenberg_shift_is_exact_3torsion_translation (P Q : Pt3) :
    hesseAdd P ⟨1, 0, -1⟩ = ptScale (-P.y) (weylS P) ∧
    hesseAdd P ⟨0, 1, -1⟩ = ptScale (-P.x) (weylS (weylS P)) ∧
    hesseAdd (weylS P) (weylS Q) = weylS (weylS (hesseAdd P Q)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold hesseAdd ptScale weylS; cases P; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  · unfold hesseAdd ptScale weylS; cases P; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩
  · unfold hesseAdd weylS; cases P; cases Q; simp only [Pt3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩

end ThirdIntersection.TensorAssociativity
