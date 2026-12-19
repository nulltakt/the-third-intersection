import ThirdIntersection.HesseTranslation

namespace ThirdIntersection.WeierstrassTensor

open ThirdIntersection.TensorCurves
open ThirdIntersection.HesseSymmetries
open ThirdIntersection.TensorAssociativity

/-- Symmetric 3x3x3 tensor contraction W_{a,b}(P, Q): polarized Weierstrass cubic (with y3 -> -y3). -/
def wPolVec (a b : Int) (P Q : Pt3) : Pt3 :=
  ⟨-3 * P.x * Q.x - a * P.z * Q.z,
   -(P.y * Q.z + Q.y * P.z),
   P.y * Q.y - a * (P.x * Q.z + Q.x * P.z) - 3 * b * P.z * Q.z⟩

def wSklVec (a b : Int) (P Q : Pt3) : Pt3 :=
  ⟨P.y * Q.y + a * (P.x * Q.z + Q.x * P.z) + 3 * b * P.z * Q.z,
   -(P.x * Q.y + Q.x * P.y),
   a * P.x * Q.x + 3 * b * (P.x * Q.z + Q.x * P.z) - a * a * P.z * Q.z⟩

def wAdd (a b : Int) (P Q : Pt3) : Pt3 :=
  ptCross (wSklVec a b P Q) (wPolVec a b P Q)

/-- GLV / CM cube-root endomorphism phi_beta(x, y, z) = (beta * x, y, z). -/
def phiBeta (beta : Int) (P : Pt3) : Pt3 := ⟨beta * P.x, P.y, P.z⟩

theorem weierstrass_cm_endomorphism_homomorphism (b beta : Int) (P Q : Pt3) :
    ptSub (wAdd 0 b (phiBeta beta P) (phiBeta beta Q)) (phiBeta beta (wAdd 0 b P Q)) =
      ⟨0,
       -9 * b * P.x * Q.x * (P.x * Q.z + Q.x * P.z) * (beta * beta * beta - 1),
       -3 * P.x * Q.x * (P.x * Q.y + Q.x * P.y) * (beta * beta * beta - 1)⟩ := by
  unfold ptSub wAdd ptCross wSklVec wPolVec phiBeta
  cases P; cases Q
  simp only [Pt3.mk.injEq]
  exact ⟨by grind, by grind, by grind⟩

end ThirdIntersection.WeierstrassTensor
