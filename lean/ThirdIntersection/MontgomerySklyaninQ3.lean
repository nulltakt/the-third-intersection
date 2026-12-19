namespace ThirdIntersection.MontgomeryQ3

structure Pt3 where
  x : Int
  y : Int
  z : Int
  deriving Repr, DecidableEq

def ptCross (u v : Pt3) : Pt3 :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

/-- Projective Montgomery cubic: E_{A,B}(P) = B*y^2*z - (x^3 + A*x^2*z + x*z^2). -/
def montE (A B : Int) (P : Pt3) : Int :=
  B * P.y * P.y * P.z - (P.x * P.x * P.x + A * P.x * P.x * P.z + P.x * P.z * P.z)

def montT0 : Pt3 := ⟨0, 0, 1⟩

def montS (A B : Int) (P Q : Pt3) : Pt3 :=
  ⟨-A * P.x * Q.x - B * P.y * Q.y - (P.x * Q.z + P.z * Q.x),
   B * (P.x * Q.y + P.y * Q.x),
   P.z * Q.z - P.x * Q.x⟩

def montW (A B : Int) (P Q : Pt3) : Pt3 :=
  ⟨3 * P.x * Q.x + P.z * Q.z + A * (P.x * Q.z + P.z * Q.x),
   B * (P.y * Q.z + P.z * Q.y),
   A * P.x * Q.x - B * P.y * Q.y + (P.x * Q.z + P.z * Q.x)⟩

def montAdd (A B : Int) (P Q : Pt3) : Pt3 :=
  ptCross (montS A B P Q) (montW A B P Q)

theorem montgomery_2torsion_translation_and_exceptional_locus (A B : Int) (P : Pt3)
    (hP : montE A B P = 0) :
    montE A B montT0 = 0 ∧
    montAdd A B P montT0 = ⟨-B * P.y * P.z, P.x * P.x + A * P.x * P.z + P.z * P.z, -B * P.x * P.y⟩ ∧
    montS A B P (montAdd A B P montT0) = ⟨0, 0, 0⟩ ∧
    montAdd A B P (montAdd A B P montT0) = ⟨0, 0, 0⟩ := by
  have hT : montE A B montT0 = 0 := by unfold montE montT0; grind
  have hPT : montAdd A B P montT0 = ⟨-B * P.y * P.z, P.x * P.x + A * P.x * P.z + P.z * P.z, -B * P.x * P.y⟩ := by
    unfold montAdd montS montW montT0 ptCross
    simp only [Pt3.mk.injEq]
    exact ⟨by grind, by grind, by grind⟩
  have hS : montS A B P (montAdd A B P montT0) = ⟨0, 0, 0⟩ := by
    rw [hPT]
    unfold montE at hP
    have eP : P.x * P.x * P.x = B * P.y * P.y * P.z - A * P.x * P.x * P.z - P.x * P.z * P.z := by omega
    clear hP hT hPT
    unfold montS
    simp only [Pt3.mk.injEq]
    exact ⟨by grind, by grind, by grind⟩
  refine ⟨hT, hPT, hS, ?_⟩
  change ptCross (montS A B P (montAdd A B P montT0)) (montW A B P (montAdd A B P montT0)) = ⟨0, 0, 0⟩
  rw [hS]; unfold ptCross; simp

end ThirdIntersection.MontgomeryQ3
