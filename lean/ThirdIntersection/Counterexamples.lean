namespace ThirdIntersection.Counterexamples

structure Vec3 where
  x : Int
  y : Int
  z : Int

def dot3 (u v : Vec3) : Int := u.x * v.x + u.y * v.y + u.z * v.z
def cross3 (u v : Vec3) : Vec3 :=
  { x := u.y * v.z - u.z * v.y
    y := u.z * v.x - u.x * v.z
    z := u.x * v.y - u.y * v.x }

def diff (u v : Vec3) : Vec3 := ⟨u.x-v.x, u.y-v.y, u.z-v.z⟩
def scale (a : Int) (v : Vec3) : Vec3 := ⟨a*v.x, a*v.y, a*v.z⟩

theorem cross_associator (u v w : Vec3) :
    diff (cross3 (cross3 u v) w) (cross3 u (cross3 v w)) =
      diff (scale (dot3 u v) w) (scale (dot3 v w) u) ∧
    ∃ a b c : Vec3, cross3 (cross3 a b) c ≠ cross3 a (cross3 b c) := by
  constructor
  · simp only [diff, scale, cross3, dot3, Vec3.mk.injEq]
    exact ⟨by grind, by grind, by grind⟩
  · exact ⟨⟨1,0,0⟩, ⟨1,0,0⟩, ⟨0,1,0⟩, by simp [cross3]⟩

structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int

def mat2Id : Mat2 := { a := 1, b := 0, c := 0, d := 1 }
def mat2Det (m : Mat2) : Int := m.a * m.d - m.b * m.c
def mat2Add (m n : Mat2) : Mat2 := { a := m.a + n.a, b := m.b + n.b, c := m.c + n.c, d := m.d + n.d }

theorem det_polar (m n : Mat2) :
    mat2Det (mat2Add m n) - mat2Det m - mat2Det n =
      m.a*n.d + m.d*n.a - m.b*n.c - m.c*n.b ∧
    ∃ a b : Mat2, mat2Det (mat2Add a b) ≠ mat2Det a + mat2Det b := by
  constructor
  · unfold mat2Det mat2Add
    grind
  · exact ⟨mat2Id, mat2Id, by simp [mat2Det, mat2Add, mat2Id]⟩

theorem late_residue (p : Int → Int) (hp : ∀ j, 0 ≤ j → j < p j) (x M : Int) :
    ∃ j m : Int, M < p j ∧ 0 ≤ m ∧ m^2 ≤ j ∧ j < (m+1)^2 ∧
      (p j)^2 ∣ x - (j - m^2 - m) := by
  let m := max (max x (-x)) (M+1)
  have h : 0 ≤ m ∧ -m ≤ x ∧ x ≤ m ∧ M < m := by unfold m; omega
  have hsq : m ≤ m^2 := by
    by_cases h0 : m = 0
    · simp [h0]
    · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ m by omega) h.1
      simpa [Int.pow_succ] using this
  let j := m^2 + m + x
  have hj := hp j (by unfold j; omega)
  have he : (m+1)^2 = m^2 + 2*m + 1 := by grind
  refine ⟨j, m, ?_, h.1, ?_, ?_, 0, ?_⟩ <;> unfold j at * <;> omega

end ThirdIntersection.Counterexamples
