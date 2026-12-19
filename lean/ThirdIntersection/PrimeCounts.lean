namespace ThirdIntersection.PrimeCounts

def moment (r : Nat) (l : List (Nat × Nat)) : Nat :=
  (l.map fun z => z.2 * z.1 ^ r).sum

def extend (a b : Nat) (l : List (Nat × Nat)) : List (Nat × Nat) :=
  l.flatMap fun (n,c) => [(n,a*c),(n+1,b*c)]

theorem prime_step (a b : Nat) (l : List (Nat × Nat)) :
    let W := moment 0 l
    let U := moment 1 l
    let V := moment 2 l
    let t := extend a b l
    moment 0 t = (a+b)*W ∧ moment 1 t = (a+b)*U+b*W ∧
    moment 2 t = (a+b)*V+b*(2*U+W) := by
  induction l with
  | nil => simp [extend,moment]
  | cons z l ih =>
    simp [extend,moment,List.flatMap_cons] at ih ⊢
    grind

theorem event_discrepancy {α : Type} [DecidableEq α] (l : List (α × α)) (f : α → Bool) :
    (l.filter fun z => f z.1).length ≤
      (l.filter fun z => f z.2).length + (l.filter fun z => !decide (z.1 = z.2)).length := by
  induction l with
  | nil => simp
  | cons z l ih =>
    obtain ⟨x,y⟩ := z
    by_cases h : x = y
    · subst y
      cases hy : f x <;> simp [hy] <;> omega
    · cases hx : f x <;> cases hy : f y <;> simp [h,hx,hy] <;> omega

theorem large_values (l : List Nat) (k r : Nat) :
    (l.filter fun n => decide (k ≤ n)).length * k^r ≤ (l.map fun n => n^r).sum := by
  induction l with
  | nil => simp
  | cons n l ih =>
    by_cases h : k ≤ n
    · simp [h,Nat.add_mul]
      have := Nat.pow_le_pow_left h r
      omega
    · simp [h]; omega

end ThirdIntersection.PrimeCounts
