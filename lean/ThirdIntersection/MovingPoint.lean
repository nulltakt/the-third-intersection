import ThirdIntersection.ChebyshevPrimorialAndFullModP2Range

namespace ThirdIntersection.MovingPoint
open ThirdIntersection.LargePrimeGeometricSieve ThirdIntersection.Genus3ModP2NodeTail
open ThirdIntersection.ChebyshevModP2

structure Mark where
  s : Int
  t : Int
  u : Int
  v : Int
  w : Int

def readings (h : Int) (m : Mark) (xs : List Int) : Nat → Int :=
  let x := fun i => h + xs.getD i 0
  let A : Sym4 Int := ⟨x 6, x 7, x 8, x 3, x 9, x 10, x 2, x 11, x 1, x 0⟩
  let B : Sym4 Int := ⟨x 12, x 13, x 14, x 15, x 16, x 17, x 18, x 19, x 20, x 5⟩
  let C : Sym4 Int := ⟨x 21, x 22, x 23, x 24, x 25, x 26, x 27, x 28, x 29, x 4⟩
  let N := netCombo A B C 1 m.s m.t
  fun i => match i with
  | 0 => sym4Quad N m.u m.v m.w 1
  | 1 => N.a02 * m.u + N.a12 * m.v + N.a22 * m.w + N.a23
  | 2 => N.a01 * m.u + N.a11 * m.v + N.a12 * m.w + N.a13
  | 3 => N.a00 * m.u + N.a01 * m.v + N.a02 * m.w + N.a03
  | 4 => sym4Quad C m.u m.v m.w 1
  | _ => sym4Quad B m.u m.v m.w 1

def incident (p : Nat) (h : Int) (m : Mark) (xs : List Int) : Bool :=
  let r := readings h m xs
  decide ((p : Int) ∣ r 5) && decide ((p : Int) ∣ r 4) &&
    decide ((p : Int) ∣ r 3) && decide ((p : Int) ∣ r 2) &&
    decide ((p : Int) ∣ r 1) && decide ((p : Int) ^ 2 ∣ r 0)

def target (h : Int) (m : Mark) (i : Nat) (rest : List Int) : Int :=
  -readings h m (List.replicate (i + 1) 0 ++ rest) i

theorem unit_pivots (h : Int) (m : Mark) (a k j i c b : Int) (r : List Int) :
    let y := readings h m (a :: k :: j :: i :: c :: b :: r)
    let t := target h m
    y 5 = b - t 5 r ∧ y 4 = c - t 4 (b :: r) ∧
    y 3 = i - t 3 (c :: b :: r) ∧ y 2 = j - t 2 (i :: c :: b :: r) ∧
    y 1 = k - t 1 (j :: i :: c :: b :: r) ∧ y 0 = a - t 0 (k :: j :: i :: c :: b :: r) := by
  simp [target, readings, sym4Quad, netCombo, List.replicate_succ]
  grind

theorem one_mark_bound (h : Int) (m : Mark) (p L : Nat) (hp : 1 ≤ p) :
    ((boxPoints 30 L).filter (incident p h m)).length ≤
      L ^ 24 * (L / p + 1) ^ 5 * (L / p ^ 2 + 1) := by
  let t := target h m
  refine Nat.le_trans (Nat.le_of_eq (congrArg List.length (List.filter_congr ?_)))
    (six_pivot_sublattice_box_bound L p hp (t 5) (t 4) (t 3) (t 2) (t 1) (t 0))
  intro xs hx
  have len : ∀ n (ys : List Int), ys ∈ boxPoints n L → ys.length = n := by
    intro n
    induction n with
    | zero => simp [boxPoints]
    | succ n ih =>
      intro ys hy
      obtain ⟨_, _, tail, hm, rfl⟩ := (by simpa [boxPoints] using hy :
        ∃ x < L, ∃ tail ∈ boxPoints n L, (x : Int) :: tail = ys)
      simp [ih tail hm]
  have hlen := len 30 xs hx
  rcases xs with _ | ⟨a, _ | ⟨k, _ | ⟨j, _ | ⟨i, _ | ⟨c, _ | ⟨b, r⟩⟩⟩⟩⟩⟩ <;> try simp at hlen
  obtain ⟨h5, h4, h3, h2, h1, h0⟩ := unit_pivots h m a k j i c b r
  simp only [incident, h5, h4, h3, h2, h1, h0, Bool.true_and, Int.natCast_pow, t]

def charts (p : Nat) : Nat → List (List Int)
  | 0 => [[]]
  | d + 1 => boxPoints (d + 1) p ++ charts p d

/-- Chart coordinates require the corresponding permutation of the net entries. -/
def mark (x y : List Int) : Mark :=
  ⟨x.getD 0 0, x.getD 1 0, y.getD 0 0, y.getD 1 0, y.getD 2 0⟩

def markedCount (h : Int) (L p : Nat) : Nat :=
  ((charts p 2).map fun x => ((charts p 3).map fun y =>
    ((boxPoints 30 L).filter (incident p h (mark x y))).length).sum).sum

private theorem sum_bound {α : Type} (xs : List α) (f : α → Nat) (n : Nat)
    (hf : ∀ x, f x ≤ n) : (xs.map f).sum ≤ xs.length * n := by
  simpa only [List.map_const', List.sum_replicate_nat] using
    sum_map_le_sum_map xs f (fun _ => n) (fun x _ => hf x)

theorem all_marks_bound (h : Int) (L p : Nat) (hp : 1 ≤ p) :
    markedCount h L p ≤
    (p^2 + p + 1) * (p^3 + p^2 + p + 1) * (L^24 * (L / p + 1)^5 * (L / p^2 + 1)) := by
  rw [Nat.mul_assoc]
  have h2 : (charts p 2).length = p^2 + p + 1 := by
    simp [charts, boxPoints_length, Nat.add_assoc]
  have h3 : (charts p 3).length = p^3 + p^2 + p + 1 := by
    simp [charts, boxPoints_length, Nat.add_assoc]
  rw [← h2, ← h3]
  apply sum_bound
  intro x
  apply sum_bound
  exact fun y => one_mark_bound h (mark x y) p L hp

theorem moving_point_sieve (h : Int) (M L : Nat) (hm : 1 ≤ M) (hl : 4 ≤ L) (hml : M ≤ L) :
    M * Nat.log2 L * (((List.range (L+1)).filter
      (fun p => decide (M < p) && isPrimeB p)).map (markedCount h L)).sum ≤
    (256 * Nat.log2 L + 1024 * M) * L^30 :=
  modp2_node_full_unconditional_tail_up_to_L M L (markedCount h L) hm hl hml
    (fun p lo _ _ => all_marks_bound h L p (by omega))

theorem past_box (h : Int) (L T : Nat) (hl : 1 ≤ L) (ht : 2 ≤ T) :
    (((primesUpTo T).filter (fun p => decide (L < p))).map (markedCount h L)).sum *
      Nat.log2 T ≤ 32 * T^6 * L^24 := by
  let ps := (primesUpTo T).filter (fun p => decide (L < p))
  have one : ∀ p ∈ ps, markedCount h L p ≤ 4 * T^5 * L^24 := by
    intro p hp
    obtain ⟨le, lt, _⟩ := (by simpa [ps, primesUpTo] using hp :
      p < T + 1 ∧ L < p ∧ 0 < p ∧ isPrimeB p = true)
    have hsq : L < p^2 := Nat.lt_of_lt_of_le lt (by
      rw [Nat.pow_two]
      exact Nat.le_mul_of_pos_right _ (by omega))
    have hb := all_marks_bound h L p (by omega)
    simp only [Nat.div_eq_of_lt lt, Nat.div_eq_of_lt hsq, Nat.zero_add, Nat.one_pow,
      Nat.mul_one] at hb
    exact Nat.le_trans hb (Nat.mul_le_mul_right _
      (Nat.le_trans (projective_node_pair_count_le p (by omega))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 5))))
  have bound := sum_map_le_sum_map ps _ _ one
  rw [List.map_const', List.sum_replicate_nat] at bound
  have pc := Nat.le_trans (Nat.mul_le_mul_right (Nat.log2 T)
    (show ps.length ≤ (primesUpTo T).length from List.length_filter_le _ _))
    (chebyshev_pi_upper_bound T ht)
  calc
    _ ≤ ps.length * (4 * T^5 * L^24) * Nat.log2 T := Nat.mul_le_mul_right _ bound
    _ = ps.length * Nat.log2 T * (4 * T^5 * L^24) := by grind
    _ ≤ 8 * T * (4 * T^5 * L^24) := Nat.mul_le_mul_right _ pc
    _ = _ := by rw [show T^6 = T^5 * T from Nat.pow_succ T 5]; grind

end ThirdIntersection.MovingPoint
