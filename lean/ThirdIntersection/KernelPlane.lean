import ThirdIntersection.Genus3ModP2Rank2LocusLinearSublatticeTail
import ThirdIntersection.MovingPoint

namespace ThirdIntersection.KernelPlane

open ThirdIntersection.LargePrimeGeometricSieve ThirdIntersection.Genus3ModP2NodeTail
open ThirdIntersection.Genus3ModP2Rank2Tail ThirdIntersection.ChebyshevModP2

structure Block where
  x : Int
  y : Int
  z : Int

def dot (u b : Block) := u.x * b.x + u.y * b.y + u.z * b.z

def Primitive (p : Int) (u : Block) : Prop :=
  ¬ p ∣ u.x ∨ ¬ p ∣ u.y ∨ ¬ p ∣ u.z

private theorem parallel (p : Int) (b c : Block) (hb : Primitive p b)
    (hxy : p ∣ b.x * c.y - b.y * c.x) (hyz : p ∣ b.y * c.z - b.z * c.y) :
    ∃ u, Primitive p u ∧ p ∣ dot u b ∧ p ∣ dot u c := by
  by_cases h : p ∣ b.x
  · refine ⟨⟨0, -b.z, b.y⟩, ?_, ?_, ?_⟩
    · simp [Primitive] at hb ⊢
      grind
    · simp only [dot]; rw [show 0 * b.x + -b.z * b.y + b.y * b.z = 0 by grind]; simp
    · simp only [dot]; rw [show 0 * c.x + -b.z * c.y + b.y * c.z = b.y*c.z - b.z*c.y by grind]; exact hyz
  · refine ⟨⟨-b.y, b.x, 0⟩, Or.inr (Or.inl h), ?_, ?_⟩
    · simp only [dot]; rw [show -b.y * b.x + b.x * b.y + 0 * b.z = 0 by grind]; simp
    · simp only [dot]; rw [show -b.y * c.x + b.x * c.y + 0 * c.z = b.x*c.y - b.y*c.x by grind]; exact hxy

theorem annihilator (p : Nat) (hp : IsPrime p) (b c : Block) :
    ∃ u, Primitive p u ∧ (p : Int) ∣ dot u b ∧ (p : Int) ∣ dot u c := by
  let u : Block := ⟨b.y*c.z - b.z*c.y, b.z*c.x - b.x*c.z, b.x*c.y - b.y*c.x⟩
  by_cases hu : Primitive p u
  · have e : dot u b = 0 ∧ dot u c = 0 := by simp only [u, dot]; grind
    exact ⟨u, hu, by rw [e.1]; simp, by rw [e.2]; simp⟩
  simp [Primitive, u] at hu
  by_cases hb : Primitive p b
  · exact parallel p b c hb hu.2.2 hu.1
  by_cases hc : Primitive p c
  · obtain ⟨v,hv,vc,vb⟩ := parallel p c b hc
      (by rw [show c.x*b.y - c.y*b.x = -(b.x*c.y - b.y*c.x) by grind]; simpa using hu.2.2)
      (by rw [show c.y*b.z - c.z*b.y = -(b.y*c.z - b.z*c.y) by grind]; simpa using hu.1)
    exact ⟨v,hv,vb,vc⟩
  simp [Primitive] at hb hc
  have h1 : ¬ (p : Int) ∣ 1 := by
    intro h
    have he := Int.le_of_dvd (by decide : (0 : Int) < 1) h
    have := hp.1
    omega
  exact ⟨⟨1,0,0⟩, Or.inl h1, by simpa [dot] using hb.1, by simpa [dot] using hc.1⟩

def passes (p : Nat) (b c d : Block) (i j k : Int) : Nat :=
  if ∃ s t : Fin p,
    (p : Int)^2 ∣ i + d.x + p * ((s.val : Int)*b.x + (t.val : Int)*c.x) ∧
    (p : Int)^2 ∣ j + d.y + p * ((s.val : Int)*b.y + (t.val : Int)*c.y) ∧
    (p : Int)^2 ∣ k + d.z + p * ((s.val : Int)*b.z + (t.val : Int)*c.z)
  then 1 else 0

private theorem digits (p : Nat) (b c d u : Block)
    (hb : (p : Int) ∣ dot u b) (hc : (p : Int) ∣ dot u c)
    (i j k : Int) (ok : passes p b c d i j k ≠ 0) :
    (p : Int) ∣ i + d.x ∧ (p : Int) ∣ j + d.y ∧ (p : Int) ∣ k + d.z ∧
    (p : Int)^2 ∣ dot u ⟨i,j,k⟩ + dot u d := by
  simp only [passes, ne_eq, ite_eq_right_iff, Nat.one_ne_zero, imp_false] at ok
  obtain ⟨s,t,⟨a,ha⟩,⟨e,he⟩,⟨f,hf⟩⟩ := Classical.byContradiction ok
  obtain ⟨g,hg⟩ := hb
  obtain ⟨l,hl⟩ := hc
  refine ⟨⟨p*a - (s.val : Int)*b.x - (t.val : Int)*c.x, by grind⟩,
    ⟨p*e - (s.val : Int)*b.y - (t.val : Int)*c.y, by grind⟩,
    ⟨p*f - (s.val : Int)*b.z - (t.val : Int)*c.z, by grind⟩,
    ⟨u.x*a + u.y*e + u.z*f - (s.val : Int)*g - (t.val : Int)*l, ?_⟩⟩
  simp only [dot] at hg hl ⊢
  grind

private theorem cancel_square {p : Nat} (hp : IsPrime p) {a x : Int}
    (ha : ¬ (p : Int) ∣ a) (h : (p : Int)^2 ∣ a*x) : (p : Int)^2 ∣ x := by
  rw [show (p : Int)^2 = (p : Int)*p by grind] at h ⊢
  obtain ⟨y,hy⟩ := (euclid_lemma_int hp (Int.dvd_trans (Int.dvd_mul_right _ _) h)).resolve_left ha
  have nz : (p : Int) ≠ 0 := by have := hp.1; omega
  rw [hy, Int.mul_left_comm] at h
  rw [hy]
  exact Int.mul_dvd_mul_left _ ((euclid_lemma_int hp ((Int.mul_dvd_mul_iff_left nz).mp h)).resolve_left ha)

def mass (L : Nat) (f : Int → Nat) := ((List.range L).map fun i : Nat => f i).sum

private theorem swap (L : Nat) (f : Int → Int → Nat) :
    mass L (fun i => mass L (f i)) = mass L (fun j => mass L (fun i => f i j)) := by
  have aux (xs ys : List Nat) :
      (xs.map fun i : Nat => (ys.map fun j : Nat => f i j).sum).sum =
      (ys.map fun j : Nat => (xs.map fun i : Nat => f i j).sum).sum := by
    induction xs with
    | nil => simp [List.map_const',List.sum_replicate_nat]
    | cons i xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      clear ih
      induction ys with
      | nil => simp
      | cons j ys ih => simp only [List.map_cons, List.sum_cons]; omega
  exact aux _ _

private theorem interval (L m cap : Nat) (hm : 1 ≤ m) (f : Int → Nat)
    (size : ∀ i, f i ≤ cap)
    (single : ∀ i j, f i ≠ 0 → f j ≠ 0 → (m : Int) ∣ i-j) :
    mass L f ≤ (L/m + 1)*cap := by
  obtain ⟨a,ha⟩ : ∃ a : Int, ∀ i, f i ≠ 0 → (m : Int) ∣ i-a := by
    by_cases h : ∃ j, f j ≠ 0
    · obtain ⟨j,hj⟩ := h
      exact ⟨j,fun i hi => single i j hi hj⟩
    · exact ⟨0,fun i hi => False.elim (h ⟨i,hi⟩)⟩
  let good := fun i : Nat => decide ((m : Int) ∣ (i : Int)-a)
  have count (xs : List Nat) :
      (xs.map fun i : Nat => f i).sum ≤ (xs.filter good).length * cap := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      split
      · rw [List.length_cons, Nat.add_mul, Nat.one_mul]; have := size i; omega
      · have : f i = 0 := by
          apply Classical.byContradiction
          intro hi
          have yes : good i = true := decide_eq_true (ha i hi)
          contradiction
        omega
  exact Nat.le_trans (count _) (Nat.mul_le_mul_right cap (int_congruence_range_bound L m a hm))

private theorem supported {L : Nat} {f : Int → Nat} (hf : mass L f ≠ 0) :
    ∃ i, f i ≠ 0 := by
  apply Classical.byContradiction
  intro h
  have hz : f = fun _ => 0 := funext fun i => Classical.byContradiction fun hi => h ⟨i,hi⟩
  simp [mass,hz,List.map_const',List.sum_replicate_nat] at hf

def cube (L : Nat) (f : Int → Int → Int → Nat) :=
  mass L fun i => mass L fun j => mass L fun k => f i j k

private theorem last_entry (p L : Nat) (hp : IsPrime p) (x y : Int)
    (f : Int → Int → Int → Nat) (size : ∀ i j k, f i j k ≤ 1)
    (two : ∀ i j k, f i j k ≠ 0 → (p : Int) ∣ i+x ∧ (p : Int) ∣ j+y)
    (last : ∀ i j k l, f i j k ≠ 0 → f i j l ≠ 0 → (p : Int)^2 ∣ k-l) :
    cube L f ≤ (L / p + 1)^2 * (L / p^2 + 1) := by
  have h := hp.1
  have diff (a i j : Int) (hi : (p : Int) ∣ i+a) (hj : (p : Int) ∣ j+a) :
      (p : Int) ∣ i-j := by simpa [Int.add_sub_add_right] using Int.dvd_sub hi hj
  rw [Nat.pow_two, Nat.mul_assoc]
  apply interval L p _ (by omega)
  · intro i
    apply interval L p _ (by omega)
    · intro j
      simpa using interval L (p^2) 1 (Nat.pow_pos (by omega)) (f i j) (size i j)
        (by simpa using last i j)
    · intro j j' hj hj'
      obtain ⟨k,hk⟩ := supported hj
      obtain ⟨l,hl⟩ := supported hj'
      exact diff y _ _ (two i j k hk).2 (two i j' l hl).2
  · intro i i' hi hi'
    obtain ⟨j,hj⟩ := supported hi
    obtain ⟨k,hk⟩ := supported hj
    obtain ⟨r,hr⟩ := supported hi'
    obtain ⟨s,hs⟩ := supported hr
    exact diff x _ _ (two i j k hk).1 (two i' r s hs).1

private theorem rotate (L : Nat) (f : Int → Int → Int → Nat) :
    cube L f = cube L (fun j k i => f i j k) := by
  unfold cube
  rw [swap L (fun i j => mass L (f i j))]
  exact congrArg (mass L) (funext fun j => swap L (fun i k => f i j k))

theorem block_bound (L p : Nat) (hp : IsPrime p) (b c d : Block) :
    cube L (passes p b c d) ≤ (L / p + 1)^2 * (L / p^2 + 1) := by
  obtain ⟨u,hu,hb,hc⟩ := annihilator p hp b c
  have test := digits p b c d u hb hc
  have diff (i j k l m n : Int) (hi : passes p b c d i j k ≠ 0)
      (hl : passes p b c d l m n ≠ 0) :
      (p : Int)^2 ∣ u.x*(i-l) + u.y*(j-m) + u.z*(k-n) := by
    have h := Int.dvd_sub (test _ _ _ hi).2.2.2 (test _ _ _ hl).2.2.2
    rw [show u.x*(i-l) + u.y*(j-m) + u.z*(k-n) =
      (dot u ⟨i,j,k⟩ + dot u d) - (dot u ⟨l,m,n⟩ + dot u d) by simp only [dot]; grind]
    exact h
  have size (i j k : Int) : passes p b c d i j k ≤ 1 := by unfold passes; split <;> decide
  rcases hu with hx|hy|hz
  · rw [rotate]
    refine last_entry p L hp d.y d.z _ (fun j k i => size i j k)
      (fun j k i h => ⟨(test i j k h).2.1,(test i j k h).2.2.1⟩) ?_
    exact fun j k i l hi hl => cancel_square hp hx (by simpa using diff i j k l j k hi hl)
  · rw [rotate, rotate L (fun j k i => passes p b c d i j k)]
    refine last_entry p L hp d.z d.x _ (fun k i j => size i j k)
      (fun k i j h => ⟨(test i j k h).2.2.1,(test i j k h).1⟩) ?_
    exact fun k i j l hi hl => cancel_square hp hy (by simpa using diff i j k i l k hi hl)
  · refine last_entry p L hp d.x d.y _ size
      (fun i j k h => ⟨(test i j k h).1,(test i j k h).2.1⟩) ?_
    exact fun i j k l hi hl => cancel_square hp hz (by simpa using diff i j k i j l hi hl)

structure Chart where
  s : Int
  t : Int
  u : Int
  v : Int
  r : Int
  w : Int

def restrict (q : Chart) (M : Sym4 Int) : Block :=
  ⟨sym4Bilin M q.u q.v 1 0 q.u q.v 1 0,
   sym4Bilin M q.u q.v 1 0 q.r q.w 0 1,
   sym4Bilin M q.r q.w 0 1 q.r q.w 0 1⟩

def test (p : Nat) (x : Int) (n : Nat) := if (p : Int) ∣ x then n else 0

def incident (p : Nat) (q : Chart) (A B C : Sym4 Int) : Nat :=
  let N := netCombo A B C 1 q.s q.t
  test p (N.a00*q.u + N.a01*q.v + N.a02) <|
  test p (N.a01*q.u + N.a11*q.v + N.a12) <|
  test p (N.a00*q.r + N.a01*q.w + N.a03) <|
  test p (N.a01*q.r + N.a11*q.w + N.a13) <|
  passes p (restrict q B) (restrict q C) (restrict q N) 0 0 0

def extend (A : Sym4 Int) (i j k l x y z : Int) : Sym4 Int :=
  { A with a02 := A.a02+i, a12 := A.a12+j, a03 := A.a03+k, a13 := A.a13+l,
           a22 := A.a22+x, a23 := A.a23+y, a33 := A.a33+z }

theorem seven_entries (p : Nat) (q : Chart) (A B C : Sym4 Int) (i j k l x y z : Int) :
    let N := netCombo A B C 1 q.s q.t
    let D := restrict q (netCombo (extend A i j k l 0 0 0) B C 1 q.s q.t)
    incident p q (extend A i j k l x y z) B C =
      test p (i + (N.a00*q.u + N.a01*q.v + N.a02)) (
      test p (j + (N.a01*q.u + N.a11*q.v + N.a12)) (
      test p (k + (N.a00*q.r + N.a01*q.w + N.a03)) (
      test p (l + (N.a01*q.r + N.a11*q.w + N.a13)) (
      passes p (restrict q B) (restrict q C) D x y z)))) := by
  intro N D
  let T := netCombo (extend A i j k l x y z) B C 1 q.s q.t
  have ex : (restrict q T).x = x + D.x := by
    simp [D,T,restrict,netCombo,extend,sym4Bilin]; grind
  have ey : (restrict q T).y = y + D.y := by
    simp [D,T,restrict,netCombo,extend,sym4Bilin]; grind
  have ez : (restrict q T).z = z + D.z := by
    simp [D,T,restrict,netCombo,extend,sym4Bilin]; grind
  unfold incident
  dsimp only
  have e : passes p (restrict q B) (restrict q C) (restrict q T) 0 0 0 =
      passes p (restrict q B) (restrict q C) D x y z := by
    simp only [passes, Int.zero_add, ex, ey, ez]
  rw [e]
  congr 1
  · simp [N,netCombo,extend]; grind
  congr 1
  · simp [N,netCombo,extend]; grind
  congr 1
  · simp [N,netCombo,extend]; grind
  congr 1
  simp [N,netCombo,extend]; grind

private theorem mass_test (L p : Nat) (x : Int) (f : Int → Nat) :
    mass L (fun i => test p x (f i)) = test p x (mass L f) := by
  unfold test
  split <;> simp_all [mass,List.map_const',List.sum_replicate_nat]

private theorem test_bound (p L cap : Nat) (hp : 1 ≤ p) (r : Int) (f : Int → Nat)
    (bound : ∀ i, f i ≤ cap) :
    mass L (fun i => test p (i+r) (f i)) ≤ (L/p + 1) * cap := by
  apply interval _ _ _ hp
  · intro i; unfold test; split <;> first | exact bound i | omega
  · intro i j hi hj
    have hi' : (p : Int) ∣ i+r := by unfold test at hi; split at hi <;> simp_all
    have hj' : (p : Int) ∣ j+r := by unfold test at hj; split at hj <;> simp_all
    simpa [Int.add_sub_add_right] using Int.dvd_sub hi' hj'

def sevenCount (L p : Nat) (q : Chart) (A B C : Sym4 Int) : Nat :=
  mass L fun i => mass L fun j => mass L fun k => mass L fun l =>
    cube L fun x y z => incident p q (extend A i j k l x y z) B C

theorem seven_bound (L p : Nat) (hp : IsPrime p) (q : Chart) (A B C : Sym4 Int) :
    sevenCount L p q A B C ≤ (L/p + 1)^6 * (L/p^2 + 1) := by
  have pos : 1 ≤ p := Nat.le_trans (by decide) hp.1
  have expand (a b : Nat) : a^6*b = a*(a*(a*(a*(a^2*b)))) := by grind
  rw [expand]
  simp only [sevenCount,cube,seven_entries,mass_test]
  apply test_bound _ _ _ pos; intro i
  apply test_bound _ _ _ pos; intro j
  apply test_bound _ _ _ pos; intro k
  apply test_bound _ _ _ pos; intro l
  exact block_bound L p hp (restrict q B) (restrict q C)
    (restrict q (netCombo (extend A i j k l 0 0 0) B C 1 q.s q.t))

def atBase (h : Int) (L p : Nat) (q : Chart) (xs : List Int) : Nat :=
  let e := fun i => h + xs.getD i 0
  let A : Sym4 Int := ⟨e 0, e 1, h, h, e 2, h, h, h, h, h⟩
  let coeff := fun i => (⟨e i, e (i+1), e (i+2), e (i+3), e (i+4), e (i+5), e (i+6),
    e (i+7), e (i+8), e (i+9)⟩ : Sym4 Int)
  sevenCount L p q A (coeff 3) (coeff 13)

def onePlane (h : Int) (L p : Nat) (q : Chart) :=
  ((boxPoints 23 L).map (atBase h L p q)).sum

private theorem sum_bound {α : Type} (xs : List α) (f : α → Nat) (n : Nat)
    (hf : ∀ x, f x ≤ n) : (xs.map f).sum ≤ xs.length * n := by
  simpa only [List.map_const', List.sum_replicate_nat] using
    sum_map_le_sum_map xs f (fun _ => n) (fun x _ => hf x)

theorem one_plane_bound (h : Int) (L p : Nat) (hp : IsPrime p) (q : Chart) :
    onePlane h L p q ≤ L^23 * (L/p + 1)^6 * (L/p^2 + 1) := by
  rw [Nat.mul_assoc, ← boxPoints_length]
  apply sum_bound
  intro xs
  unfold atBase
  exact seven_bound _ _ hp _ _ _ _

def cells (p : Nat) : List (List Int × List Int) :=
  let cell := fun i j => (boxPoints i p).flatMap fun x => (boxPoints j p).map fun y => (x,y)
  cell 0 0 ++ cell 0 1 ++ cell 0 2 ++ cell 1 1 ++ cell 1 2 ++ cell 2 2

/-- The graph pivots are fixed after permuting the net entries for this chart. -/
def chart (x : List Int) (y : List Int × List Int) : Chart :=
  ⟨x.getD 0 0, x.getD 1 0, y.1.getD 0 0, y.1.getD 1 0, y.2.getD 0 0, y.2.getD 1 0⟩

def planeCount (h : Int) (L p : Nat) :=
  ((MovingPoint.charts p 2).map fun x =>
    ((cells p).map fun y => onePlane h L p (chart x y)).sum).sum

theorem cell_count (p : Nat) : (cells p).length = (p^2 + 1)*(p^2 + p + 1) := by
  simp [cells,List.length_flatMap,List.map_const',List.sum_replicate_nat,boxPoints_length]
  grind

theorem all_planes_bound (h : Int) (L p : Nat) (hp : IsPrime p) :
    planeCount h L p ≤
      (p^2 + p + 1) * ((p^2 + 1)*(p^2 + p + 1)) *
        (L^23 * (L/p + 1)^6 * (L/p^2 + 1)) := by
  have dim : (MovingPoint.charts p 2).length = p^2 + p + 1 := by
    simp [MovingPoint.charts,boxPoints_length,Nat.add_assoc]
  rw [Nat.mul_assoc, ← cell_count, ← dim]
  apply sum_bound; intro x
  apply sum_bound; intro y
  exact one_plane_bound h L p hp (chart x y)

theorem joint_sieve (h : Int) (M L : Nat) (hm : 1 ≤ M) (hl : 4 ≤ L) (hml : M ≤ L) :
    M * Nat.log2 L * (((List.range (L+1)).filter (fun p => decide (M < p) && isPrimeB p)).map
      (fun p => MovingPoint.markedCount h L p + planeCount h L p)).sum ≤
    (1280 * Nat.log2 L + 3072 * M) * L^30 :=
  modp2_combined_node_and_rank2_full_tail_up_to_L M L (MovingPoint.markedCount h L)
    (planeCount h L) hm hl hml
    (fun p lo _ _ => MovingPoint.all_marks_bound h L p (by omega))
    (fun p _ _ hp => all_planes_bound h L p hp)

theorem planes_past_box (h : Int) (L T : Nat) (ht : 2 ≤ T) :
    (((primesUpTo T).filter (fun p => decide (L < p))).map (planeCount h L)).sum *
      Nat.log2 T ≤ 64 * T^7 * L^23 := by
  let ps := (primesUpTo T).filter (fun p => decide (L < p))
  have one : ∀ p ∈ ps, planeCount h L p ≤ 8 * T^6 * L^23 := by
    intro p hp
    obtain ⟨le,lt,_,pr⟩ := (by simpa [ps,primesUpTo] using hp :
      p < T + 1 ∧ L < p ∧ 0 < p ∧ isPrimeB p = true)
    have prime := (isPrimeB_iff_IsPrime p).mp pr
    have h1 := (modp2_rank2_three_range_bounds p L _ prime.1 (all_planes_bound h L p prime)).2.2 lt
    exact Nat.le_trans h1 (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 6)))
  have bound := sum_map_le_sum_map ps _ _ one
  rw [List.map_const', List.sum_replicate_nat] at bound
  have pc := Nat.le_trans (Nat.mul_le_mul_right (Nat.log2 T)
    (show ps.length ≤ (primesUpTo T).length from List.length_filter_le _ _))
    (chebyshev_pi_upper_bound T ht)
  calc
    _ ≤ ps.length * (8*T^6*L^23) * Nat.log2 T := Nat.mul_le_mul_right _ bound
    _ = ps.length * Nat.log2 T * (8*T^6*L^23) := by grind
    _ ≤ 8*T * (8*T^6*L^23) := Nat.mul_le_mul_right _ pc
    _ = _ := by grind

private theorem leading_term {p : Nat} (hp : IsPrime p) {a d m : Int}
    (ha : ¬ (p : Int) ∣ a)
    (e : ∃ r, m = (p : Int)*a*d + (p : Int)^2*r) :
    (p : Int)^2 ∣ m ↔ (p : Int) ∣ d := by
  obtain ⟨r,rfl⟩ := e
  constructor
  · rintro ⟨q,hq⟩
    have nz : (p : Int) ≠ 0 := by have := hp.1; omega
    have h : (p : Int) ∣ a*d :=
      ⟨q-r, Int.eq_of_mul_eq_mul_left nz (by grind)⟩
    exact (euclid_lemma_int hp h).resolve_left ha
  · rintro ⟨q,rfl⟩
    exact ⟨a*q+r, by grind⟩

theorem plane_lift_iff (p : Nat) (hp : IsPrime p) (N : AdaptedRank2Net Int)
    (ha : ¬ (p : Int) ∣ det2 N.a00 N.a01 N.a01 N.a11) (s t : Int) :
    (∀ i j : Fin 4, (p : Int)^2 ∣ minor3 N p s t i j) ↔
    (p : Int) ∣ N.d00 + s*N.c2_00 + t*N.c3_00 ∧
    (p : Int) ∣ N.d01 + s*N.c2_01 + t*N.c3_01 ∧
    (p : Int) ∣ N.d11 + s*N.c2_11 + t*N.c3_11 := by
  obtain ⟨x,y,y',z,rest⟩ := rank2_modp2_all16_minors_specZ N (p : Int) s t
  constructor
  · intro H
    exact ⟨(leading_term hp ha x).mp (H 3 3), (leading_term hp ha y).mp (H 3 2),
      (leading_term hp ha z).mp (H 2 2)⟩
  · rintro ⟨hx,hy,hz⟩ i j
    by_cases hh : i.val < 2 ∨ j.val < 2
    · exact rest i j hh
    rcases (show i = 2 ∨ i = 3 by omega) with rfl|rfl <;>
      rcases (show j = 2 ∨ j = 3 by omega) with rfl|rfl
    · exact (leading_term hp ha z).mpr hz
    · exact (leading_term hp ha y').mpr hy
    · exact (leading_term hp ha y).mpr hy
    · exact (leading_term hp ha x).mpr hx

end ThirdIntersection.KernelPlane
