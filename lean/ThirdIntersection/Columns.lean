import ThirdIntersection.HyperbolaAndFejer

namespace ThirdIntersection.Columns

abbrev Point := Int × Int × Int

def diff (a b : Point) : Point := (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)

def det (a b c : Point) : Int :=
  a.1*(b.2.1*c.2.2-b.2.2*c.2.1) - b.1*(a.2.1*c.2.2-a.2.2*c.2.1)
  + c.1*(a.2.1*b.2.2-a.2.2*b.2.1)

def coordinates (u v w x : Point) : Point := (det x v w,det u x w,det u v x)

theorem volume_in_coordinates (u v w a b c : Point) :
    det (coordinates u v w a) (coordinates u v w b) (coordinates u v w c) =
      det u v w ^ 2 * det a b c := by
  unfold coordinates det
  dsimp
  grind

private theorem smallest (P : Nat → Prop) (m : Nat) (hm : P m) :
    ∃ r, P r ∧ ∀ k, P k → r ≤ k := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : ∃ k, k < m ∧ P k
    · obtain ⟨k,hk,hp⟩ := h
      exact ih k hk hp
    · exact ⟨m,hm,fun k hk => Nat.le_of_not_lt fun e => h ⟨k,e,hk⟩⟩

private def cell (m r : Nat) (x : Int) := (x + (m : Int)).toNat / r

private theorem gap (l : List Point) (f : Point → Int) (P : Point → Point → Prop)
    (m : Nat) (hm : 0 < m) (e : Point) (he : e ∈ l) (ho : (0,0,0) ∈ l)
    (hz : f (0,0,0) = 0) (hf : f e = m) (hp : P e (0,0,0))
    (hb : ∀ a ∈ l, (f a).natAbs ≤ m) :
    ∃ a ∈ l, ∃ b ∈ l, P a b ∧
      let r := (f a - f b).natAbs
      0 < r ∧ (2*m/r+1)*r ≤ 3*m ∧
      ∀ x ∈ l, ∀ y ∈ l, P x y → cell m r (f x) = cell m r (f y) → f x = f y := by
  let Q (r : Nat) := 0 < r ∧ ∃ a ∈ l, ∃ b ∈ l, P a b ∧ (f a - f b).natAbs = r
  obtain ⟨r,hr,hmin⟩ := smallest Q m ⟨hm,e,he,_,ho,hp,by rw [hz,hf]; omega⟩
  have hrm := hmin m ⟨hm,e,he,_,ho,hp,by rw [hz,hf]; omega⟩
  obtain ⟨hr,a,ha,b,hb',hp',rfl⟩ := hr
  let s := (f a - f b).natAbs
  refine ⟨a,ha,b,hb',hp',hr,?_,?_⟩
  · rw [Nat.add_mul,Nat.one_mul]
    have := Nat.div_mul_le_self (2*m) s
    unfold s at *
    omega
  · intro x hx y hy hxy heq
    by_cases eq : f x = f y
    · exact eq
    have h := hmin (f x - f y).natAbs ⟨by omega,x,hx,y,hy,hxy,rfl⟩
    have hx' := hb x hx
    have hy' := hb y hy
    have h1 := Nat.mod_add_div (f x + (m : Int)).toNat s
    have h2 := Nat.mod_add_div (f y + (m : Int)).toNat s
    have h3 := Nat.mod_lt (f x + (m : Int)).toNat hr
    have h4 := Nat.mod_lt (f y + (m : Int)).toNat hr
    unfold cell at heq
    unfold s at *
    rw [heq] at h1
    omega

private theorem pack_lt {x y X Y : Nat} (hx : x < X) (hy : y < Y) : x*Y+y < X*Y := by
  have h := Nat.mul_le_mul_right Y hx
  change (x+1)*Y ≤ _ at h
  rw [Nat.add_mul,Nat.one_mul] at h
  omega

private theorem unpack {x y a b Y : Nat} (hy : y < Y) (hb : b < Y)
    (he : x*Y+y = a*Y+b) : x = a ∧ y = b := by
  rcases Nat.lt_trichotomy x a with h|h|h
  · have := pack_lt h hy; omega
  · rw [h] at he; omega
  · have := pack_lt h hb; omega

private theorem determinant_cells (l : List Point) (m D : Nat) (hm : 0 < m)
    (hnd : l.Nodup) (h0 : (0,0,0) ∈ l) (h1 : ((m : Int),0,0) ∈ l)
    (h2 : (0,(m : Int),0) ∈ l) (h3 : (0,0,(m : Int)) ∈ l)
    (hb : ∀ a ∈ l, a.1.natAbs ≤ m ∧ a.2.1.natAbs ≤ m ∧ a.2.2.natAbs ≤ m)
    (hd : ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, ∀ d ∈ l, ∀ e ∈ l, ∀ f ∈ l,
      ((m : Int)^2 * D) ∣ det (diff a b) (diff c d) (diff e f)) :
    D * l.length ≤ 27*m := by
  obtain ⟨a,ha,b,hb',_,hs1,hc1,hg1⟩ := gap l (·.1) (fun _ _ => True)
    m hm _ h1 h0 rfl rfl trivial (fun x h => (hb x h).1)
  obtain ⟨c,hc,d,hd',hc0,hs2,hc2,hg2⟩ := gap l (·.2.1) (fun x y => x.1 = y.1)
    m hm _ h2 h0 rfl rfl rfl (fun x h => (hb x h).2.1)
  obtain ⟨e,he,f,hf,⟨he0,he1⟩,hs3,hc3,hg3⟩ := gap l (·.2.2)
    (fun x y => x.1 = y.1 ∧ x.2.1 = y.2.1) m hm _ h3 h0 rfl rfl ⟨rfl,rfl⟩
    (fun x h => (hb x h).2.2)
  let r := (a.1-b.1).natAbs
  let s := (c.2.1-d.2.1).natAbs
  let t := (e.2.2-f.2.2).natAbs
  have lower : m^2 * D ≤ r*s*t := by
    have h := hd a ha b hb' c hc d hd' e he f hf
    have htri : det (diff a b) (diff c d) (diff e f) =
        (a.1-b.1)*(c.2.1-d.2.1)*(e.2.2-f.2.2) := by
      simp [diff,det,hc0,he0,he1,Int.mul_assoc]
    rw [htri, ← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_pow,
        Int.natAbs_mul, Int.natAbs_mul] at h
    exact Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hs1 hs2) hs3) h
  let X := 2*m/r+1
  let Y := 2*m/s+1
  let Z := 2*m/t+1
  let enc (z : Point) := (cell m r z.1 * Y + cell m s z.2.1) * Z + cell m t z.2.2
  have bound (x : Int) (u : Nat) (hx : x.natAbs ≤ m) : cell m u x < 2*m/u+1 :=
    Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : (x+(m : Int)).toNat ≤ 2*m))
  have unique : (l.map enc).Nodup := by
    apply List.pairwise_map.mpr
    apply (show l.Pairwise (· ≠ ·) from hnd).imp_of_mem
    intro x y hx hy ne eq
    obtain ⟨p12,p3⟩ := unpack (bound _ t (hb x hx).2.2) (bound _ t (hb y hy).2.2) eq
    obtain ⟨p1,p2⟩ := unpack (bound _ s (hb x hx).2.1) (bound _ s (hb y hy).2.1) p12
    have e1 := hg1 x hx y hy trivial p1
    have e2 := hg2 x hx y hy e1 p2
    have e3 := hg3 x hx y hy ⟨e1,e2⟩ p3
    exact ne (Prod.ext e1 (Prod.ext e2 e3))
  have subset : l.map enc ⊆ List.range (X*Y*Z) := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
    obtain ⟨h,h',h''⟩ := hb z hz
    exact List.mem_range.mpr (pack_lt (pack_lt (bound _ r h) (bound _ s h')) (bound _ t h''))
  have count : l.length ≤ X*Y*Z := by simpa using unique.length_le_of_subset subset
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=2) hm)
  calc
    _ = m^2*D*l.length := by ac_rfl
    _ ≤ (r*s*t)*(X*Y*Z) := Nat.mul_le_mul lower count
    _ = X*r*(Y*s)*(Z*t) := by ac_rfl
    _ ≤ 3*m*(3*m)*(3*m) := Nat.mul_le_mul (Nat.mul_le_mul hc1 hc2) hc3
    _ = _ := by grind

private theorem diff_div (l : List Point) (D : Nat)
    (h : ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, (D : Int) ∣ det a b c)
    (a b c d e f : Point) (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (hd : d ∈ l) (he : e ∈ l) (hf : f ∈ l) :
    (D : Int) ∣ det (diff a b) (diff c d) (diff e f) := by
  have h1 (x y z w : Point) : det (diff x y) z w = det x z w - det y z w := by
    simp [det,diff]; grind
  have h2 (x y z w : Point) : det x (diff y z) w = det x y w - det x z w := by
    simp [det,diff]; grind
  have h3 (x y z w : Point) : det x y (diff z w) = det x y z - det x y w := by
    simp [det,diff]; grind
  simp only [h1,h2,h3]
  exact Int.dvd_sub
    (Int.dvd_sub (Int.dvd_sub (h a ha c hc e he) (h a ha c hc f hf))
      (Int.dvd_sub (h a ha d hd e he) (h a ha d hd f hf)))
    (Int.dvd_sub (Int.dvd_sub (h b hb c hc e he) (h b hb c hc f hf))
      (Int.dvd_sub (h b hb d hd e he) (h b hb d hd f hf)))

theorem maximal_determinant_count (l : List Point) (m D : Nat) (hm : 0 < m)
    (hnd : l.Nodup) (h0 : (0,0,0) ∈ l)
    (u v w : Point) (hu : u ∈ l) (hv : v ∈ l) (hw : w ∈ l)
    (hvol : det u v w = m)
    (hmax : ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, (det a b c).natAbs ≤ m)
    (hdiv : ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, (D : Int) ∣ det a b c) :
    D * l.length ≤ 27*m := by
  let T := coordinates u v w
  have lin (x y : Point) : diff (T x) (T y) = T (diff x y) := by
    simp [T,coordinates,diff,det]; grind
  have hx (x : Point) :
      let z := T x
      ((m : Int)*x.1,(m : Int)*x.2.1,(m : Int)*x.2.2) =
      (u.1*z.1+v.1*z.2.1+w.1*z.2.2, u.2.1*z.1+v.2.1*z.2.1+w.2.1*z.2.2,
       u.2.2*z.1+v.2.2*z.2.1+w.2.2*z.2.2) := by
    rw [← hvol]
    simp [T,coordinates,det]; grind
  suffices D * (l.map T).length ≤ 27*m by simpa using this
  apply determinant_cells _ _ _ hm
  · apply List.pairwise_map.mpr
    apply (show l.Pairwise (· ≠ ·) from hnd).imp_of_mem
    intro a b _ _ h he
    have hu' := hx a
    have hv' := hx b
    dsimp only at hu' hv'
    rw [show T a = T b from he] at hu'
    have hn : (m : Int) ≠ 0 := by omega
    have H := hu'.trans hv'.symm
    simp only [Prod.mk.injEq] at H
    exact h (Prod.ext (Int.eq_of_mul_eq_mul_left hn H.1)
      (Prod.ext (Int.eq_of_mul_eq_mul_left hn H.2.1) (Int.eq_of_mul_eq_mul_left hn H.2.2)))
  · exact List.mem_map.mpr ⟨_,h0,by simp [T,coordinates,det]⟩
  · exact List.mem_map.mpr ⟨_,hu,by rw [← hvol]; simp [T,coordinates,det]; grind⟩
  · exact List.mem_map.mpr ⟨_,hv,by rw [← hvol]; simp [T,coordinates,det]; grind⟩
  · exact List.mem_map.mpr ⟨_,hw,by rw [← hvol]; simp [T,coordinates,det]; grind⟩
  · intro x hx'
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx'
    exact ⟨hmax a ha v hv w hw,hmax u hu a ha w hw,hmax u hu v hv a ha⟩
  · intro a ha b hb c hc d hd e he f hf
    obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
    obtain ⟨b',hb',rfl⟩ := List.mem_map.mp hb
    obtain ⟨c',hc',rfl⟩ := List.mem_map.mp hc
    obtain ⟨d',hd',rfl⟩ := List.mem_map.mp hd
    obtain ⟨e',he',rfl⟩ := List.mem_map.mp he
    obtain ⟨f',hf',rfl⟩ := List.mem_map.mp hf
    rw [lin,lin,lin]
    unfold T
    rw [volume_in_coordinates,hvol]
    exact Int.mul_dvd_mul_left _ (diff_div _ _ hdiv _ _ _ _ _ _ ha' hb' hc' hd' he' hf')

def column (q : Nat) (s t x y z : Int) : Point := (x,s*x+q*y,t*x+q*z)

theorem column_divisors (q : Nat) (s t a b c d e f g h i : Int) :
    let u := column q s t a b c
    let v := column q s t d e f
    let w := column q s t g h i
    (q : Int) ∣ u.1*v.2.1-v.1*u.2.1 ∧
    (q : Int) ∣ u.1*v.2.2-v.1*u.2.2 ∧
    (q : Int) ∣ u.2.1*v.2.2-v.2.1*u.2.2 ∧
    (q : Int)^2 ∣ det u v w := by
  dsimp [column,det]
  exact ⟨⟨a*e-d*b,by grind⟩,⟨a*f-d*c,by grind⟩,
    ⟨s*(a*f-d*c)-t*(a*e-d*b)+q*(b*f-c*e),by grind⟩,
    ⟨det (a,b,c) (d,e,f) (g,h,i),by simp [det]; grind⟩⟩

open ThirdIntersection.HyperbolaAndFejer

theorem height_sum (N A B : Nat) (f : Nat → Nat)
    (h : ∀ d, 1 ≤ d → d ≤ N → d^2 * f d ≤ A + d^2 * B) :
    sum1To N f ≤ 2*A + N*B := by
  suffices ∀ n, 1 ≤ n → n ≤ N →
      n * sum1To n f + A ≤ n * (2*A+n*B) by
    cases N with
    | zero => simp [sum1To]
    | succ k =>
      have hh := this (k+1) (by omega) (by omega)
      exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ A) hh) (by omega)
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro hn hnN
    have hs := h _ hn hnN
    by_cases hn0 : n = 0
    · subst n
      simp [sum1To] at *
      omega
    have hp : 0 < n := by omega
    have prev := Nat.mul_le_mul_left (n+1) (ih hp (by omega))
    have step : n*(n+1)*f (n+1) ≤ A+n*(n+1)*B := by
      by_cases hB : f (n+1) ≤ B
      · exact Nat.le_trans (Nat.mul_le_mul_left _ hB) (Nat.le_add_left _ _)
      · have := Nat.mul_le_mul_left (n+1) (Nat.le_of_not_le hB)
        grind
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [show sum1To (n+1) f = sum1To n f + f (n+1) from rfl]
    have := Nat.add_le_add prev step
    grind

end ThirdIntersection.Columns
