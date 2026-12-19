import ThirdIntersection.LargePrimeGeometricSieve

namespace ThirdIntersection.ShortPairs
open ThirdIntersection.LargePrimeGeometricSieve

theorem pure_diagonals (p : Nat) (hp : IsPrime p) (a x y : Int)
    (hx : (p : Int)^2 ∣ a*x*x) (hy : (p : Int)^2 ∣ a*y*y) :
    (p : Int)^2 ∣ 2*a*x*y := by
  have hn : (p : Int) ≠ 0 := by have := hp.1; omega
  have pow2 : (p : Int)^2 = p*p := by grind
  have sq (z : Int) (hz : (p : Int)^2 ∣ z*z) : (p : Int) ∣ z := by
    rw [pow2] at hz
    exact (euclid_lemma_int hp (Int.dvd_trans (Int.dvd_mul_right _ _) hz)).elim id id
  let z := 2*a*x*y
  have h : (p : Int)^2 * (p : Int)^2 ∣ z*z := by
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    refine ⟨4*u*v, ?_⟩
    calc
      _ = 4*(a*x*x)*(a*y*y) := by unfold z; grind
      _ = _ := by rw [hu,hv]; grind
  obtain ⟨b,hb⟩ := sq z (Int.dvd_trans (Int.dvd_mul_right _ _) h)
  rw [hb, pow2, show (p : Int)*b*(p*b) = p*p*(b*b) by grind] at h
  have hd := Int.dvd_of_mul_dvd_mul_left (Int.mul_ne_zero hn hn) h
  rw [← pow2] at hd
  change (p : Int)^2 ∣ z
  rw [hb, pow2]
  exact Int.mul_dvd_mul_left _ (sq b hd)

theorem primitive_row (w : Fin 4 → Int) (U : Fin 4 → Fin 4 → Int)
    (a : Fin 4 → Int) (ha : a 0*w 0+a 1*w 1+a 2*w 2+a 3*w 3 = 1)
    (hs : ∀ i j, U i j = U j i)
    (hr : ∀ i j k, w k * U i j = w j * U i k) :
    ∃ b : Int, ∀ i j, U i j = b * w i * w j := by
  let f (i : Fin 4) := a 0*U i 0+a 1*U i 1+a 2*U i 2+a 3*U i 3
  have row (i j : Fin 4) : U i j = f i * w j := by
    calc
      _ = a 0*(w 0*U i j)+a 1*(w 1*U i j)+a 2*(w 2*U i j)+a 3*(w 3*U i j) := by
        have := congrArg (· * U i j) ha
        grind
      _ = _ := by rw [hr i j 0, hr i j 1, hr i j 2, hr i j 3]; unfold f; grind
  refine ⟨a 0*f 0+a 1*f 1+a 2*f 2+a 3*f 3, ?_⟩
  intro i j
  have h : f i = (a 0*f 0+a 1*f 1+a 2*f 2+a 3*f 3)*w i := by
    change a 0*U i 0+a 1*U i 1+a 2*U i 2+a 3*U i 3 = _
    rw [hs i 0, hs i 1, hs i 2, hs i 3, row 0 i, row 1 i, row 2 i, row 3 i]
    grind
  rw [row i j,h]

private theorem minor_bound (c d x y : Int) (r H : Nat) (hc : c.natAbs = r)
    (hd : d.natAbs ≤ r) (hx : x.natAbs ≤ H) (hy : y.natAbs ≤ H) :
    (c*y-d*x).natAbs ≤ 2*r*H := by
  apply Nat.le_trans (Int.natAbs_sub_le _ _)
  rw [Int.natAbs_mul, Int.natAbs_mul, hc]
  have := Nat.mul_le_mul hd hx
  have := Nat.mul_le_mul_left r hy
  rw [Nat.mul_assoc]
  omega

theorem small_minor (c d x y : Int) (r H q : Nat) (hc : c.natAbs = r)
    (hd : d.natAbs ≤ r) (hx : x.natAbs ≤ H) (hy : y.natAbs ≤ H)
    (hm : (q : Int) ∣ c*y-d*x) (hs : 2*r*H < q) : c*y = d*x := by
  have h := Nat.lt_of_le_of_lt (minor_bound c d x y r H hc hd hx hy) hs
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hm (by omega)
  omega

private theorem cell_count {α : Type} (l : List α) (X Y : Nat) (u v : α → Nat)
    (hu : ∀ a ∈ l, u a < X) (hv : ∀ a ∈ l, v a < Y)
    (hsep : l.Pairwise fun a b => u a = u b → v a = v b → False) :
    l.length ≤ X * Y := by
  let f (a : α) := u a * Y + v a
  have hnd : (l.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply hsep.imp_of_mem
    intro a b ha hb h eq
    change u a * Y + v a = u b * Y + v b at eq
    have lt : ∀ i j : Nat, i < j → i * Y + Y ≤ j * Y :=
      fun i j e => by simpa [Nat.succ_mul] using Nat.mul_le_mul_right Y e
    have hu' : u a = u b := by
      have := hv a ha
      have := hv b hb
      rcases Nat.lt_trichotomy (u a) (u b) with e|e|e
      · have := lt _ _ e; omega
      · exact e
      · have := lt _ _ e; omega
    exact h hu' (by rw [hu'] at eq; omega)
  have hsub : l.map f ⊆ List.range (X*Y) := by
    intro i hi
    rcases List.mem_map.mp hi with ⟨a, ha, rfl⟩
    apply List.mem_range.mpr
    have h := Nat.mul_le_mul_right Y (hu a ha)
    change (u a + 1) * Y ≤ _ at h
    rw [Nat.add_mul, Nat.one_mul] at h
    have := hv a ha
    unfold f
    omega
  simpa using hnd.length_le_of_subset hsub

theorem separated_pairs (c d : Int) (r H q : Nat) (hc : c.natAbs = r)
    (hd : d.natAbs ≤ r) (hr : 0 < r) (hrH : r ≤ H)
    (hq : 0 < q) (hlarge : q ≤ 2*r*H)
    (l : List (Int × Int))
    (hbox : ∀ z ∈ l, z.1.natAbs ≤ H ∧ z.2.natAbs ≤ H)
    (hdiv : ∀ z ∈ l, (q : Int) ∣ c*z.2-d*z.1)
    (hsep : l.Pairwise fun a b => r ≤ max (a.1-b.1).natAbs (a.2-b.2).natAbs) :
    q * l.length ≤ 18 * H ^ 2 := by
  let m := 2*r*H
  let D (z : Int × Int) := c*z.2-d*z.1
  have hD (z) (hz : z ∈ l) : (D z).natAbs ≤ m :=
    minor_bound c d _ _ r H hc hd (hbox z hz).1 (hbox z hz).2
  let u (z : Int × Int) := (D z + (m : Int)).toNat / q
  let v (z : Int × Int) := (z.1 + (H : Int)).toNat / r
  have hlen : l.length ≤ (2*m/q+1)*(2*H/r+1) := by
    apply cell_count _ _ _ u v
    · intro z hz
      have := hD z hz
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : (D z + (m : Int)).toNat ≤ 2*m))
    · intro z hz
      have := (hbox z hz).1
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : (z.1 + (H : Int)).toNat ≤ 2*H))
    · apply hsep.imp_of_mem
      intro a b ha hb hs hu hv
      have gap (x y s : Nat) (hp : 0 < s) (he : x/s = y/s) :
          x < y+s ∧ y < x+s := by
        have hx := Nat.mod_add_div x s
        have hy := Nat.mod_add_div y s
        rw [he] at hx
        have := Nat.mod_lt x hp
        have := Nat.mod_lt y hp
        omega
      have he : D a = D b := by
        have := hD a ha
        have := hD b hb
        have := gap _ _ q hq (show (D a + (m : Int)).toNat/q = (D b + (m : Int)).toNat/q from hu)
        have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
          (Int.dvd_sub (hdiv a ha) (hdiv b hb)) (by change (D a-D b).natAbs < _; omega)
        exact Int.sub_eq_zero.mp he
      have hx : (a.1-b.1).natAbs < r := by
        have := (hbox a ha).1
        have := (hbox b hb).1
        have := gap _ _ r hr (show (a.1 + (H : Int)).toNat/r = (b.1 + (H : Int)).toNat/r from hv)
        omega
      have he' : c*(a.2-b.2) = d*(a.1-b.1) := by unfold D at he; grind
      have hh := congrArg Int.natAbs he'
      rw [Int.natAbs_mul, Int.natAbs_mul, hc] at hh
      have hy := Nat.lt_of_mul_lt_mul_left
        (hh ▸ Nat.mul_lt_mul_of_le_of_lt hd hx hr : r*(a.2-b.2).natAbs < r*r)
      omega
  apply Nat.le_of_mul_le_mul_left _ hr
  have hu : q * (2*m/q+1) ≤ 3*m := by
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mul_div_le (2*m) q
    change q ≤ m at hlarge
    omega
  have hv : r * (2*H/r+1) ≤ 3*H := by
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mul_div_le (2*H) r
    omega
  calc
    _ ≤ r * (q * ((2*m/q+1)*(2*H/r+1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlen)
    _ = (q * (2*m/q+1))*(r * (2*H/r+1)) := by ac_rfl
    _ ≤ (3*m)*(3*H) := Nat.mul_le_mul hu hv
    _ = _ := by unfold m; grind

end ThirdIntersection.ShortPairs
