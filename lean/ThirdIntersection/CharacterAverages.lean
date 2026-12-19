import ThirdIntersection.LargePrimeGeometricSieve

namespace ThirdIntersection.CharacterAverages

open Lean.Grind
open ThirdIntersection.LargePrimeGeometricSieve
private theorem list_filter_split_length {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    cases hpa : p a <;> simp [List.filter, hpa] <;> omega

private theorem list_nodup_filter {α : Type} {l : List α} (hnd : l.Nodup) (p : α → Bool) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, hxs⟩
    cases hpa : p a
    · simp only [List.filter, hpa]
      exact ih hxs
    · simp only [List.filter, hpa]
      exact List.nodup_cons.mpr ⟨fun hmem => ha (List.mem_filter.mp hmem).1, ih hxs⟩

private theorem list_pigeonhole {α : Type} [DecidableEq α] :
    ∀ (n : Nat) (l : List α) (f : α → Nat),
      l.Nodup → (∀ x ∈ l, f x < n) → n < l.length →
      ∃ a ∈ l, ∃ b ∈ l, a ≠ b ∧ f a = f b
  | 0, l, f, _, hlt, hlen => by
    cases l with
    | nil => simp at hlen
    | cons a _ => have := hlt a (List.mem_cons_self ..); omega
  | n + 1, l, f, hnd, hlt, hlen => by
    let hits := l.filter (fun x => decide (f x = n))
    let rest := l.filter (fun x => !decide (f x = n))
    have hsplit : hits.length + rest.length = l.length := list_filter_split_length l (fun x => decide (f x = n))
    by_cases h2 : 2 ≤ hits.length
    · cases hh : hits with
      | nil => simp [hh] at h2
      | cons a tail =>
        cases tail with
        | nil => simp [hh] at h2
        | cons b _ =>
          have hnd_h : hits.Nodup := list_nodup_filter hnd _
          rw [hh] at hnd_h
          rcases List.nodup_cons.mp hnd_h with ⟨hab_mem, _⟩
          have hne : a ≠ b := fun heq => hab_mem (heq ▸ List.mem_cons_self ..)
          have ha_hit : a ∈ hits := by rw [hh]; exact List.mem_cons_self ..
          have hb_hit : b ∈ hits := by rw [hh]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          have ha_p := List.mem_filter.mp ha_hit
          have hb_p := List.mem_filter.mp hb_hit
          exact ⟨a, ha_p.1, b, hb_p.1, hne, by simp at ha_p hb_p; omega⟩
    · have hrest_len : n < rest.length := by omega
      have hrest_nd : rest.Nodup := list_nodup_filter hnd _
      have hrest_lt : ∀ x ∈ rest, f x < n := by
        intro x hx
        have hxp := List.mem_filter.mp hx
        have hlt_x := hlt x hxp.1
        have hne_x : f x ≠ n := by simpa using hxp.2
        omega
      rcases list_pigeonhole n rest f hrest_nd hrest_lt hrest_len with ⟨a, ha, b, hb, hne, heq⟩
      exact ⟨a, (List.mem_filter.mp ha).1, b, (List.mem_filter.mp hb).1, hne, heq⟩

def ringSum {R α : Type} [CommRing R] (l : List α) (f : α → R) : R :=
  match l with
  | [] => 0
  | x :: xs => f x + ringSum xs f

def natR {R : Type} [CommRing R] : Nat → R
  | 0 => 0
  | n + 1 => natR n + 1

private theorem ringSum_const {R α : Type} [CommRing R] (l : List α) (c : R) :
    ringSum l (fun _ => c) = natR l.length * c := by
  induction l with
  | nil => simp [ringSum, natR]; grind
  | cons a xs ih =>
    simp only [ringSum, List.length_cons, natR, ih]
    grind

private theorem ringSum_mul_left {R α : Type} [CommRing R] (l : List α) (c : R) (f : α → R) :
    ringSum l (fun x => c * f x) = c * ringSum l f := by
  induction l with
  | nil => simp [ringSum]; grind
  | cons a xs ih =>
    simp only [ringSum, ih]; grind

private theorem ringSum_mul_right {R α : Type} [CommRing R] (l : List α) (c : R) (f : α → R) :
    ringSum l (fun x => f x * c) = ringSum l f * c := by
  induction l with
  | nil => simp [ringSum]; grind
  | cons a xs ih =>
    simp only [ringSum, ih]; grind

private theorem ringSum_congr {R α : Type} [CommRing R] (l : List α) (f g : α → R)
    (h : ∀ x ∈ l, f x = g x) : ringSum l f = ringSum l g := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [ringSum]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem ringSum_map {R α β : Type} [CommRing R] (l : List α) (g : α → β) (f : β → R) :
    ringSum (l.map g) f = ringSum l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons, ringSum, ih]

def rpow {R : Type} [CommRing R] (ζ : R) : Nat → R
  | 0 => 1
  | n + 1 => ζ * rpow ζ n

private theorem rpow_add {R : Type} [CommRing R] (ζ : R) (a b : Nat) :
    rpow ζ (a + b) = rpow ζ a * rpow ζ b := by
  induction a with
  | zero => simp [rpow]; grind
  | succ k ih =>
    rw [Nat.succ_add, rpow, rpow, ih]; grind

private theorem rpow_mul {R : Type} [CommRing R] (ζ : R) (a b : Nat) :
    rpow ζ (a * b) = rpow (rpow ζ a) b := by
  induction b with
  | zero => simp [rpow]
  | succ k ih =>
    rw [Nat.mul_succ, rpow_add, ih, rpow]; grind

private theorem rpow_one_base {R : Type} [CommRing R] (n : Nat) :
    rpow (1 : R) n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [rpow, ih]; grind

private theorem rpow_mod {R : Type} [CommRing R] (ζ : R) (p : Nat) (_hp : 0 < p)
    (hζp : rpow ζ p = 1) (n : Nat) :
    rpow ζ (n % p) = rpow ζ n := by
  have hdiv := Nat.div_add_mod n p
  have h1 : rpow ζ n = rpow ζ (p * (n / p) + n % p) := by rw [hdiv]
  rw [h1, rpow_add, rpow_mul, hζp, rpow_one_base]; grind

def charP {R : Type} [CommRing R] (ζ : R) (p : Nat) (k : Int) : R :=
  rpow ζ (k % (p : Int)).toNat

private theorem charP_add {R : Type} [CommRing R] (ζ : R) (p : Nat) (hp : 0 < p)
    (hζp : rpow ζ p = 1) (a b : Int) :
    charP ζ p (a + b) = charP ζ p a * charP ζ p b := by
  unfold charP
  rw [← rpow_add]
  have ha0 : 0 ≤ a % (p : Int) := Int.emod_nonneg a (by omega)
  have hb0 : 0 ≤ b % (p : Int) := Int.emod_nonneg b (by omega)
  have hab0 : 0 ≤ (a + b) % (p : Int) := Int.emod_nonneg (a + b) (by omega)
  have h1 : (a % (p : Int) + b % (p : Int)) % (p : Int) = (a + b) % (p : Int) :=
    (Int.add_emod a b (p : Int)).symm
  have hcast : ((((a % (p : Int)).toNat + (b % (p : Int)).toNat) % p : Nat) : Int) =
               (a % (p : Int) + b % (p : Int)) % (p : Int) := by
    rw [Int.natCast_emod, Int.natCast_add, Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0]
  have hmod_nat : ((a % (p : Int)).toNat + (b % (p : Int)).toNat) % p = ((a + b) % (p : Int)).toNat := by
    have h2 : ((((a % (p : Int)).toNat + (b % (p : Int)).toNat) % p : Nat) : Int) = (a + b) % (p : Int) :=
      hcast.trans h1
    omega
  rw [← rpow_mod ζ p hp hζp ((a % (p : Int)).toNat + (b % (p : Int)).toNat), hmod_nat]

private theorem ringSum_erase_add {R α : Type} [CommRing R] [DecidableEq α]
    (l : List α) (a : α) (ha : a ∈ l) (f : α → R) :
    f a + ringSum (l.erase a) f = ringSum l f := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      simp [List.erase, ringSum]
    · have hne : (x == a) = false := beq_false_of_ne hxa
      have ha' : a ∈ xs := by
        rcases List.mem_cons.mp ha with rfl | h
        · exact absurd rfl hxa
        · exact h
      simp only [List.erase_cons, hne]
      change f a + (f x + ringSum (xs.erase a) f) = f x + ringSum xs f
      rw [← ih ha']; grind

private theorem ringSum_perm_of_nodup {R α : Type} [CommRing R] [DecidableEq α] :
    ∀ (l1 l2 : List α) (f : α → R),
      l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 ↔ x ∈ l2) →
      ringSum l1 f = ringSum l2 f
  | [], l2, f, _, _, hiff => by
    cases l2 with
    | nil => rfl
    | cons b bs =>
      have := (hiff b).mpr (List.mem_cons_self ..)
      simp at this
  | a :: xs, l2, f, hnd1, hnd2, hiff => by
    rcases List.nodup_cons.mp hnd1 with ⟨ha_not, hxs_nd⟩
    have ha2 : a ∈ l2 := (hiff a).mp (List.mem_cons_self ..)
    have hnd2' : (l2.erase a).Nodup := hnd2.erase a
    have hiff' : ∀ x, x ∈ xs ↔ x ∈ l2.erase a := by
      intro x
      constructor
      · intro hx
        have hne : x ≠ a := fun h => ha_not (h ▸ hx)
        have hx2 : x ∈ l2 := (hiff x).mp (List.mem_cons_of_mem a hx)
        exact (List.mem_erase_of_ne hne).mpr hx2
      · intro hx
        have hne : x ≠ a := fun h => by
          subst h; exact (hnd2.not_mem_erase) hx
        have hx2 : x ∈ l2 := List.mem_of_mem_erase hx
        rcases List.mem_cons.mp ((hiff x).mpr hx2) with rfl | hxs
        · exact absurd rfl hne
        · exact hxs
    have ih := ringSum_perm_of_nodup xs (l2.erase a) f hxs_nd hnd2' hiff'
    rw [← ringSum_erase_add l2 a ha2 f, ← ih]; rfl

private theorem list_nodup_map_inj {α β : Type} (l : List α) (g : α → β)
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, g x = g y → x = y) :
    (l.map g).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, hxs⟩
    refine List.nodup_cons.mpr ⟨?_, ih hxs (fun x hx y hy h => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) h)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hba⟩
    have := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hba
    exact ha (this ▸ hb)

private theorem nat_sub_dvd_of_mod_eq {a b p : Nat} (hle : a ≤ b) (h : a % p = b % p) :
    p ∣ b - a := by
  have ha := Nat.div_add_mod a p
  have hb := Nat.div_add_mod b p
  refine ⟨b / p - a / p, ?_⟩
  have hd : a / p ≤ b / p := Nat.div_le_div_right hle
  rw [Nat.mul_sub_left_distrib]
  omega

private theorem nat_coprime_mul_mod_inj (p c : Nat) (hcop : Nat.Coprime c p)
    {x y : Nat} (hx : x < p) (hy : y < p) (hmod : (x * c) % p = (y * c) % p) : x = y := by
  by_cases hxy : x ≤ y
  · have hdvd : p ∣ (y - x) * c := by
      have heq : (y - x) * c = y * c - x * c := Nat.sub_mul y x c
      have hle : x * c ≤ y * c := Nat.mul_le_mul_right c hxy
      rw [heq]; exact nat_sub_dvd_of_mod_eq hle hmod
    have hp_dvd : p ∣ y - x := (Nat.coprime_comm.mp hcop).dvd_of_dvd_mul_right hdvd
    rcases hp_dvd with ⟨k, hk⟩
    cases k with
    | zero => omega
    | succ k' =>
      have : p ≤ p * (k' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos k')
      omega
  · have hyx : y ≤ x := by omega
    have hdvd : p ∣ (x - y) * c := by
      have heq : (x - y) * c = x * c - y * c := Nat.sub_mul x y c
      have hle : y * c ≤ x * c := Nat.mul_le_mul_right c hyx
      rw [heq]; exact nat_sub_dvd_of_mod_eq hle hmod.symm
    have hp_dvd : p ∣ x - y := (Nat.coprime_comm.mp hcop).dvd_of_dvd_mul_right hdvd
    rcases hp_dvd with ⟨k, hk⟩
    cases k with
    | zero => omega
    | succ k' =>
      have : p ≤ p * (k' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos k')
      omega

private theorem nodup_subset_range_surj (p : Nat) (l : List Nat)
    (hnd : l.Nodup) (hlen : l.length = p) (hsub : ∀ x ∈ l, x < p) :
    ∀ k < p, k ∈ l := by
  intro k hk
  by_cases hmem : k ∈ l
  · exact hmem
  · exfalso
    let g : Nat → Nat := fun x => if x < k then x else x - 1
    have hlt : ∀ x ∈ l, g x < p - 1 := by
      intro x hx
      have hxp := hsub x hx
      have hxk : x ≠ k := fun h => hmem (h ▸ hx)
      dsimp only [g]; split <;> omega
    have hcard : p - 1 < l.length := by omega
    rcases list_pigeonhole (p - 1) l g hnd hlt hcard with
      ⟨a, ha, b, hb, hab, hgab⟩
    have hak : a ≠ k := fun h => hmem (h ▸ ha)
    have hbk : b ≠ k := fun h => hmem (h ▸ hb)
    dsimp only [g] at hgab
    split at hgab <;> split at hgab <;> omega

theorem charSum_1d_orthogonality {R : Type} [CommRing R] (ζ : R) (p : Nat) (a : Int)
    (hp : IsPrime p) (_hζp : rpow ζ p = 1)
    (hsum0 : ringSum (List.range p) (fun k => rpow ζ k) = 0) :
    ((p : Int) ∣ a → ringSum (List.range p) (fun y => charP ζ p ((y : Int) * a)) = natR p) ∧
    (¬ ((p : Int) ∣ a) → ringSum (List.range p) (fun y => charP ζ p ((y : Int) * a)) = 0) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  constructor
  · intro ⟨k, hk⟩
    have hconst : ∀ y ∈ List.range p, charP ζ p ((y : Int) * a) = 1 := by
      intro y _
      unfold charP
      have hmod : (((y : Int) * a) % (p : Int)).toNat = 0 := by
        rw [hk]
        have : ((y : Int) * ((p : Int) * k)) % (p : Int) = 0 := by
          have e : (y : Int) * ((p : Int) * k) = (p : Int) * ((y : Int) * k) := by grind
          rw [e]; exact Int.mul_emod_right (p : Int) ((y : Int) * k)
        omega
      rw [hmod]; rfl
    rw [ringSum_congr (List.range p) _ (fun _ => (1 : R)) hconst, ringSum_const, List.length_range]
    grind
  · intro hndvd
    let c : Nat := (a % (p : Int)).toNat
    have ha0 : 0 ≤ a % (p : Int) := Int.emod_nonneg a (by omega)
    have hc_pos : 0 < c := by
      have hne : a % (p : Int) ≠ 0 := fun h0' => hndvd (Int.dvd_of_emod_eq_zero h0')
      dsimp only [c]; omega
    have hc_lt : c < p := by
      have hlt := Int.emod_lt_of_pos a (show (0 : Int) < (p : Int) by omega)
      dsimp only [c]; omega
    have hcop : Nat.Coprime c p := by
      have hdvd_p : Nat.gcd c p ∣ p := Nat.gcd_dvd_right c p
      have hdvd_c : Nat.gcd c p ∣ c := Nat.gcd_dvd_left c p
      have hcases := hp.2 (Nat.gcd c p) hdvd_p
      rcases hcases with h1 | hp_eq
      · exact h1
      · exfalso
        rw [hp_eq] at hdvd_c
        have hle := Nat.le_of_dvd hc_pos hdvd_c
        omega
    have hrew : ∀ y ∈ List.range p, charP ζ p ((y : Int) * a) = rpow ζ ((y * c) % p) := by
      intro y _
      unfold charP
      congr 1
      have hc_eq : (c : Int) = a % (p : Int) := by dsimp only [c]; omega
      have h1 : ((y : Int) * a) % (p : Int) = ((y : Int) * (c : Int)) % (p : Int) := by
        rw [Int.mul_emod, Int.mul_emod (y : Int) (c : Int), hc_eq, Int.emod_emod]
      have h2 : (((y * c : Nat) % p : Nat) : Int) = ((y : Int) * (c : Int)) % (p : Int) := by
        rw [Int.natCast_emod, Int.natCast_mul]
      omega
    rw [ringSum_congr (List.range p) _ (fun y => rpow ζ ((y * c) % p)) hrew]
    let l' := (List.range p).map (fun y => (y * c) % p)
    have hnd' : l'.Nodup :=
      list_nodup_map_inj (List.range p) (fun y => (y * c) % p) List.nodup_range
        (fun x hx y hy hxy => nat_coprime_mul_mod_inj p c hcop (List.mem_range.mp hx) (List.mem_range.mp hy) hxy)
    have hlen' : l'.length = p := by simp [l']
    have hsub' : ∀ x ∈ l', x < p := by
      intro x hx; rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact Nat.mod_lt _ hp_pos
    have hiff : ∀ k, k ∈ l' ↔ k ∈ List.range p := by
      intro k
      constructor
      · intro hk; exact List.mem_range.mpr (hsub' k hk)
      · intro hk; exact nodup_subset_range_surj p l' hnd' hlen' hsub' k (List.mem_range.mp hk)
    rw [← ringSum_map (List.range p) (fun y => (y * c) % p) (fun k => rpow ζ k)]
    rw [ringSum_perm_of_nodup l' (List.range p) (fun k => rpow ζ k) hnd' List.nodup_range hiff]
    exact hsum0

def quad4Z (U : Fin 4 → Fin 4 → Int) (v : Fin 4 → Int) : Int :=
  v 0 * (U 0 0 * v 0 + U 0 1 * v 1 + U 0 2 * v 2 + U 0 3 * v 3) +
  v 1 * (U 1 0 * v 0 + U 1 1 * v 1 + U 1 2 * v 2 + U 1 3 * v 3) +
  v 2 * (U 2 0 * v 0 + U 2 1 * v 1 + U 2 2 * v 2 + U 2 3 * v 3) +
  v 3 * (U 3 0 * v 0 + U 3 1 * v 1 + U 3 2 * v 2 + U 3 3 * v 3)

private theorem quad4Z_linear (U1 U2 U3 : Fin 4 → Fin 4 → Int) (y z : Int) (v : Fin 4 → Int) :
    quad4Z (fun i j => U1 i j + y * U2 i j + z * U3 i j) v =
      quad4Z U1 v + y * quad4Z U2 v + z * quad4Z U3 v := by
  dsimp only [quad4Z]; grind

theorem case1_P0_averaging_exact_orthogonality_specZ {R : Type} [CommRing R]
    (ζ : R) (p : Nat) (U1 U2 U3 : Fin 4 → Fin 4 → Int) (v0 : Fin 4 → Int)
    (hp : IsPrime p) (hζp : rpow ζ p = 1)
    (hsum0 : ringSum (List.range p) (fun k => rpow ζ k) = 0) :
    let S_P0 := ringSum (List.range p) (fun y =>
      ringSum (List.range p) (fun z =>
        charP ζ p (quad4Z (fun i j => U1 i j + (y : Int) * U2 i j + (z : Int) * U3 i j) v0)))
    (((p : Int) ∣ quad4Z U2 v0 ∧ (p : Int) ∣ quad4Z U3 v0) →
      S_P0 = natR p * natR p * charP ζ p (quad4Z U1 v0)) ∧
    ((¬ ((p : Int) ∣ quad4Z U2 v0) ∨ ¬ ((p : Int) ∣ quad4Z U3 v0)) →
      S_P0 = 0) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hfact :
      ringSum (List.range p) (fun y =>
        ringSum (List.range p) (fun z =>
          charP ζ p (quad4Z (fun i j => U1 i j + (y : Int) * U2 i j + (z : Int) * U3 i j) v0))) =
      charP ζ p (quad4Z U1 v0) *
      ringSum (List.range p) (fun y => charP ζ p ((y : Int) * quad4Z U2 v0)) *
      ringSum (List.range p) (fun z => charP ζ p ((z : Int) * quad4Z U3 v0)) := by
    have hinner : ∀ y ∈ List.range p,
        ringSum (List.range p) (fun z =>
          charP ζ p (quad4Z (fun i j => U1 i j + (y : Int) * U2 i j + (z : Int) * U3 i j) v0)) =
        (charP ζ p (quad4Z U1 v0) * charP ζ p ((y : Int) * quad4Z U2 v0)) *
        ringSum (List.range p) (fun z => charP ζ p ((z : Int) * quad4Z U3 v0)) := by
      intro y _
      rw [← ringSum_mul_left]
      apply ringSum_congr
      intro z _
      rw [quad4Z_linear, charP_add ζ p hp_pos hζp, charP_add ζ p hp_pos hζp]
    rw [ringSum_congr (List.range p) _ _ hinner]
    rw [ringSum_mul_right, ringSum_mul_left]
  have h2 := charSum_1d_orthogonality ζ p (quad4Z U2 v0) hp hζp hsum0
  have h3 := charSum_1d_orthogonality ζ p (quad4Z U3 v0) hp hζp hsum0
  dsimp only
  rw [hfact]
  constructor
  · intro ⟨hd2, hd3⟩
    rw [h2.1 hd2, h3.1 hd3]; grind
  · intro hor
    rcases hor with hn2 | hn3
    · rw [h2.2 hn2]; grind
    · rw [h3.2 hn3]; grind

end ThirdIntersection.CharacterAverages
