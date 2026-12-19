import ThirdIntersection.CharacterAverages

namespace ThirdIntersection.FinitePoisson

open Lean.Grind
open ThirdIntersection.CharacterAverages

private theorem rsum_swap {R α β : Type} [CommRing R] (la : List α) (lb : List β) (f : α → β → R) :
    ringSum la (fun a => ringSum lb (fun b => f a b)) =
    ringSum lb (fun b => ringSum la (fun a => f a b)) := by
  induction la with
  | nil =>
    simp only [ringSum]
    induction lb with
    | nil => rfl
    | cons b bs ihb => simp only [ringSum, ← ihb]; grind
  | cons a as iha =>
    simp only [ringSum, iha]
    have hadd : ∀ (l : List β) (g1 g2 : β → R),
        ringSum l g1 + ringSum l g2 = ringSum l (fun b => g1 b + g2 b) := by
      intro l g1 g2
      induction l with
      | nil => simp [ringSum]; grind
      | cons b bs ih => simp only [ringSum, ← ih]; grind
    exact hadd lb (fun b => f a b) (fun b => ringSum as (fun x => f x b))

private theorem rsum_mul_left_local {R α : Type} [CommRing R] (l : List α) (c : R) (f : α → R) :
    ringSum l (fun x => c * f x) = c * ringSum l f := by
  induction l with
  | nil => simp [ringSum]; grind
  | cons a xs ih => simp only [ringSum, ih]; grind

private theorem rsum_congr_local {R α : Type} [CommRing R] (l : List α) (f g : α → R)
    (h : ∀ x ∈ l, f x = g x) : ringSum l f = ringSum l g := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [ringSum]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem rsum_filter_indicator {R α : Type} [CommRing R] (l : List α) (p : α → Bool) (f : α → R) :
    ringSum l (fun x => if p x then f x else 0) = ringSum (l.filter p) f := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [ringSum, List.filter_cons]
    cases hpa : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]; grind
    · simp only [↓reduceIte, ringSum, ih]

theorem finite_group_poisson_summation_specZ {R G : Type} [CommRing R]
    (Glist : List G) (inH : G → Bool) (Hperp : List G)
    (f : G → R) (χ : G → G → R)
    (horth : ∀ x ∈ Glist, ringSum Hperp (fun u => χ x u) = if inH x then natR Hperp.length else 0) :
    natR (R := R) Hperp.length * ringSum (Glist.filter inH) f =
      ringSum Hperp (fun u => ringSum Glist (fun x => f x * χ x u)) := by
  rw [rsum_swap]
  have h1 : ringSum Glist (fun x => ringSum Hperp (fun u => f x * χ x u)) =
            ringSum Glist (fun x => if inH x then natR (R := R) Hperp.length * f x else 0) := by
    apply rsum_congr_local
    intro x hx
    rw [rsum_mul_left_local, horth x hx]
    cases inH x
    · simp only [Bool.false_eq_true, ↓reduceIte]; grind
    · simp only [↓reduceIte]; grind
  rw [h1, rsum_filter_indicator, rsum_mul_left_local]

end ThirdIntersection.FinitePoisson
