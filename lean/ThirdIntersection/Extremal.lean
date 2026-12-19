import ThirdIntersection.Genus3SL3SL4CuspCuttingSpecZ

namespace ThirdIntersection.Extremal
open ThirdIntersection.Genus3SL3SL4CuspCuttingSpecZ

def at_gaps (w : Int × Int × Int × Int × Int) : Int :=
  2*(w.1+w.2.1+w.2.2.1)

theorem maximum_weights :
    let v := weight30_12.toList.map (fun w => 12+at_gaps w)
    (List.range 30).filter (fun i => v[i]! < 0) = [0,1,2,3,10] ∧
    (v.filter (· == 0)).length = 10 ∧
    (v.map (max 0)).sum + at_gaps haar5_12 = 12*28 := by decide

theorem maximum_net (x y z : Int) :
    symDet4 z y 0 0 x z 0 x y (x+y) =
      (x*z-y^2)*(x^2+x*y-y^2)-z^3*(x+y) := by
  unfold symDet4 det3
  grind

def quartic (t x y z : Int) := t*x^2*y*z-x^3*z-y^3*x-z^3*y

theorem universal_net (t x y z : Int) :
    symDet4 (t*x) x y z y 0 0 z 0 x = quartic t x y z ∧
    quartic t x y z + 2*x*(2*t*x*y*z-3*x^2*z-y^3) -
      y*(t*x^2*z-3*y^2*x-z^3) = 4*t*x^2*y*z-7*x^3*z := by
  unfold symDet4 det3 quartic
  grind

theorem shell_sum (f : Nat → Nat) (C N : Nat)
    (h : ∀ i, i < N → 4^i * f i ≤ C) :
    (List.range N |>.map f).sum ≤ 2*C := by
  suffices 4^N * (List.range N |>.map f).sum + 2*C ≤ 4^N * (2*C) by
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ _) this)
      (Nat.pow_pos (by decide))
  induction N with
  | zero => simp
  | succ n ih =>
    have prev := Nat.mul_le_mul_left 4 (ih fun i hi => h i (by omega))
    have last := Nat.mul_le_mul_left 4 (h n (by omega))
    rw [List.range_succ, List.map_append, List.sum_append, Nat.pow_succ]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    grind

end ThirdIntersection.Extremal
