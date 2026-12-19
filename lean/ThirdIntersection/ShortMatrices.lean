import ThirdIntersection.PrimeCounts

namespace ThirdIntersection.ShortMatrices

open Lean.Grind

section CommRingSection

variable {R : Type} [CommRing R]

def det3R (a b c d e f g h i : R) : R :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

def det4R (m00 m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m30 m31 m32 m33 : R) : R :=
  m00 * det3R m11 m12 m13 m21 m22 m23 m31 m32 m33 -
  m01 * det3R m10 m12 m13 m20 m22 m23 m30 m32 m33 +
  m02 * det3R m10 m11 m13 m20 m21 m23 m30 m31 m33 -
  m03 * det3R m10 m11 m12 m20 m21 m22 m30 m31 m32

def pmEntry (p a b c e1 e2 e3 e4 f1 f2 f3 : R) : Fin 4 → Fin 4 → R
  | 0, 0 => p * p * a
  | 0, 1 => p * p * b
  | 0, 2 => p * e1
  | 0, 3 => p * e2
  | 1, 0 => p * p * b
  | 1, 1 => p * p * c
  | 1, 2 => p * e3
  | 1, 3 => p * e4
  | 2, 0 => p * e1
  | 2, 1 => p * e3
  | 2, 2 => f1
  | 2, 3 => f2
  | 3, 0 => p * e2
  | 3, 1 => p * e4
  | 3, 2 => f2
  | 3, 3 => f3

def remIdx (del : Fin 4) : Fin 3 → Fin 4
  | 0 => if del = 0 then 1 else 0
  | 1 => if del = 0 then 2 else if del = 1 then 2 else 1
  | 2 => if del = 3 then 2 else 3

def pmMinor3 (p a b c e1 e2 e3 e4 f1 f2 f3 : R) (delR delC : Fin 4) : R :=
  let M := pmEntry p a b c e1 e2 e3 e4 f1 f2 f3
  let r := remIdx delR
  let col := remIdx delC
  det3R (M (r 0) (col 0)) (M (r 0) (col 1)) (M (r 0) (col 2))
        (M (r 1) (col 0)) (M (r 1) (col 1)) (M (r 1) (col 2))
        (M (r 2) (col 0)) (M (r 2) (col 1)) (M (r 2) (col 2))

theorem adapted_minors
    (p a b c e1 e2 e3 e4 f1 f2 f3 : R) :
    (∀ delR delC : Fin 4, ∃ q : R, pmMinor3 p a b c e1 e2 e3 e4 f1 f2 f3 delR delC = (p * p) * q) ∧
    (∃ q4 : R,
      let M := pmEntry p a b c e1 e2 e3 e4 f1 f2 f3
      det4R (M 0 0) (M 0 1) (M 0 2) (M 0 3)
            (M 1 0) (M 1 1) (M 1 2) (M 1 3)
            (M 2 0) (M 2 1) (M 2 2) (M 2 3)
            (M 3 0) (M 3 1) (M 3 2) (M 3 3) = (p * p * p * p) * q4) := by
  constructor
  · intro delR delC
    match delR, delC with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      exact ⟨c * (f1 * f3 - f2 * f2) - e3 * (e3 * f3 - e4 * f2) + e4 * (e3 * f2 - e4 * f1), by
        simp only [pmMinor3, pmEntry, remIdx, det3R]; grind⟩
    | ⟨0, _⟩, ⟨1, _⟩ =>
      exact ⟨b * (f1 * f3 - f2 * f2) - e3 * (e1 * f3 - e2 * f2) + e4 * (e1 * f2 - e2 * f1), by
        simp only [pmMinor3, pmEntry, remIdx, det3R]; grind⟩
    | ⟨0, _⟩, ⟨2, _⟩ =>
      exact ⟨p * (b * (e3 * f3 - e4 * f2) - c * (e1 * f3 - e2 * f2) + e4 * (e1 * e4 - e2 * e3)), by
        simp only [pmMinor3, pmEntry, remIdx, det3R]; grind⟩
    | ⟨0, _⟩, ⟨3, _⟩ =>
      exact ⟨p * (b * (e3 * f2 - e4 * f1) - c * (e1 * f2 - e2 * f1) + e3 * (e1 * e4 - e2 * e3)), by
        simp only [pmMinor3, pmEntry, remIdx, det3R]; grind⟩
    | ⟨1, _⟩, ⟨0, _⟩ =>
      exact ⟨b * (f1 * f3 - f2 * f2) - e1 * (e3 * f3 - e4 * f2) + e2 * (e3 * f2 - e4 * f1), by
        simp only [pmMinor3, pmEntry, remIdx, det3R]; grind⟩
    | ⟨1, _⟩, ⟨1, _⟩ =>
      exact ⟨a * (f1 * f3 - f2 * f2) - e1 * (e1 * f3 - e2 * f2) + e2 * (e1 * f2 - e2 * f1), by
        simp only [pmMinor3, pmEntry, remIdx, det3R]; grind⟩
    | ⟨1, _⟩, ⟨2, _⟩ =>
      exact ⟨p * (a * (e3 * f3 - e4 * f2) - b * (e1 * f3 - e2 * f2) + e2 * (e1 * e4 - e2 * e3)), by
        simp only [pmMinor3, pmEntry, remIdx, det3R]; grind⟩
    | ⟨1, _⟩, ⟨3, _⟩ =>
      exact ⟨p * (a * (e3 * f2 - e4 * f1) - b * (e1 * f2 - e2 * f1) + e1 * (e1 * e4 - e2 * e3)), by
        simp only [pmMinor3, pmEntry, remIdx, det3R]; grind⟩
    | ⟨2, _⟩, ⟨0, _⟩ =>
      exact ⟨p * (b * (e3 * f3 - e4 * f2) - e1 * (c * f3 - e4 * e4) + e2 * (c * f2 - e3 * e4)), by
        simp only [pmMinor3, pmEntry, remIdx, det3R]; grind⟩
    | ⟨2, _⟩, ⟨1, _⟩ =>
      exact ⟨p * (a * (e3 * f3 - e4 * f2) - e1 * (b * f3 - e2 * e4) + e2 * (b * f2 - e2 * e3)), by
        simp only [pmMinor3, pmEntry, remIdx, det3R]; grind⟩
    | ⟨2, _⟩, ⟨2, _⟩ =>
      exact ⟨p * p * (a * (c * f3 - e4 * e4) - b * (b * f3 - e2 * e4) + e2 * (b * e4 - c * e2)), by
        simp only [pmMinor3, pmEntry, remIdx, det3R]; grind⟩
    | ⟨2, _⟩, ⟨3, _⟩ =>
      exact ⟨p * p * (a * (c * f2 - e3 * e4) - b * (b * f2 - e2 * e3) + e1 * (b * e4 - c * e2)), by
        simp only [pmMinor3, pmEntry, remIdx, det3R]; grind⟩
    | ⟨3, _⟩, ⟨0, _⟩ =>
      exact ⟨p * (b * (e3 * f2 - e4 * f1) - e1 * (c * f2 - e3 * e4) + e2 * (c * f1 - e3 * e3)), by
        simp only [pmMinor3, pmEntry, remIdx, det3R]; grind⟩
    | ⟨3, _⟩, ⟨1, _⟩ =>
      exact ⟨p * (a * (e3 * f2 - e4 * f1) - e1 * (b * f2 - e1 * e4) + e2 * (b * f1 - e1 * e3)), by
        simp only [pmMinor3, pmEntry, remIdx, det3R]; grind⟩
    | ⟨3, _⟩, ⟨2, _⟩ =>
      exact ⟨p * p * (a * (c * f2 - e3 * e4) - b * (b * f2 - e1 * e4) + e2 * (b * e3 - c * e1)), by
        simp only [pmMinor3, pmEntry, remIdx, det3R]; grind⟩
    | ⟨3, _⟩, ⟨3, _⟩ =>
      exact ⟨p * p * (a * (c * f1 - e3 * e3) - b * (b * f1 - e1 * e3) + e1 * (b * e3 - c * e1)), by
        simp only [pmMinor3, pmEntry, remIdx, det3R]; grind⟩
  · dsimp only
    simp only [pmEntry, det4R, det3R]
    refine ⟨a * (c * (f1 * f3 - f2 * f2) - e3 * (e3 * f3 - e4 * f2) + e4 * (e3 * f2 - e4 * f1))
          - b * (b * (f1 * f3 - f2 * f2) - e3 * (e1 * f3 - e2 * f2) + e4 * (e1 * f2 - e2 * f1))
          + e1 * (b * (e3 * f3 - e4 * f2) - c * (e1 * f3 - e2 * f2) + e4 * (e1 * e4 - e2 * e3))
          - e2 * (b * (e3 * f2 - e4 * f1) - c * (e1 * f2 - e2 * f1) + e3 * (e1 * e4 - e2 * e3)), ?_⟩
    grind

end CommRingSection

theorem primal_excision_forces_zero_minor
    (m : Int) (p d L : Nat)
    (hbound : m.natAbs ≤ 108 * d ^ 3 * L ^ 3)
    (hdvd : ((p ^ 2 : Nat) : Int) ∣ m)
    (hlt : 108 * d ^ 3 * L ^ 3 < p ^ 2) :
    m = 0 := by
  obtain ⟨k, hk⟩ := hdvd
  have habs : m.natAbs = p ^ 2 * k.natAbs := by
    rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
  have hk0 : k.natAbs = 0 := by
    by_cases h : k.natAbs = 0
    · exact h
    · have hge : p ^ 2 ≤ p ^ 2 * k.natAbs := by
        calc p ^ 2 = p ^ 2 * 1 := (Nat.mul_one _).symm
        _ ≤ p ^ 2 * k.natAbs := Nat.mul_le_mul_left _ (by omega)
      omega
  have hk_int : k = 0 := Int.natAbs_eq_zero.mp hk0
  rw [hk, hk_int, Int.mul_zero]

section CommRingSection

variable {R : Type} [CommRing R]

def detSym3 (w11 w12 w13 w22 w23 w33 : R) : R :=
  w11 * (w22 * w33 - w23 * w23)
  - w12 * (w12 * w33 - w23 * w13)
  + w13 * (w12 * w23 - w22 * w13)

def quadAdjSym3 (w11 w12 w13 w22 w23 w33 v1 v2 v3 : R) : R :=
  let c11 := w22 * w33 - w23 * w23
  let c22 := w11 * w33 - w13 * w13
  let c33 := w11 * w22 - w12 * w12
  let c12 := -(w12 * w33 - w23 * w13)
  let c13 := w12 * w23 - w22 * w13
  let c23 := -(w11 * w23 - w12 * w13)
  c11 * v1 * v1 + c22 * v2 * v2 + c33 * v3 * v3
  + (1 + 1) * (c12 * v1 * v2 + c13 * v1 * v3 + c23 * v2 * v3)

theorem sym3_matrix_det_lemma_specZ (α β w11 w12 w13 w22 w23 w33 v1 v2 v3 : R) :
    detSym3 (α * w11 + β * v1 * v1) (α * w12 + β * v1 * v2) (α * w13 + β * v1 * v3)
            (α * w22 + β * v2 * v2) (α * w23 + β * v2 * v3) (α * w33 + β * v3 * v3) =
    α * α * (α * detSym3 w11 w12 w13 w22 w23 w33 + β * quadAdjSym3 w11 w12 w13 w22 w23 w33 v1 v2 v3) := by
  unfold detSym3 quadAdjSym3
  grind

theorem m1_rank1_decomp_entry_specZ (aA aB lam f_ij uAi uAj uBi uBj : R) :
    let a0 := aA + lam * aB
    let u0i := uAi + lam * uBi
    let u0j := uAj + lam * uBj
    let vi := aB * uAi - aA * uBi
    let vj := aB * uAj - aA * uBj
    let m1 := -(a0 * a0) * f_ij + (aA + (1 + 1) * lam * aB) * u0i * u0j
              - lam * a0 * (u0i * uBj + uBi * u0j)
    let wij := -(aB * aB) * f_ij + aB * (uAi * uBj + uBi * uAj) - aA * uBi * uBj
    aB * aB * m1 = a0 * a0 * wij + ((1 + 1) * a0 - aA) * vi * vj := by
  grind

theorem m1_aB_zero_decomp_entry_specZ (aA lam f_ij uAi uAj uBi uBj : R) :
    let u0i := uAi + lam * uBi
    let u0j := uAj + lam * uBj
    let m1 := -(aA * aA) * f_ij + aA * u0i * u0j - lam * aA * (u0i * uBj + uBi * u0j)
    let w0ij := uAi * uAj - aA * f_ij
    m1 = aA * (w0ij - lam * lam * uBi * uBj) := by
  grind

theorem pencil_determinant_and_cross_term
    (aA aB lam f11 f12 f13 f22 f23 f33 uA1 uA2 uA3 uB1 uB2 uB3 : R)
    (dA1 dA2 dA3 dB1 dB2 dB3 t1 t2 : R) :
    (let a0 := aA + lam * aB
     let u01 := uA1 + lam * uB1
     let u02 := uA2 + lam * uB2
     let u03 := uA3 + lam * uB3
     let v1 := aB * uA1 - aA * uB1
     let v2 := aB * uA2 - aA * uB2
     let v3 := aB * uA3 - aA * uB3
     let m := fun f ui uj bi bj =>
       aB * aB * (-(a0 * a0) * f + (aA + (1 + 1) * lam * aB) * ui * uj - lam * a0 * (ui * bj + bi * uj))
     let w := fun f ai aj bi bj =>
       -(aB * aB) * f + aB * (ai * bj + bi * aj) - aA * bi * bj
     let w11 := w f11 uA1 uA1 uB1 uB1
     let w12 := w f12 uA1 uA2 uB1 uB2
     let w13 := w f13 uA1 uA3 uB1 uB3
     let w22 := w f22 uA2 uA2 uB2 uB2
     let w23 := w f23 uA2 uA3 uB2 uB3
     let w33 := w f33 uA3 uA3 uB3 uB3
     detSym3 (m f11 u01 u01 uB1 uB1) (m f12 u01 u02 uB1 uB2) (m f13 u01 u03 uB1 uB3)
             (m f22 u02 u02 uB2 uB2) (m f23 u02 u03 uB2 uB3) (m f33 u03 u03 uB3 uB3) =
     (a0 * a0) * (a0 * a0) *
       (a0 * a0 * detSym3 w11 w12 w13 w22 w23 w33 +
        ((1 + 1) * a0 - aA) * quadAdjSym3 w11 w12 w13 w22 w23 w33 v1 v2 v3)) ∧
    (let p1 := dA1 + lam * dB1
     let p2 := dA2 + lam * dB2
     let p3 := dA3 + lam * dB3
     let q := p1 * p3 - p2 * p2
     let ab11 := p3 * dB1 - p2 * dB2
     let ab12 := p3 * dB2 - p2 * dB3
     let ab21 := -p2 * dB1 + p1 * dB2
     let ab22 := -p2 * dB2 + p1 * dB3
     let c11 := ab11 * p3 - ab12 * p2
     let c12 := -ab11 * p2 + ab12 * p1
     let c21 := ab21 * p3 - ab22 * p2
     let c22 := -ab21 * p2 + ab22 * p1
     let s := lam * (t2 - lam * t1)
     let m11 := t2 * q * p3 - s * c11
     let m12 := t2 * q * (-p2) - s * c12
     let m21 := t2 * q * (-p2) - s * c21
     let m22 := t2 * q * p1 - s * c22
     let dm11 := p1 * m11 + p2 * m21
     let dm12 := p1 * m12 + p2 * m22
     let dm21 := p2 * m11 + p3 * m21
     let dm22 := p2 * m12 + p3 * m22
     let r11 := dm11 * p1 + dm12 * p2
     let r12 := dm11 * p2 + dm12 * p3
     let r21 := dm21 * p1 + dm22 * p2
     let r22 := dm21 * p2 + dm22 * p3
     r11 = q * q * (t2 * dA1 + lam * lam * t1 * dB1) ∧
     r12 = q * q * (t2 * dA2 + lam * lam * t1 * dB2) ∧
     r21 = q * q * (t2 * dA2 + lam * lam * t1 * dB2) ∧
     r22 = q * q * (t2 * dA3 + lam * lam * t1 * dB3)) := by
  constructor
  · have h11 := m1_rank1_decomp_entry_specZ aA aB lam f11 uA1 uA1 uB1 uB1
    have h12 := m1_rank1_decomp_entry_specZ aA aB lam f12 uA1 uA2 uB1 uB2
    have h13 := m1_rank1_decomp_entry_specZ aA aB lam f13 uA1 uA3 uB1 uB3
    have h22 := m1_rank1_decomp_entry_specZ aA aB lam f22 uA2 uA2 uB2 uB2
    have h23 := m1_rank1_decomp_entry_specZ aA aB lam f23 uA2 uA3 uB2 uB3
    have h33 := m1_rank1_decomp_entry_specZ aA aB lam f33 uA3 uA3 uB3 uB3
    have hd := sym3_matrix_det_lemma_specZ ((aA + lam * aB) * (aA + lam * aB))
      ((1 + 1) * (aA + lam * aB) - aA)
      (-(aB * aB) * f11 + aB * (uA1 * uB1 + uB1 * uA1) - aA * uB1 * uB1)
      (-(aB * aB) * f12 + aB * (uA1 * uB2 + uB1 * uA2) - aA * uB1 * uB2)
      (-(aB * aB) * f13 + aB * (uA1 * uB3 + uB1 * uA3) - aA * uB1 * uB3)
      (-(aB * aB) * f22 + aB * (uA2 * uB2 + uB2 * uA2) - aA * uB2 * uB2)
      (-(aB * aB) * f23 + aB * (uA2 * uB3 + uB2 * uA3) - aA * uB2 * uB3)
      (-(aB * aB) * f33 + aB * (uA3 * uB3 + uB3 * uA3) - aA * uB3 * uB3)
      (aB * uA1 - aA * uB1) (aB * uA2 - aA * uB2) (aB * uA3 - aA * uB3)
    dsimp only at h11 h12 h13 h22 h23 h33 ⊢
    rw [h11, h12, h13, h22, h23, h33]
    exact hd
  · refine ⟨by grind, by grind, by grind, by grind⟩

end CommRingSection

theorem index_and_zero_pivot
    (p m I r : Nat) (hm : 1 ≤ m) (hr_pos : 1 ≤ r) (hr_le : r ≤ p ^ 2) (hLag : I * r = p ^ (2 * m))
    (q a0 u lam ai bi ci : Int) (hq : 1 ≤ q)
    (hinv : q ∣ (u * a0 - 1))
    (hb0 : q ∣ (a0 * lam))
    (hbi : q ∣ (bi - ai * lam))
    (hci : q ∣ (ci - ai * lam * lam))
    (hbi_lo : -q < bi) (hbi_hi : bi < q)
    (hci_lo : -q < ci) (hci_hi : ci < q) :
    p ^ (2 * m - 2) ≤ I ∧ bi = 0 ∧ ci = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · -- I * p^2 ≥ I * r = p^{2m} = p^{2m-2} * p^2
    have hsplit : p ^ (2 * m) = p ^ (2 * m - 2) * p ^ 2 := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hmul_le : p ^ (2 * m - 2) * p ^ 2 ≤ I * p ^ 2 := by
      rw [← hsplit, ← hLag]
      exact Nat.mul_le_mul_left I hr_le
    have hp2_pos : 0 < p ^ 2 := Nat.lt_of_lt_of_le (Nat.zero_lt_one) (Nat.le_trans hr_pos hr_le)
    exact Nat.le_of_mul_le_mul_right hmul_le hp2_pos
  · -- q ∣ lam, hence q ∣ bi, hence bi = 0
    rcases hinv with ⟨k1, hk1⟩
    rcases hb0 with ⟨k2, hk2⟩
    rcases hbi with ⟨k3, hk3⟩
    have hqlam : q ∣ lam := ⟨u * k2 - k1 * lam, by grind⟩
    rcases hqlam with ⟨kl, hkl⟩
    have hqbi : q ∣ bi := ⟨k3 + ai * kl, by grind⟩
    rcases hqbi with ⟨kb, hkb⟩
    have hkb0 : kb = 0 := by
      have htri : kb = 0 ∨ 1 ≤ kb ∨ kb ≤ -1 := by omega
      rcases htri with h0 | hpos | hneg
      · exact h0
      · have : q ≤ q * kb := by
          have := Int.mul_le_mul_of_nonneg_left hpos (by omega : 0 ≤ q)
          simpa using this
        omega
      · have : q * kb ≤ -q := by
          have := Int.mul_le_mul_of_nonneg_left hneg (by omega : 0 ≤ q)
          simpa using this
        omega
    rw [hkb0] at hkb; omega
  · rcases hinv with ⟨k1, hk1⟩
    rcases hb0 with ⟨k2, hk2⟩
    rcases hci with ⟨k4, hk4⟩
    have hqlam : q ∣ lam := ⟨u * k2 - k1 * lam, by grind⟩
    rcases hqlam with ⟨kl, hkl⟩
    have hqci : q ∣ ci := ⟨k4 + ai * kl * lam, by grind⟩
    rcases hqci with ⟨kc, hkc⟩
    have hkc0 : kc = 0 := by
      have htri : kc = 0 ∨ 1 ≤ kc ∨ kc ≤ -1 := by omega
      rcases htri with h0 | hpos | hneg
      · exact h0
      · have : q ≤ q * kc := by
          have := Int.mul_le_mul_of_nonneg_left hpos (by omega : 0 ≤ q)
          simpa using this
        omega
      · have : q * kc ≤ -q := by
          have := Int.mul_le_mul_of_nonneg_left hneg (by omega : 0 ≤ q)
          simpa using this
        omega
    rw [hkc0] at hkc; omega

def netGitWeight (a0 a1 a2 b0 b1 b2 b3 : Int) : Int :=
  2 * (a0 + a1 + a2) + 3 * (b0 + b1 + b2 + b3)

def pencilGitWeight (a0 a1 b0 b1 b2 : Int) : Int :=
  3 * (a0 + a1) + 4 * (b0 + b1 + b2)

theorem line_weight
    (a0 a1 a2 b0 b1 b2 b3 : Int)
    (h023 : 0 ≤ a0 + b2 + b3)
    (h103 : 0 ≤ a1 + b0 + b3) (h112 : 0 ≤ a1 + b1 + b2)
    (h201 : 0 ≤ a2 + b0 + b1) :
    0 ≤ netGitWeight a0 a1 a2 b0 b1 b2 b3 := by
  have hcert :
      netGitWeight a0 a1 a2 b0 b1 b2 b3 =
        2 * (a0 + b2 + b3) + (a1 + b0 + b3) + (a1 + b1 + b2) + 2 * (a2 + b0 + b1) := by
    unfold netGitWeight
    grind
  omega

theorem plane_weight
    (a0 a1 a2 b0 b1 b2 b3 : Int)
    (h022 : 0 ≤ a0 + 2 * b2) (h033 : 0 ≤ a0 + 2 * b3)
    (h111 : 0 ≤ a1 + 2 * b1) (h133 : 0 ≤ a1 + 2 * b3)
    (h200 : 0 ≤ a2 + 2 * b0) (h233 : 0 ≤ a2 + 2 * b3) :
    0 ≤ netGitWeight a0 a1 a2 b0 b1 b2 b3 := by
  have hcert :
      2 * netGitWeight a0 a1 a2 b0 b1 b2 b3 =
        3 * (a0 + 2 * b2) + (a0 + 2 * b3) +
        3 * (a1 + 2 * b1) + (a1 + 2 * b3) +
        3 * (a2 + 2 * b0) + (a2 + 2 * b3) := by
    unfold netGitWeight
    grind
  omega

theorem pencil_weight :
    ∃ (a0 a1 b0 b1 b2 : Int),
      0 ≤ a0 + 2 * b0 + 2 ∧
      0 ≤ a0 + b0 + b1 + 1 ∧ 0 ≤ a0 + b0 + b2 + 1 ∧
      0 ≤ a0 + 2 * b1 ∧ 0 ≤ a0 + b1 + b2 ∧ 0 ≤ a0 + 2 * b2 ∧
      0 ≤ a1 + 2 * b0 + 1 ∧
      0 ≤ a1 + b0 + b1 ∧ 0 ≤ a1 + b0 + b2 ∧
      0 ≤ a1 + 2 * b1 ∧ 0 ≤ a1 + b1 + b2 ∧ 0 ≤ a1 + 2 * b2 ∧
      pencilGitWeight a0 a1 b0 b1 b2 = -1 := by
  refine ⟨0, 1, -1, 0, 0, ?_⟩
  unfold pencilGitWeight
  omega

theorem plane_mark_nonsplit_pencil_det :
    ∀ {K : Type} [Lean.Grind.Field K], (∀ x : K, x * x ≠ -1) → (∀ x : K, x * x ≠ 2) →
    ∀ s t : K, (s ≠ 0 ∨ t ≠ 0) → ∀ z : K,
      (s * (-s) - (-t) * (-t)) * ((t-s) * (s-t) - (s+t) * (s+t)) ≠ z * z := by
  intro K _ hn ht s t h z heq
  have hd : s * s + t * t ≠ 0 := by
    intro hz
    rcases h with hs | ht'
    · have hi := Lean.Grind.Field.mul_inv_cancel hs
      exact hn (t * s⁻¹) (by grind)
    · have hi := Lean.Grind.Field.mul_inv_cancel ht'
      exact hn (s * t⁻¹) (by grind)
  have hi := Lean.Grind.Field.mul_inv_cancel hd
  have hh : z * z = 2 * (s * s + t * t) * (s * s + t * t) := by grind
  exact ht (z * (s * s + t * t)⁻¹) (by grind)

theorem line_height_exponents :
    ∀ a d : Int, 0 < d → 2*d ≤ a → 10*a ≤ 31*d →
    let h := 3*a - 2*d
    let m := max (-6*d) (max (12*a - 38*d) (30*a - 92*d))
    42*h - 324*d < 6*m ∧ 36*a + 28*h - 324*d < 6*m ∧
    72*a + 6*h - 324*d < 6*m ∧ 32*a - 100*d < m ∧ 14*a - 46*d < m ∧
    12*a - 38*d ≤ m ∧ 30*a - 92*d ≤ m := by
  intro a d hd ha hb
  dsimp
  omega

theorem plane_cutoff_exponents :
    ∀ a d : Int, 0 < d → d ≤ a → 2*a ≤ 5*d →
    let m := max (-2*d) (5*a - 12*d)
    24*a - 60*d < m ∧ 19*a - 48*d < m ∧ 12*a - 30*d < m ∧
    14*a - 36*d < m ∧ 8*a - 20*d < m ∧ 10*a - 26*d < m ∧
    14*a - 36*d < 3*m ∧ 13*a - 36*d < 3*m ∧
    7*a - 24*d < 2*m ∧ 25*a - 72*d < 6*m ∧
    2*a - 6*d ≤ m := by
  intro a d hd ha hb
  dsimp
  omega

set_option exponentiation.threshold 512 in
theorem occupied_prime_second_moment_floor :
    ∀ (counts : List Nat) (L P D : Nat),
    L ^ 24 ≤ (counts.filter fun n => decide (P ≤ n)).length →
    L ^ 46 ≤ (D * P) ^ 15 →
    L ^ 2 * (L ^ 30) ^ 15 ≤ (D ^ 2 * (counts.map fun n => n ^ 2).sum) ^ 15 := by
  intro counts L P D many primes
  have h := Nat.le_trans (Nat.mul_le_mul_right (P ^ 2) many)
    (ThirdIntersection.PrimeCounts.large_values counts P 2)
  calc
    L ^ 2 * (L ^ 30) ^ 15 = (L ^ 24) ^ 15 * (L ^ 46) ^ 2 := by
      simp only [← Nat.pow_mul, ← Nat.pow_add]
    _ ≤ (L ^ 24) ^ 15 * ((D * P) ^ 15) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left primes _)
    _ = (D ^ 2 * (L ^ 24 * P ^ 2)) ^ 15 := by
      simp only [Nat.mul_pow, ← Nat.pow_mul]
      ac_rfl
    _ ≤ _ := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) _

end ThirdIntersection.ShortMatrices
