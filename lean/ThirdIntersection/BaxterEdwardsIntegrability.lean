import ThirdIntersection.EdwardsSklyaninQ4

namespace ThirdIntersection.BaxterEdwards

set_option maxHeartbeats 1200000

set_option linter.unusedSimpArgs false

open ThirdIntersection.EdwardsQ4

theorem forall_fin4 {P : Fin 4 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩)
    (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩) :
    ∀ i : Fin 4, P i := by
  intro ⟨n, hn⟩
  match n with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | _ + 4 => omega

theorem forall_fin8 {P : Fin 8 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩)
    (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩)
    (h4 : P ⟨4, by decide⟩) (h5 : P ⟨5, by decide⟩)
    (h6 : P ⟨6, by decide⟩) (h7 : P ⟨7, by decide⟩) :
    ∀ i : Fin 8, P i := by
  intro ⟨n, hn⟩
  match n with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | 6 => exact h6
  | 7 => exact h7
  | _ + 8 => omega

abbrev Mat4 := Fin 4 → Fin 4 → Int

abbrev Mat8 := Fin 8 → Fin 8 → Int

def mat4Mul (A B : Mat4) : Mat4 := fun i j =>
  A i ⟨0, by decide⟩ * B ⟨0, by decide⟩ j +
  A i ⟨1, by decide⟩ * B ⟨1, by decide⟩ j +
  A i ⟨2, by decide⟩ * B ⟨2, by decide⟩ j +
  A i ⟨3, by decide⟩ * B ⟨3, by decide⟩ j

def mat4Scale (k : Int) (A : Mat4) : Mat4 := fun i j => k * A i j

def mat8Mul (A B : Mat8) : Mat8 := fun i j =>
  A i ⟨0, by decide⟩ * B ⟨0, by decide⟩ j +
  A i ⟨1, by decide⟩ * B ⟨1, by decide⟩ j +
  A i ⟨2, by decide⟩ * B ⟨2, by decide⟩ j +
  A i ⟨3, by decide⟩ * B ⟨3, by decide⟩ j +
  A i ⟨4, by decide⟩ * B ⟨4, by decide⟩ j +
  A i ⟨5, by decide⟩ * B ⟨5, by decide⟩ j +
  A i ⟨6, by decide⟩ * B ⟨6, by decide⟩ j +
  A i ⟨7, by decide⟩ * B ⟨7, by decide⟩ j

def baxterR (al de : Int) (P : Pt4) : Mat4 := fun i j =>
  match i.val, j.val with
  | 0, 0 => P.y      | 0, 3 => de * P.t
  | 1, 1 => al * P.x | 1, 2 => P.z
  | 2, 1 => P.z      | 2, 2 => al * P.x
  | 3, 0 => de * P.t | 3, 3 => P.y
  | _, _ => 0

def embed12 (M : Mat4) : Mat8 := fun i j =>
  if i.val % 2 == j.val % 2 then
    M ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩
  else 0

def embed23 (M : Mat4) : Mat8 := fun i j =>
  if i.val / 4 == j.val / 4 then
    M ⟨i.val % 4, by omega⟩ ⟨j.val % 4, by omega⟩
  else 0

def embed13 (M : Mat4) : Mat8 := fun i j =>
  if (i.val / 2) % 2 == (j.val / 2) % 2 then
    M ⟨2 * (i.val / 4) + (i.val % 2), by omega⟩ ⟨2 * (j.val / 4) + (j.val % 2), by omega⟩
  else 0

def transferT3 (al de : Int) (P : Pt4) : Mat8 := fun i j =>
  let R := baxterR al de P
  let i1 := i.val / 4; let i2 := (i.val / 2) % 2; let i3 := i.val % 2
  let j1 := j.val / 4; let j2 := (j.val / 2) % 2; let j3 := j.val % 2

  (R ⟨0 + i1, by omega⟩ ⟨0 + j1, by omega⟩ * R ⟨0 + i2, by omega⟩ ⟨0 + j2, by omega⟩ * R ⟨0 + i3, by omega⟩ ⟨0 + j3, by omega⟩) +
  (R ⟨0 + i1, by omega⟩ ⟨0 + j1, by omega⟩ * R ⟨0 + i2, by omega⟩ ⟨2 + j2, by omega⟩ * R ⟨2 + i3, by omega⟩ ⟨0 + j3, by omega⟩) +
  (R ⟨0 + i1, by omega⟩ ⟨2 + j1, by omega⟩ * R ⟨2 + i2, by omega⟩ ⟨0 + j2, by omega⟩ * R ⟨0 + i3, by omega⟩ ⟨0 + j3, by omega⟩) +
  (R ⟨0 + i1, by omega⟩ ⟨2 + j1, by omega⟩ * R ⟨2 + i2, by omega⟩ ⟨2 + j2, by omega⟩ * R ⟨2 + i3, by omega⟩ ⟨0 + j3, by omega⟩) +
  (R ⟨2 + i1, by omega⟩ ⟨0 + j1, by omega⟩ * R ⟨0 + i2, by omega⟩ ⟨0 + j2, by omega⟩ * R ⟨0 + i3, by omega⟩ ⟨2 + j3, by omega⟩) +
  (R ⟨2 + i1, by omega⟩ ⟨0 + j1, by omega⟩ * R ⟨0 + i2, by omega⟩ ⟨2 + j2, by omega⟩ * R ⟨2 + i3, by omega⟩ ⟨2 + j3, by omega⟩) +
  (R ⟨2 + i1, by omega⟩ ⟨2 + j1, by omega⟩ * R ⟨2 + i2, by omega⟩ ⟨0 + j2, by omega⟩ * R ⟨0 + i3, by omega⟩ ⟨2 + j3, by omega⟩) +
  (R ⟨2 + i1, by omega⟩ ⟨2 + j1, by omega⟩ * R ⟨2 + i2, by omega⟩ ⟨2 + j2, by omega⟩ * R ⟨2 + i3, by omega⟩ ⟨2 + j3, by omega⟩)

def pauliXX : Mat4 := fun i j =>
  match i.val, j.val with
  | 0, 3 => 1 | 1, 2 => 1 | 2, 1 => 1 | 3, 0 => 1 | _, _ => 0

def pauliYY : Mat4 := fun i j =>
  match i.val, j.val with
  | 0, 3 => -1 | 1, 2 => 1 | 2, 1 => 1 | 3, 0 => -1 | _, _ => 0

def pauliZZ : Mat4 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1 | 1, 1 => -1 | 2, 2 => -1 | 3, 3 => 1 | _, _ => 0

def pauliZI : Mat4 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => -1 | 3, 3 => -1 | _, _ => 0

def pauliIZ : Mat4 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1 | 1, 1 => -1 | 2, 2 => 1 | 3, 3 => -1 | _, _ => 0

theorem mat8_ext {A B : Mat8} (h : ∀ i j : Fin 8, A i j = B i j) : A = B := by
  funext i j; exact h i j

theorem mat4_ext {A B : Mat4} (h : ∀ i j : Fin 4, A i j = B i j) : A = B := by
  funext i j; exact h i j

theorem baxter_6_scalar_qybe_eqs (al de : Int) (P1 P2 : Pt4)
    (h11 : edQ1 P1 = 0) (h21 : edQ2 (al * al) (de * de) P1 = 0)
    (h12 : edQ1 P2 = 0) (h22 : edQ2 (al * al) (de * de) P2 = 0) :
    let P3 := edAdd (al * al) (de * de) P1 P2
    let a1 := P1.y; let b1 := al * P1.x; let c1 := P1.z; let d1 := de * P1.t
    let a2 := P2.y; let b2 := al * P2.x; let c2 := P2.z; let d2 := de * P2.t
    let a3 := P3.y; let b3 := al * P3.x; let c3 := P3.z; let d3 := de * P3.t
    (a1 * a2 * c3 - a3 * c1 * c2 + a3 * d1 * d2 - b1 * b2 * c3 = 0) ∧
    (a1 * a3 * d2 - a2 * c1 * d3 + a2 * c3 * d1 - b1 * b3 * d2 = 0) ∧
    (a1 * b2 * d3 - a2 * b1 * d3 - b3 * c1 * d2 + b3 * c2 * d1 = 0) ∧
    (a1 * b3 * c2 - a3 * b1 * c2 - b2 * c1 * c3 + b2 * d1 * d3 = 0) ∧
    (a1 * c2 * d3 - a1 * c3 * d2 - a2 * a3 * d1 + b2 * b3 * d1 = 0) ∧
    (a2 * b3 * c1 - a3 * b2 * c1 - b1 * c2 * c3 + b1 * d2 * d3 = 0) := by
  rcases P1 with ⟨x1, y1, z1, t1⟩
  rcases P2 with ⟨x2, y2, z2, t2⟩
  unfold edQ1 at h11 h12; unfold edQ2 at h21 h22
  dsimp only at h11 h12 h21 h22
  have ez1 : z1 * z1 = al * al * x1 * x1 + y1 * y1 - de * de * t1 * t1 := by omega
  have exy1 : x1 * y1 = z1 * t1 := by omega
  have ez2 : z2 * z2 = al * al * x2 * x2 + y2 * y2 - de * de * t2 * t2 := by omega
  have exy2 : x2 * y2 = z2 * t2 := by omega
  dsimp only
  unfold edAdd edA edB edC edD
  dsimp only
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

theorem baxter_8vertex_qybe_from_edwards_add (al de : Int) (P1 P2 : Pt4)
    (h11 : edQ1 P1 = 0) (h21 : edQ2 (al * al) (de * de) P1 = 0)
    (h12 : edQ1 P2 = 0) (h22 : edQ2 (al * al) (de * de) P2 = 0) :
    let P3 := edAdd (al * al) (de * de) P1 P2
    mat8Mul (mat8Mul (embed12 (baxterR al de P1)) (embed13 (baxterR al de P3))) (embed23 (baxterR al de P2)) =
    mat8Mul (mat8Mul (embed23 (baxterR al de P2)) (embed13 (baxterR al de P3))) (embed12 (baxterR al de P1)) := by
  have ⟨q0, q1, q2, q3, q4, q5⟩ := baxter_6_scalar_qybe_eqs al de P1 P2 h11 h21 h12 h22
  dsimp only at q0 q1 q2 q3 q4 q5 ⊢
  generalize hP3 : edAdd (al * al) (de * de) P1 P2 = P3 at q0 q1 q2 q3 q4 q5 ⊢
  clear h11 h21 h12 h22 hP3
  apply mat8_ext
  apply forall_fin8 <;> apply forall_fin8 <;>
    (simp only [mat8Mul, embed12, embed13, embed23, baxterR,
                Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd,
                beq_self_eq_true, ↓reduceIte, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add]; try grind)

theorem baxter_3site_transfer_matrix_commutativity_exact (al de : Int) (P1 P2 : Pt4)
    (h11 : edQ1 P1 = 0) (h21 : edQ2 (al * al) (de * de) P1 = 0)
    (h12 : edQ1 P2 = 0) (h22 : edQ2 (al * al) (de * de) P2 = 0) :
    mat8Mul (transferT3 al de P1) (transferT3 al de P2) =
    mat8Mul (transferT3 al de P2) (transferT3 al de P1) := by
  unfold edQ1 at h11 h12; unfold edQ2 at h21 h22
  apply mat8_ext
  apply forall_fin8 <;> apply forall_fin8 <;>
    (simp only [mat8Mul, transferT3, baxterR,
                Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd,
                Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add]; try grind)

theorem baxter_pauli_z2xz2_and_torsion_gauge_symmetries (al de : Int) (P : Pt4)
    (h1 : edQ1 P = 0) :
    mat4Mul pauliXX (baxterR al de P) = mat4Mul (baxterR al de P) pauliXX ∧
    mat4Mul pauliYY (baxterR al de P) = mat4Mul (baxterR al de P) pauliYY ∧
    mat4Mul pauliZZ (baxterR al de P) = mat4Mul (baxterR al de P) pauliZZ ∧
    baxterR al de (edNeg P) = mat4Mul (mat4Mul pauliZI (baxterR al de P)) pauliIZ ∧
    baxterR al de (edAdd (al * al) (de * de) P edT2) =
      mat4Scale (-P.z) (mat4Mul (mat4Mul pauliZI (baxterR al de P)) pauliZI) := by
  unfold edQ1 at h1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply mat4_ext; apply forall_fin4 <;> apply forall_fin4 <;> (simp only [mat4Mul, pauliXX, baxterR]; grind)
  · apply mat4_ext; apply forall_fin4 <;> apply forall_fin4 <;> (simp only [mat4Mul, pauliYY, baxterR]; grind)
  · apply mat4_ext; apply forall_fin4 <;> apply forall_fin4 <;> (simp only [mat4Mul, pauliZZ, baxterR]; grind)
  · apply mat4_ext; apply forall_fin4 <;> apply forall_fin4 <;> (simp only [mat4Mul, pauliZI, pauliIZ, baxterR, edNeg]; grind)
  · apply mat4_ext; apply forall_fin4 <;> apply forall_fin4 <;>
      (simp only [mat4Scale, mat4Mul, pauliZI, baxterR, edAdd, edA, edB, edC, edD, edT2]; grind)

end ThirdIntersection.BaxterEdwards
