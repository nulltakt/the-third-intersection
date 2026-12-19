namespace ThirdIntersection.QuadricIntersectionP3SpecZ

open Lean.Grind

/-- Arbitrary 10-parameter quaternary quadric Q(x0,x1,x2,x3) = sum_{i<=j} q_ij * x_i * x_j. -/
structure Quadric4 (R : Type) where
  q00 : R
  q01 : R
  q02 : R
  q03 : R
  q11 : R
  q12 : R
  q13 : R
  q22 : R
  q23 : R
  q33 : R

/-- Homogeneous point in P^3 over R. -/
structure Pt4 (R : Type) where
  x0 : R
  x1 : R
  x2 : R
  x3 : R

section UniversalP3Quadrics

variable {R : Type} [CommRing R]

def evalQ (Q : Quadric4 R) (P : Pt4 R) : R :=
  Q.q00 * P.x0 * P.x0 + Q.q01 * P.x0 * P.x1 + Q.q02 * P.x0 * P.x2 + Q.q03 * P.x0 * P.x3
  + Q.q11 * P.x1 * P.x1 + Q.q12 * P.x1 * P.x2 + Q.q13 * P.x1 * P.x3
  + Q.q22 * P.x2 * P.x2 + Q.q23 * P.x2 * P.x3 + Q.q33 * P.x3 * P.x3

def addPt4 (P S : Pt4 R) : Pt4 R :=
  ⟨P.x0 + S.x0, P.x1 + S.x1, P.x2 + S.x2, P.x3 + S.x3⟩

def linComb3 (s : R) (O : Pt4 R) (t : R) (A : Pt4 R) (u : R) (B : Pt4 R) : Pt4 R :=
  ⟨s * O.x0 + t * A.x0 + u * B.x0,
   s * O.x1 + t * A.x1 + u * B.x1,
   s * O.x2 + t * A.x2 + u * B.x2,
   s * O.x3 + t * A.x3 + u * B.x3⟩

/-- Characteristic-free bilinear polarization B_Q(P, S) = Q(P+S) - Q(P) - Q(S). -/
def bilinQ (Q : Quadric4 R) (P S : Pt4 R) : R :=
  evalQ Q (addPt4 P S) - evalQ Q P - evalQ Q S

set_option maxHeartbeats 2000000 in

theorem quadric4_plane_expansion_specZ (Q : Quadric4 R) (O A B : Pt4 R) (s t u : R) :
    evalQ Q (linComb3 s O t A u B) =
      s ^ 2 * evalQ Q O + t ^ 2 * evalQ Q A + u ^ 2 * evalQ Q B
      + t * u * bilinQ Q A B + u * s * bilinQ Q B O + s * t * bilinQ Q O A ∧
    bilinQ Q O A = bilinQ Q A O ∧
    (2 : R) * evalQ Q O = bilinQ Q O O := by
  refine ⟨?_, ?_, ?_⟩
  · unfold bilinQ linComb3 addPt4; unfold evalQ; grind
  · unfold bilinQ addPt4; unfold evalQ; grind
  · unfold bilinQ addPt4; unfold evalQ; grind

def cremona4thPt (Q1 Q2 : Quadric4 R) (O A B : Pt4 R) : Pt4 R :=
  let a1 := bilinQ Q1 A B; let b1 := bilinQ Q1 B O; let g1 := bilinQ Q1 O A
  let a2 := bilinQ Q2 A B; let b2 := bilinQ Q2 B O; let g2 := bilinQ Q2 O A
  let ds := b1 * g2 - g1 * b2
  let dt := g1 * a2 - a1 * g2
  let du := a1 * b2 - b1 * a2
  linComb3 (dt * du) O (du * ds) A (ds * dt) B

theorem quadric_intersection_cremona_4th_point_specZ
    (Q1 Q2 : Quadric4 R) (O A B : Pt4 R)
    (h1O : evalQ Q1 O = 0) (h1A : evalQ Q1 A = 0) (h1B : evalQ Q1 B = 0)
    (h2O : evalQ Q2 O = 0) (h2A : evalQ Q2 A = 0) (h2B : evalQ Q2 B = 0) :
    evalQ Q1 (cremona4thPt Q1 Q2 O A B) = 0 ∧
    evalQ Q2 (cremona4thPt Q1 Q2 O A B) = 0 := by
  unfold cremona4thPt
  dsimp only
  have e1 := (quadric4_plane_expansion_specZ Q1 O A B
    ((bilinQ Q1 O A * bilinQ Q2 A B - bilinQ Q1 A B * bilinQ Q2 O A) *
     (bilinQ Q1 A B * bilinQ Q2 B O - bilinQ Q1 B O * bilinQ Q2 A B))
    ((bilinQ Q1 A B * bilinQ Q2 B O - bilinQ Q1 B O * bilinQ Q2 A B) *
     (bilinQ Q1 B O * bilinQ Q2 O A - bilinQ Q1 O A * bilinQ Q2 B O))
    ((bilinQ Q1 B O * bilinQ Q2 O A - bilinQ Q1 O A * bilinQ Q2 B O) *
     (bilinQ Q1 O A * bilinQ Q2 A B - bilinQ Q1 A B * bilinQ Q2 O A))).1
  have e2 := (quadric4_plane_expansion_specZ Q2 O A B
    ((bilinQ Q1 O A * bilinQ Q2 A B - bilinQ Q1 A B * bilinQ Q2 O A) *
     (bilinQ Q1 A B * bilinQ Q2 B O - bilinQ Q1 B O * bilinQ Q2 A B))
    ((bilinQ Q1 A B * bilinQ Q2 B O - bilinQ Q1 B O * bilinQ Q2 A B) *
     (bilinQ Q1 B O * bilinQ Q2 O A - bilinQ Q1 O A * bilinQ Q2 B O))
    ((bilinQ Q1 B O * bilinQ Q2 O A - bilinQ Q1 O A * bilinQ Q2 B O) *
     (bilinQ Q1 O A * bilinQ Q2 A B - bilinQ Q1 A B * bilinQ Q2 O A))).1
  rw [e1, e2, h1O, h1A, h1B, h2O, h2A, h2B]
  constructor <;> grind

/-- Exact 4x4 determinant of a symmetric matrix with even diagonal 2*d_i and off-diagonal a_ij. -/
def detSym4Even (d0 d1 d2 d3 a01 a02 a03 a12 a13 a23 : R) : R :=
  let m00 := (2 : R) * d0; let m11 := (2 : R) * d1; let m22 := (2 : R) * d2; let m33 := (2 : R) * d3
  m00 * (m11 * (m22 * m33 - a23 * a23) - a12 * (a12 * m33 - a23 * a13) + a13 * (a12 * a23 - m22 * a13))
  - a01 * (a01 * (m22 * m33 - a23 * a23) - a12 * (a02 * m33 - a23 * a03) + a13 * (a02 * a23 - m22 * a03))
  + a02 * (a01 * (a12 * m33 - a13 * a23) - m11 * (a02 * m33 - a03 * a23) + a13 * (a02 * a13 - a12 * a03))
  - a03 * (a01 * (a12 * a23 - a13 * m22) - m11 * (a02 * a23 - a03 * m22) + a12 * (a02 * a13 - a12 * a03))

def psi4Sym (d0 d1 d2 d3 a01 a02 a03 a12 a13 a23 : R) : R :=
  -(a01 ^ 2 * d2 * d3) + a01 * a02 * a12 * d3 - a01 * a03 * a12 * a23 + a01 * a03 * a13 * d2
  - a02 ^ 2 * d1 * d3 + a02 * a03 * a23 * d1 - a03 ^ 2 * d1 * d2 - a12 ^ 2 * d0 * d3
  + a12 * a13 * a23 * d0 - a13 ^ 2 * d0 * d2 - a23 ^ 2 * d0 * d1 + (4 : R) * d0 * d1 * d2 * d3

set_option maxHeartbeats 2000000 in

theorem sym4_even_det_eq_pfaff_sq_plus_4psi (d0 d1 d2 d3 a01 a02 a03 a12 a13 a23 : R) :
    detSym4Even d0 d1 d2 d3 a01 a02 a03 a12 a13 a23 =
      (a01 * a23 - a02 * a13 + a03 * a12) ^ 2 + (4 : R) * psi4Sym d0 d1 d2 d3 a01 a02 a03 a12 a13 a23 := by
  unfold detSym4Even psi4Sym
  grind

/-- Exact binary quartic I, J, and Disc_4 invariants over any CommRing R. -/
def quarticI (a b c d e : R) : R := (12 : R) * a * e - (3 : R) * b * d + c ^ 2
def quarticJ (a b c d e : R) : R :=
  (72 : R) * a * c * e + (9 : R) * b * c * d - (27 : R) * a * d ^ 2 - (27 : R) * e * b ^ 2 - (2 : R) * c ^ 3
def quarticDisc (a b c d e : R) : R :=
  (256 : R) * a ^ 3 * e ^ 3 - (192 : R) * a ^ 2 * b * d * e ^ 2 - (128 : R) * a ^ 2 * c ^ 2 * e ^ 2
  + (144 : R) * a ^ 2 * c * d ^ 2 * e - (27 : R) * a ^ 2 * d ^ 4 + (144 : R) * a * b ^ 2 * c * e ^ 2
  - (6 : R) * a * b ^ 2 * d ^ 2 * e - (80 : R) * a * b * c ^ 2 * d * e + (18 : R) * a * b * c * d ^ 3
  + (16 : R) * a * c ^ 4 * e - (4 : R) * a * c ^ 3 * d ^ 2 - (27 : R) * b ^ 4 * e ^ 2
  + (18 : R) * b ^ 3 * c * d * e - (4 : R) * b ^ 3 * d ^ 3 - (4 : R) * b ^ 2 * c ^ 3 * e + b ^ 2 * c ^ 2 * d ^ 2

theorem quartic_27disc_eq_4I3_minus_J2 (a b c d e : R) :
    (27 : R) * quarticDisc a b c d e = (4 : R) * (quarticI a b c d e) ^ 3 - (quarticJ a b c d e) ^ 2 := by
  unfold quarticDisc quarticI quarticJ
  grind

def p4I1 (p0 p1 p2 h0 h1 h2 h3 h4 : R) : R := (6 : R) * p0 ^ 2 * h4 - (3 : R) * p0 * p1 * h3 + (2 : R) * p0 * p2 * h2 + p1 ^ 2 * h2 - (3 : R) * p1 * p2 * h1 + (6 : R) * p2 ^ 2 * h0 + (24 : R) * h0 * h4 - (6 : R) * h1 * h3 + (2 : R) * h2 ^ 2
def p4J1 (p0 p1 p2 h0 h1 h2 h3 h4 : R) : R := (72 : R) * p0 ^ 3 * p2 * h4 - (18 : R) * p0 ^ 2 * p1 ^ 2 * h4 - (36 : R) * p0 ^ 2 * p1 * p2 * h3 + (24 : R) * p0 ^ 2 * p2 ^ 2 * h2 + (144 : R) * p0 ^ 2 * h2 * h4 - (54 : R) * p0 ^ 2 * h3 ^ 2 + (9 : R) * p0 * p1 ^ 3 * h3 + (6 : R) * p0 * p1 ^ 2 * p2 * h2 - (36 : R) * p0 * p1 * p2 ^ 2 * h1 - (216 : R) * p0 * p1 * h1 * h4 + (36 : R) * p0 * p1 * h2 * h3 + (72 : R) * p0 * p2 ^ 3 * h0 + (288 : R) * p0 * p2 * h0 * h4 + (36 : R) * p0 * p2 * h1 * h3 - (24 : R) * p0 * p2 * h2 ^ 2 - (3 : R) * p1 ^ 4 * h2 + (9 : R) * p1 ^ 3 * p2 * h1 - (18 : R) * p1 ^ 2 * p2 ^ 2 * h0 + (144 : R) * p1 ^ 2 * h0 * h4 + (18 : R) * p1 ^ 2 * h1 * h3 - (12 : R) * p1 ^ 2 * h2 ^ 2 - (216 : R) * p1 * p2 * h0 * h3 + (36 : R) * p1 * p2 * h1 * h2 + (144 : R) * p2 ^ 2 * h0 * h2 - (54 : R) * p2 ^ 2 * h1 ^ 2 + (576 : R) * h0 * h2 * h4 - (216 : R) * h0 * h3 ^ 2 - (216 : R) * h1 ^ 2 * h4 + (72 : R) * h1 * h2 * h3 - (16 : R) * h2 ^ 3
def p4Sh (p0 p1 p2 h0 h1 h2 h3 h4 : R) : R := (72 : R) * p0 ^ 2 * h2 * h4 - (27 : R) * p0 ^ 2 * h3 ^ 2 - (108 : R) * p0 * p1 * h1 * h4 + (18 : R) * p0 * p1 * h2 * h3 + (54 : R) * p0 * p2 * h1 * h3 - (24 : R) * p0 * p2 * h2 ^ 2 + (108 : R) * p1 ^ 2 * h0 * h4 - (3 : R) * p1 ^ 2 * h2 ^ 2 - (108 : R) * p1 * p2 * h0 * h3 + (18 : R) * p1 * p2 * h1 * h2 + (72 : R) * p2 ^ 2 * h0 * h2 - (27 : R) * p2 ^ 2 * h1 ^ 2 + (288 : R) * h0 * h2 * h4 - (108 : R) * h0 * h3 ^ 2 - (108 : R) * h1 ^ 2 * h4 + (36 : R) * h1 * h2 * h3 - (8 : R) * h2 ^ 3
def p4W4 (p0 p1 p2 h0 h1 h2 h3 h4 : R) : R := (27 : R) * p0 ^ 4 * h4 ^ 2 - (27 : R) * p0 ^ 3 * p1 * h3 * h4 - (54 : R) * p0 ^ 3 * p2 * h2 * h4 + (27 : R) * p0 ^ 3 * p2 * h3 ^ 2 + (27 : R) * p0 ^ 2 * p1 ^ 2 * h2 * h4 + (81 : R) * p0 ^ 2 * p1 * p2 * h1 * h4 - (27 : R) * p0 ^ 2 * p1 * p2 * h2 * h3 + (54 : R) * p0 ^ 2 * p2 ^ 2 * h0 * h4 - (54 : R) * p0 ^ 2 * p2 ^ 2 * h1 * h3 + (27 : R) * p0 ^ 2 * p2 ^ 2 * h2 ^ 2 + (216 : R) * p0 ^ 2 * h0 * h4 ^ 2 - (54 : R) * p0 ^ 2 * h1 * h3 * h4 + (18 : R) * p0 ^ 2 * h2 ^ 2 * h4 - (27 : R) * p0 * p1 ^ 3 * h1 * h4 - (108 : R) * p0 * p1 ^ 2 * p2 * h0 * h4 + (27 : R) * p0 * p1 ^ 2 * p2 * h1 * h3 + (81 : R) * p0 * p1 * p2 ^ 2 * h0 * h3 - (27 : R) * p0 * p1 * p2 ^ 2 * h1 * h2 - (108 : R) * p0 * p1 * h0 * h3 * h4 + (27 : R) * p0 * p1 * h1 * h3 ^ 2 - (9 : R) * p0 * p1 * h2 ^ 2 * h3 - (54 : R) * p0 * p2 ^ 3 * h0 * h2 + (27 : R) * p0 * p2 ^ 3 * h1 ^ 2 - (216 : R) * p0 * p2 * h0 * h2 * h4 + (108 : R) * p0 * p2 * h0 * h3 ^ 2 + (108 : R) * p0 * p2 * h1 ^ 2 * h4 - (54 : R) * p0 * p2 * h1 * h2 * h3 + (14 : R) * p0 * p2 * h2 ^ 3 + (27 : R) * p1 ^ 4 * h0 * h4 - (27 : R) * p1 ^ 3 * p2 * h0 * h3 + (27 : R) * p1 ^ 2 * p2 ^ 2 * h0 * h2 + (108 : R) * p1 ^ 2 * h0 * h2 * h4 - (27 : R) * p1 ^ 2 * h0 * h3 ^ 2 - (27 : R) * p1 ^ 2 * h1 ^ 2 * h4 + p1 ^ 2 * h2 ^ 3 - (27 : R) * p1 * p2 ^ 3 * h0 * h1 - (108 : R) * p1 * p2 * h0 * h1 * h4 + (27 : R) * p1 * p2 * h1 ^ 2 * h3 - (9 : R) * p1 * p2 * h1 * h2 ^ 2 + (27 : R) * p2 ^ 4 * h0 ^ 2 + (216 : R) * p2 ^ 2 * h0 ^ 2 * h4 - (54 : R) * p2 ^ 2 * h0 * h1 * h3 + (18 : R) * p2 ^ 2 * h0 * h2 ^ 2 + (432 : R) * h0 ^ 2 * h4 ^ 2 - (216 : R) * h0 * h1 * h3 * h4 + (72 : R) * h0 * h2 ^ 2 * h4 + (27 : R) * h1 ^ 2 * h3 ^ 2 - (18 : R) * h1 * h2 ^ 2 * h3 + (3 : R) * h2 ^ 4

set_option maxHeartbeats 2000000 in

theorem quartic_Psq_plus_4H_disc_div256_specZ (p0 p1 p2 h0 h1 h2 h3 h4 : R) :
    let a := p0 ^ 2 + (4 : R) * h0
    let b := (2 : R) * p0 * p1 + (4 : R) * h1
    let c := p1 ^ 2 + (2 : R) * p0 * p2 + (4 : R) * h2
    let d := (2 : R) * p1 * p2 + (4 : R) * h3
    let e := p2 ^ 2 + (4 : R) * h4
    let Dp := p1 ^ 2 - (4 : R) * p0 * p2
    let I1 := p4I1 p0 p1 p2 h0 h1 h2 h3 h4
    let Sh := p4Sh p0 p1 p2 h0 h1 h2 h3 h4
    let W4 := p4W4 p0 p1 p2 h0 h1 h2 h3 h4
    (27 : R) * quarticDisc a b c d e =
      (256 : R) * (Dp ^ 2 * W4 + (3 : R) * Dp * I1 * Sh + (8 : R) * I1 ^ 3 - Sh ^ 2) := by
  dsimp only
  rw [quartic_27disc_eq_4I3_minus_J2]
  have hI : quarticI (p0 ^ 2 + (4 : R) * h0) ((2 : R) * p0 * p1 + (4 : R) * h1)
      (p1 ^ 2 + (2 : R) * p0 * p2 + (4 : R) * h2) ((2 : R) * p1 * p2 + (4 : R) * h3) (p2 ^ 2 + (4 : R) * h4) =
      (p1 ^ 2 - (4 : R) * p0 * p2) ^ 2 + (8 : R) * p4I1 p0 p1 p2 h0 h1 h2 h3 h4 := by
    unfold quarticI p4I1; grind
  have hJ : quarticJ (p0 ^ 2 + (4 : R) * h0) ((2 : R) * p0 * p1 + (4 : R) * h1)
      (p1 ^ 2 + (2 : R) * p0 * p2 + (4 : R) * h2) ((2 : R) * p1 * p2 + (4 : R) * h3) (p2 ^ 2 + (4 : R) * h4) =
      -(2 : R) * (p1 ^ 2 - (4 : R) * p0 * p2) ^ 3 + (8 : R) * p4J1 p0 p1 p2 h0 h1 h2 h3 h4 := by
    unfold quarticJ p4J1; grind
  have hS : (3 : R) * (p1 ^ 2 - (4 : R) * p0 * p2) * p4I1 p0 p1 p2 h0 h1 h2 h3 h4
      + p4J1 p0 p1 p2 h0 h1 h2 h3 h4 = (2 : R) * p4Sh p0 p1 p2 h0 h1 h2 h3 h4 := by
    unfold p4I1 p4J1 p4Sh; grind
  have hW : (p1 ^ 2 - (4 : R) * p0 * p2) * p4Sh p0 p1 p2 h0 h1 h2 h3 h4
      + (3 : R) * (p4I1 p0 p1 p2 h0 h1 h2 h3 h4) ^ 2 = (4 : R) * p4W4 p0 p1 p2 h0 h1 h2 h3 h4 := by
    unfold p4I1 p4Sh p4W4; grind
  rw [hI, hJ]
  grind

end UniversalP3Quadrics

theorem quartic_Psq_plus_4H_disc_div256_Z (p0 p1 p2 h0 h1 h2 h3 h4 : Int) :
    ∃ D : Int,
      quarticDisc (p0 ^ 2 + 4 * h0) (2 * p0 * p1 + 4 * h1) (p1 ^ 2 + 2 * p0 * p2 + 4 * h2)
        (2 * p1 * p2 + 4 * h3) (p2 ^ 2 + 4 * h4) = 256 * D := by
  have h := quartic_Psq_plus_4H_disc_div256_specZ p0 p1 p2 h0 h1 h2 h3 h4
  dsimp only at h
  let disc := quarticDisc (p0 ^ 2 + 4 * h0) (2 * p0 * p1 + 4 * h1) (p1 ^ 2 + 2 * p0 * p2 + 4 * h2)
    (2 * p1 * p2 + 4 * h3) (p2 ^ 2 + 4 * h4)
  let rhs := ((p1 ^ 2 - 4 * p0 * p2) ^ 2 * p4W4 p0 p1 p2 h0 h1 h2 h3 h4
    + 3 * (p1 ^ 2 - 4 * p0 * p2) * p4I1 p0 p1 p2 h0 h1 h2 h3 h4 * p4Sh p0 p1 p2 h0 h1 h2 h3 h4
    + 8 * (p4I1 p0 p1 p2 h0 h1 h2 h3 h4) ^ 3 - (p4Sh p0 p1 p2 h0 h1 h2 h3 h4) ^ 2)

  refine ⟨19 * rhs - 2 * disc, ?_⟩
  grind

end ThirdIntersection.QuadricIntersectionP3SpecZ
