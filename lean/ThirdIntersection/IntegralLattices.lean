import ThirdIntersection.QuaternionAndMonodromy

namespace ThirdIntersection.IntegralLattices

open Lean.Grind
open ThirdIntersection.QuaternionAndMonodromy

theorem det4_row_scale {R : Type} [CommRing R] (s0 s1 s2 s3 : R)
    (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : R) :
    det4 (s0 * a00) (s0 * a01) (s0 * a02) (s0 * a03)
         (s1 * a10) (s1 * a11) (s1 * a12) (s1 * a13)
         (s2 * a20) (s2 * a21) (s2 * a22) (s2 * a23)
         (s3 * a30) (s3 * a31) (s3 * a32) (s3 * a33)
    = s0 * s1 * s2 * s3 *
      det4 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 := by
  unfold det4; grind

theorem int_three_dvd_sq (x : Int) (h : (3 : Int) ∣ x ^ 2) : (3 : Int) ∣ x := by
  have hmod : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases h with ⟨k, hk⟩
  have hsq : x = 3 * (x / 3) + x % 3 := (Int.mul_ediv_add_emod x 3).symm
  rcases hmod with h0 | h1 | h2
  · exact ⟨x / 3, by omega⟩
  · have hexp : x ^ 2 = 3 * (3 * (x / 3) ^ 2 + 2 * (x / 3)) + 1 := by rw [hsq, h1]; grind
    omega
  · have hexp : x ^ 2 = 3 * (3 * (x / 3) ^ 2 + 4 * (x / 3) + 1) + 1 := by rw [hsq, h2]; grind
    omega

def exampleQuartic {R : Type} [CommRing R] (x y z : R) : R :=
  -(3 : R) * x ^ 4 + 3 * x ^ 3 * y + x ^ 2 * y * z - 9 * x * y ^ 3
  - x * y ^ 2 * z - 9 * x * z ^ 3 + 81 * y ^ 2 * z ^ 2 + 9 * y * z ^ 3

def exampleQ1 {R : Type} [CommRing R] (a b c d : R) : R := a ^ 2 + 3 * d ^ 2 + 18 * b * c
def exampleQ2 {R : Type} [CommRing R] (_a b c d : R) : R := 9 * b ^ 2 - 3 * d ^ 2 + 18 * c * d
def exampleQ3 {R : Type} [CommRing R] (a b c _d : R) : R := 3 * c ^ 2 + 18 * a * b

def certificateX (x y z : Int) : Prop :=
    (-1394110539680207176953747*x ^ 4 - 864116181848182839745003*x ^ 3*y - 112203851420419284216249*x ^ 3*z + 563392948085042705796220*x ^ 2*y ^ 2 - 84126298686779626075836*x ^ 2*y*z - 7499685252440464278750*x ^ 2*z ^ 2 + 325096826471235671066280*x*y ^ 3 + 189529350078126589608960*x*y ^ 2*z + 8342055250335567883368*x*y*z ^ 2 - 52692786584337609336431736*y ^ 3*z - 2926373302981814199294564*y ^ 2*z ^ 2) * (-12*x ^ 3 + 9*x ^ 2*y + 2*x*y*z - 9*y ^ 3 - y ^ 2*z - 9*z ^ 3) +
    (-650668144357631091359988*x ^ 4 + 727896877536250286217479*x ^ 3*y - 231926024229133439745000*x ^ 3*z + 288434049618066284921875*x ^ 2*y ^ 2 + 170590208665862886470415*x ^ 2*y*z - 7499685252440464278750*x ^ 2*z ^ 2 - 296571823854995268551232*x*y ^ 3 + 39372355572086367708336*x*y ^ 2*z + 8342055250335567883368*x*y*z ^ 2 + 55762748965906633116*y ^ 4 - 18067130664953749129584*y ^ 3*z - 2926373302981814199294564*y ^ 2*z ^ 2) * (3*x ^ 3 + x ^ 2*z - 27*x*y ^ 2 - 2*x*y*z + 162*y*z ^ 2 + 9*z ^ 3) +
    (-6089957665080343008750*x ^ 4 - 3901670990521160637234384*x ^ 3*y + 247536365653731270595003*x ^ 3*z + 2924890702290162004336902*x ^ 2*y ^ 2 - 613039794916986638188119*x ^ 2*y*z - 39907390936238051842917*x ^ 2*z ^ 2 + 9525678856287380026632*x*y ^ 3 - 28702284981169538678128*x*y ^ 2*z - 2927377032463200518690652*y ^ 4) * (x ^ 2*y - x*y ^ 2 - 27*x*z ^ 2 + 162*y ^ 2*z + 27*y*z ^ 2)
      = 14777322043089592849365000 * x ^ 7

def certificateY (x y z : Int) : Prop :=
    (2241278708121935660035063116*x ^ 4 - 2484058513711565953248406741*x ^ 3*y - 44118855435060096870249385128*x ^ 3*z + 254805941546913084867632179965*x ^ 2*y ^ 2 + 46703903625790348466035335258*x ^ 2*y*z - 8115243285127040100737251875*x ^ 2*z ^ 2 - 8862767125710114115429451840*x*y ^ 3 + 363080815542190391493890294370*x*y ^ 2*z + 25727639856159362018100627771*x*y*z ^ 2 - 2443241050102712630854030878000*y ^ 4 + 281986058759191318217506148208*y ^ 3*z + 23207852091943263803645310192*y ^ 2*z ^ 2) * (-12*x ^ 3 + 9*x ^ 2*y + 2*x*y*z - 9*y ^ 3 - y ^ 2*z - 9*z ^ 3) +
    (8965114832487742640140252464*x ^ 4 - 15346161490509277285431215187*x ^ 3*y - 179463793351069635027710958000*x ^ 3*z + 1086356286680532204293194030625*x ^ 2*y ^ 2 + 328123220674086608436767441880*x ^ 2*y*z - 8115243285127040100737251875*x ^ 2*z ^ 2 - 900352926321377515055210113554*x*y ^ 3 - 100016701868678124831921005508*x*y ^ 2*z + 25727639856159362018100627771*x*y*z ^ 2 + 2932620253899254034566213152*y ^ 4 - 135755278895787430248109435248*y ^ 3*z + 23207852091943263803645310192*y ^ 2*z ^ 2) * (3*x ^ 3 + x ^ 2*z - 27*x*y ^ 2 - 2*x*y*z + 162*y*z ^ 2 + 9*z ^ 3) +
    (-3941726066108380523002803375*x ^ 4 + 59075339555825169872023741527*x ^ 3*y + 1940714142006119360007757491*x ^ 3*z - 33647412781434483922516201581*x ^ 2*y ^ 2 - 1078176538073116136731130014518*x ^ 2*y*z - 45114979305336512719153857624*x ^ 2*z ^ 2 + 27690243106672633101282855729*x*y ^ 3 + 898216473160852673823975165759*x*y ^ 2*z + 584157276111168105577311456*y ^ 4) * (x ^ 2*y - x*y ^ 2 - 27*x*z ^ 2 + 162*y ^ 2*z + 27*y*z ^ 2)
      = 21989169450924413677686277902000 * y ^ 7

def certificateZ (x y z : Int) : Prop :=
    (-9454906979429218660355256*x ^ 4 + 2243279484327017139709631*x ^ 3*y - 2935561178623265598170502*x ^ 3*z + 81982414575730711379348185*x ^ 2*y ^ 2 - 200441451381314247934734078*x ^ 2*y*z - 207744749762041121686875*x ^ 2*z ^ 2 - 24651862797283405064242560*x*y ^ 3 - 156011086094465614464694170*x*y ^ 2*z - 422221790648108481523575111*x*y*z ^ 2 + 1201784815693026919864301472*y ^ 3*z + 170166451148386114086646128*y ^ 2*z ^ 2 - 1861942577429288699019990000*z ^ 4) * (-12*x ^ 3 + 9*x ^ 2*y + 2*x*y*z - 9*y ^ 3 - y ^ 2*z - 9*z ^ 3) +
    (-37819627917716874641421024*x ^ 4 + 37304085780872215084147417*x ^ 3*y + 864297924745895821125000*x ^ 3*z - 5753241868067885486238125*x ^ 2*y ^ 2 - 821149430798729568836995830*x ^ 2*y*z - 207744749762041121686875*x ^ 2*z ^ 2 - 24535157473111621963889036*x*y ^ 3 - 3789164145667743120302172*x*y ^ 2*z - 8456773441599881741355111*x*y*z ^ 2 + 5744479336351614610170768*y ^ 4 + 731272451365565324661168*y ^ 3*z - 36716057454868185804463872*y ^ 2*z ^ 2) * (3*x ^ 3 + x ^ 2*z - 27*x*y ^ 2 - 2*x*y*z + 162*y*z ^ 2 + 9*z ^ 3) +
    (101259284170528367270625*x ^ 4 - 40169509340156048197591107*x ^ 3*y - 9462601229420405368565881*x ^ 3*z - 78111968401111606162185429*x ^ 2*y ^ 2 + 7096907920066336215909488*x ^ 2*y*z + 828796654114140253370871834*x ^ 2*z ^ 2 - 8626656313505558285557389*x*y ^ 3 - 8266391265703286804445369*x*y ^ 2*z + 66765823094057051103572304*y ^ 4) * (x ^ 2*y - x*y ^ 2 - 27*x*z ^ 2 + 162*y ^ 2*z + 27*y*z ^ 2)
      = 16757483196863598291179910000 * z ^ 7

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem smooth_det (x y z : Int) :
    det4 x (9 * z) 0 0 (9 * z) (9 * y) (9 * x) 0 0 (9 * x) (3 * z) (9 * y) 0 0 (9 * y) (3 * x - 3 * y)
      = 81 * exampleQuartic x y z := by
  unfold det4 exampleQuartic; grind

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem smooth_x (x y z : Int) : certificateX x y z := by unfold certificateX; grind

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem smooth_y (x y z : Int) : certificateY x y z := by unfold certificateY; grind

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem smooth_z (x y z : Int) : certificateZ x y z := by unfold certificateZ; grind

theorem smooth_det_and_nullstellensatz (x y z : Int) :
    det4 x (9 * z) 0 0 (9 * z) (9 * y) (9 * x) 0 0 (9 * x) (3 * z) (9 * y) 0 0 (9 * y) (3 * x - 3 * y)
      = 81 * exampleQuartic x y z ∧
    exampleQuartic (1 : Int) 2 1 = 262 ∧
    certificateX x y z ∧ certificateY x y z ∧ certificateZ x y z :=
  ⟨smooth_det x y z, by unfold exampleQuartic; decide, smooth_x x y z, smooth_y x y z, smooth_z x y z⟩

theorem even_vector_descent :
    ∀ (k : Nat) (a b c d : Int),
      (3 : Int) ^ (2 * k + 1) ∣ exampleQ1 a b c d →
      (3 : Int) ^ (2 * k + 1) ∣ exampleQ2 a b c d →
      (3 : Int) ^ (2 * k + 1) ∣ exampleQ3 a b c d →
      (3 : Int) ^ (k + 1) ∣ a ∧ (3 : Int) ^ k ∣ b ∧ (3 : Int) ^ k ∣ c ∧ (3 : Int) ^ k ∣ d
  | 0, a, b, c, d, h1, _, _ => by
    have ha : (3 : Int) ∣ a := int_three_dvd_sq a (by
      rcases h1 with ⟨q, hq⟩; unfold exampleQ1 at hq
      exact ⟨q - d ^ 2 - 6 * b * c, by grind⟩)
    exact ⟨by simpa using ha, ⟨b, by simp⟩, ⟨c, by simp⟩, ⟨d, by simp⟩⟩
  | k + 1, a, b, c, d, h1, h2, h3 => by
    have hpow : (3 : Int) ^ (2 * (k + 1) + 1) = 27 * (3 : Int) ^ (2 * k) := by
      have e : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      rw [e, Int.pow_add]; grind
    have ha : (3 : Int) ∣ a := int_three_dvd_sq a (by
      rcases h1 with ⟨q, hq⟩; unfold exampleQ1 at hq; rw [hpow] at hq
      exact ⟨9 * (3 : Int) ^ (2 * k) * q - d ^ 2 - 6 * b * c, by grind⟩)
    rcases ha with ⟨a', ha'⟩
    have hr1 : (9 : Int) ∣ 3 * a' ^ 2 + d ^ 2 + 6 * b * c := by
      rcases h1 with ⟨q, hq⟩; unfold exampleQ1 at hq; rw [hpow, ha'] at hq
      have hmul : (3 : Int) * (3 * a' ^ 2 + d ^ 2 + 6 * b * c) = (3 : Int) * (9 * ((3 : Int) ^ (2 * k) * q)) := by grind
      exact ⟨(3 : Int) ^ (2 * k) * q, Int.eq_of_mul_eq_mul_left (by decide) hmul⟩
    have hr2 : (9 : Int) ∣ 3 * b ^ 2 - d ^ 2 + 6 * c * d := by
      rcases h2 with ⟨q, hq⟩; unfold exampleQ2 at hq; rw [hpow] at hq
      have hmul : (3 : Int) * (3 * b ^ 2 - d ^ 2 + 6 * c * d) = (3 : Int) * (9 * ((3 : Int) ^ (2 * k) * q)) := by grind
      exact ⟨(3 : Int) ^ (2 * k) * q, Int.eq_of_mul_eq_mul_left (by decide) hmul⟩
    have hr3 : (9 : Int) ∣ c ^ 2 + 18 * a' * b := by
      rcases h3 with ⟨q, hq⟩; unfold exampleQ3 at hq; rw [hpow, ha'] at hq
      have hmul : (3 : Int) * (c ^ 2 + 18 * a' * b) = (3 : Int) * (9 * ((3 : Int) ^ (2 * k) * q)) := by grind
      exact ⟨(3 : Int) ^ (2 * k) * q, Int.eq_of_mul_eq_mul_left (by decide) hmul⟩
    rcases int_three_dvd_sq c (by rcases hr3 with ⟨q, hq⟩; exact ⟨3 * q - 6 * a' * b, by grind⟩) with ⟨c', hc'⟩
    rcases int_three_dvd_sq d (by rcases hr1 with ⟨q, hq⟩; exact ⟨3 * q - a' ^ 2 - 2 * b * c, by grind⟩) with ⟨d', hd'⟩
    have hb : (3 : Int) ∣ b := int_three_dvd_sq b (by
      rcases hr2 with ⟨q, hq⟩; rw [hc', hd'] at hq
      have hmul : (3 : Int) * (b ^ 2) = (3 : Int) * (3 * (q + d' ^ 2 - 6 * c' * d')) := by grind
      exact ⟨q + d' ^ 2 - 6 * c' * d', Int.eq_of_mul_eq_mul_left (by decide) hmul⟩)
    rcases hb with ⟨b', hb'⟩
    have hpow2 : (3 : Int) ^ (2 * (k + 1) + 1) = 9 * (3 : Int) ^ (2 * k + 1) := by
      have e : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [e, Int.pow_add]; grind
    have h1' : (3 : Int) ^ (2 * k + 1) ∣ exampleQ1 a' b' c' d' := by
      rcases h1 with ⟨q, hq⟩; unfold exampleQ1 at *; rw [hpow2, ha', hb', hc', hd'] at hq
      have hmul : (9 : Int) * (a' ^ 2 + 3 * d' ^ 2 + 18 * b' * c') = (9 : Int) * ((3 : Int) ^ (2 * k + 1) * q) := by grind
      exact ⟨q, Int.eq_of_mul_eq_mul_left (by decide) hmul⟩
    have h2' : (3 : Int) ^ (2 * k + 1) ∣ exampleQ2 a' b' c' d' := by
      rcases h2 with ⟨q, hq⟩; unfold exampleQ2 at *; rw [hpow2, hb', hc', hd'] at hq
      have hmul : (9 : Int) * (9 * b' ^ 2 - 3 * d' ^ 2 + 18 * c' * d') = (9 : Int) * ((3 : Int) ^ (2 * k + 1) * q) := by grind
      exact ⟨q, Int.eq_of_mul_eq_mul_left (by decide) hmul⟩
    have h3' : (3 : Int) ^ (2 * k + 1) ∣ exampleQ3 a' b' c' d' := by
      rcases h3 with ⟨q, hq⟩; unfold exampleQ3 at *; rw [hpow2, ha', hb', hc'] at hq
      have hmul : (9 : Int) * (3 * c' ^ 2 + 18 * a' * b') = (9 : Int) * ((3 : Int) ^ (2 * k + 1) * q) := by grind
      exact ⟨q, Int.eq_of_mul_eq_mul_left (by decide) hmul⟩
    rcases even_vector_descent k a' b' c' d' h1' h2' h3' with ⟨⟨ka, hka⟩, ⟨kb, hkb⟩, ⟨kc, hkc⟩, ⟨kd, hkd⟩⟩
    refine ⟨⟨ka, ?_⟩, ⟨kb, ?_⟩, ⟨kc, ?_⟩, ⟨kd, ?_⟩⟩
    · rw [ha', hka, Int.pow_succ]; grind
    · rw [hb', hkb, Int.pow_succ]; grind
    · rw [hc', hkc, Int.pow_succ]; grind
    · rw [hd', hkd, Int.pow_succ]; grind

theorem odd_vector_descent :
    ∀ (m : Nat) (a b c d : Int),
      (3 : Int) ^ (2 * (m + 1)) ∣ exampleQ1 a b c d →
      (3 : Int) ^ (2 * (m + 1)) ∣ exampleQ2 a b c d →
      (3 : Int) ^ (2 * (m + 1)) ∣ exampleQ3 a b c d →
      (3 : Int) ^ (m + 1) ∣ a ∧ (3 : Int) ^ m ∣ b ∧ (3 : Int) ^ (m + 1) ∣ c ∧ (3 : Int) ^ (m + 1) ∣ d
  | 0, a, b, c, d, h1, _, h3 => by
    rcases int_three_dvd_sq a (by
      rcases h1 with ⟨q, hq⟩; unfold exampleQ1 at hq
      exact ⟨3 * q - d ^ 2 - 6 * b * c, by grind⟩) with ⟨a', ha'⟩
    have hd : (3 : Int) ∣ d := int_three_dvd_sq d (by
      rcases h1 with ⟨q, hq⟩; unfold exampleQ1 at hq; rw [ha'] at hq
      have hmul : (3 : Int) * d ^ 2 = (3 : Int) * (3 * (q - a' ^ 2 - 2 * b * c)) := by grind
      exact ⟨q - a' ^ 2 - 2 * b * c, Int.eq_of_mul_eq_mul_left (by decide) hmul⟩)
    have hc : (3 : Int) ∣ c := int_three_dvd_sq c (by
      rcases h3 with ⟨q, hq⟩; unfold exampleQ3 at hq
      have hmul : (3 : Int) * c ^ 2 = (3 : Int) * (3 * (q - 2 * a * b)) := by grind
      exact ⟨q - 2 * a * b, Int.eq_of_mul_eq_mul_left (by decide) hmul⟩)
    exact ⟨⟨a', by simpa using ha'⟩, ⟨b, by simp⟩, by simpa using hc, by simpa using hd⟩
  | m + 1, a, b, c, d, h1, h2, h3 => by
    have hpow : (3 : Int) ^ (2 * (m + 2)) = 81 * (3 : Int) ^ (2 * m) := by
      have e : 2 * (m + 2) = 2 * m + 4 := by omega
      rw [e, Int.pow_add]; grind
    rcases int_three_dvd_sq a (by
      rcases h1 with ⟨q, hq⟩; unfold exampleQ1 at hq; rw [hpow] at hq
      exact ⟨27 * (3 : Int) ^ (2 * m) * q - d ^ 2 - 6 * b * c, by grind⟩) with ⟨a', ha'⟩
    rcases int_three_dvd_sq d (by
      rcases h1 with ⟨q, hq⟩; unfold exampleQ1 at hq; rw [hpow, ha'] at hq
      have hmul : (3 : Int) * d ^ 2 = (3 : Int) * (3 * (9 * (3 : Int) ^ (2 * m) * q - a' ^ 2 - 2 * b * c)) := by grind
      exact ⟨9 * (3 : Int) ^ (2 * m) * q - a' ^ 2 - 2 * b * c, Int.eq_of_mul_eq_mul_left (by decide) hmul⟩) with ⟨d', hd'⟩
    rcases int_three_dvd_sq c (by
      rcases h3 with ⟨q, hq⟩; unfold exampleQ3 at hq; rw [hpow] at hq
      have hmul : (3 : Int) * c ^ 2 = (3 : Int) * (3 * (9 * (3 : Int) ^ (2 * m) * q - 2 * a * b)) := by grind
      exact ⟨9 * (3 : Int) ^ (2 * m) * q - 2 * a * b, Int.eq_of_mul_eq_mul_left (by decide) hmul⟩) with ⟨c', hc'⟩
    rcases int_three_dvd_sq b (by
      rcases h2 with ⟨q, hq⟩; unfold exampleQ2 at hq; rw [hpow, hc', hd'] at hq
      have hmul : (9 : Int) * b ^ 2 = (9 : Int) * (3 * (3 * (3 : Int) ^ (2 * m) * q + d' ^ 2 - 6 * c' * d')) := by grind
      exact ⟨3 * (3 : Int) ^ (2 * m) * q + d' ^ 2 - 6 * c' * d', Int.eq_of_mul_eq_mul_left (by decide) hmul⟩) with ⟨b', hb'⟩
    have hpow2 : (3 : Int) ^ (2 * (m + 2)) = 9 * (3 : Int) ^ (2 * (m + 1)) := by
      have e : 2 * (m + 2) = 2 * (m + 1) + 2 := by omega
      rw [e, Int.pow_add]; grind
    have h1' : (3 : Int) ^ (2 * (m + 1)) ∣ exampleQ1 a' b' c' d' := by
      rcases h1 with ⟨q, hq⟩; unfold exampleQ1 at *; rw [hpow2, ha', hb', hc', hd'] at hq
      have hmul : (9 : Int) * (a' ^ 2 + 3 * d' ^ 2 + 18 * b' * c') = (9 : Int) * ((3 : Int) ^ (2 * (m + 1)) * q) := by grind
      exact ⟨q, Int.eq_of_mul_eq_mul_left (by decide) hmul⟩
    have h2' : (3 : Int) ^ (2 * (m + 1)) ∣ exampleQ2 a' b' c' d' := by
      rcases h2 with ⟨q, hq⟩; unfold exampleQ2 at *; rw [hpow2, hb', hc', hd'] at hq
      have hmul : (9 : Int) * (9 * b' ^ 2 - 3 * d' ^ 2 + 18 * c' * d') = (9 : Int) * ((3 : Int) ^ (2 * (m + 1)) * q) := by grind
      exact ⟨q, Int.eq_of_mul_eq_mul_left (by decide) hmul⟩
    have h3' : (3 : Int) ^ (2 * (m + 1)) ∣ exampleQ3 a' b' c' d' := by
      rcases h3 with ⟨q, hq⟩; unfold exampleQ3 at *; rw [hpow2, ha', hb', hc'] at hq
      have hmul : (9 : Int) * (3 * c' ^ 2 + 18 * a' * b') = (9 : Int) * ((3 : Int) ^ (2 * (m + 1)) * q) := by grind
      exact ⟨q, Int.eq_of_mul_eq_mul_left (by decide) hmul⟩
    rcases odd_vector_descent m a' b' c' d' h1' h2' h3' with ⟨⟨ka, hka⟩, ⟨kb, hkb⟩, ⟨kc, hkc⟩, ⟨kd, hkd⟩⟩
    refine ⟨⟨ka, ?_⟩, ⟨kb, ?_⟩, ⟨kc, ?_⟩, ⟨kd, ?_⟩⟩
    · rw [ha', hka, Int.pow_succ]; grind
    · rw [hb', hkb, Int.pow_succ]; grind
    · rw [hc', hkc, Int.pow_succ]; grind
    · rw [hd', hkd, Int.pow_succ]; grind

theorem smooth_no_sl4_or_scalar_integralization
    (g00 g01 g02 g03 g10 g11 g12 g13 g20 g21 g22 g23 g30 g31 g32 g33 : Int) :
    (∀ k : Nat,
      ((3 : Int) ^ (2 * k + 1) ∣ exampleQ1 g00 g10 g20 g30 ∧ (3 : Int) ^ (2 * k + 1) ∣ exampleQ2 g00 g10 g20 g30 ∧ (3 : Int) ^ (2 * k + 1) ∣ exampleQ3 g00 g10 g20 g30) →
      ((3 : Int) ^ (2 * k + 1) ∣ exampleQ1 g01 g11 g21 g31 ∧ (3 : Int) ^ (2 * k + 1) ∣ exampleQ2 g01 g11 g21 g31 ∧ (3 : Int) ^ (2 * k + 1) ∣ exampleQ3 g01 g11 g21 g31) →
      ((3 : Int) ^ (2 * k + 1) ∣ exampleQ1 g02 g12 g22 g32 ∧ (3 : Int) ^ (2 * k + 1) ∣ exampleQ2 g02 g12 g22 g32 ∧ (3 : Int) ^ (2 * k + 1) ∣ exampleQ3 g02 g12 g22 g32) →
      ((3 : Int) ^ (2 * k + 1) ∣ exampleQ1 g03 g13 g23 g33 ∧ (3 : Int) ^ (2 * k + 1) ∣ exampleQ2 g03 g13 g23 g33 ∧ (3 : Int) ^ (2 * k + 1) ∣ exampleQ3 g03 g13 g23 g33) →
      (3 : Int) ^ (4 * k + 1) ∣ det4 g00 g01 g02 g03 g10 g11 g12 g13 g20 g21 g22 g23 g30 g31 g32 g33) ∧
    (∀ m : Nat,
      ((3 : Int) ^ (2 * (m + 1)) ∣ exampleQ1 g00 g10 g20 g30 ∧ (3 : Int) ^ (2 * (m + 1)) ∣ exampleQ2 g00 g10 g20 g30 ∧ (3 : Int) ^ (2 * (m + 1)) ∣ exampleQ3 g00 g10 g20 g30) →
      ((3 : Int) ^ (2 * (m + 1)) ∣ exampleQ1 g01 g11 g21 g31 ∧ (3 : Int) ^ (2 * (m + 1)) ∣ exampleQ2 g01 g11 g21 g31 ∧ (3 : Int) ^ (2 * (m + 1)) ∣ exampleQ3 g01 g11 g21 g31) →
      ((3 : Int) ^ (2 * (m + 1)) ∣ exampleQ1 g02 g12 g22 g32 ∧ (3 : Int) ^ (2 * (m + 1)) ∣ exampleQ2 g02 g12 g22 g32 ∧ (3 : Int) ^ (2 * (m + 1)) ∣ exampleQ3 g02 g12 g22 g32) →
      ((3 : Int) ^ (2 * (m + 1)) ∣ exampleQ1 g03 g13 g23 g33 ∧ (3 : Int) ^ (2 * (m + 1)) ∣ exampleQ2 g03 g13 g23 g33 ∧ (3 : Int) ^ (2 * (m + 1)) ∣ exampleQ3 g03 g13 g23 g33) →
      (3 : Int) ^ (4 * m + 3) ∣ det4 g00 g01 g02 g03 g10 g11 g12 g13 g20 g21 g22 g23 g30 g31 g32 g33) := by
  constructor
  · intro k hc0 hc1 hc2 hc3
    rcases even_vector_descent k g00 g10 g20 g30 hc0.1 hc0.2.1 hc0.2.2 with ⟨⟨a00, ha00⟩, ⟨a10, ha10⟩, ⟨a20, ha20⟩, ⟨a30, ha30⟩⟩
    rcases even_vector_descent k g01 g11 g21 g31 hc1.1 hc1.2.1 hc1.2.2 with ⟨⟨a01, ha01⟩, ⟨a11, ha11⟩, ⟨a21, ha21⟩, ⟨a31, ha31⟩⟩
    rcases even_vector_descent k g02 g12 g22 g32 hc2.1 hc2.2.1 hc2.2.2 with ⟨⟨a02, ha02⟩, ⟨a12, ha12⟩, ⟨a22, ha22⟩, ⟨a32, ha32⟩⟩
    rcases even_vector_descent k g03 g13 g23 g33 hc3.1 hc3.2.1 hc3.2.2 with ⟨⟨a03, ha03⟩, ⟨a13, ha13⟩, ⟨a23, ha23⟩, ⟨a33, ha33⟩⟩
    rw [ha00, ha01, ha02, ha03, ha10, ha11, ha12, ha13, ha20, ha21, ha22, ha23, ha30, ha31, ha32, ha33]
    rw [det4_row_scale]
    refine ⟨det4 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33, ?_⟩
    have hpow : (3 : Int) ^ (k + 1) * (3 : Int) ^ k * (3 : Int) ^ k * (3 : Int) ^ k = (3 : Int) ^ (4 * k + 1) := by
      rw [← Int.pow_add, ← Int.pow_add, ← Int.pow_add]; congr 1; omega
    rw [hpow]
  · intro m hc0 hc1 hc2 hc3
    rcases odd_vector_descent m g00 g10 g20 g30 hc0.1 hc0.2.1 hc0.2.2 with ⟨⟨a00, ha00⟩, ⟨a10, ha10⟩, ⟨a20, ha20⟩, ⟨a30, ha30⟩⟩
    rcases odd_vector_descent m g01 g11 g21 g31 hc1.1 hc1.2.1 hc1.2.2 with ⟨⟨a01, ha01⟩, ⟨a11, ha11⟩, ⟨a21, ha21⟩, ⟨a31, ha31⟩⟩
    rcases odd_vector_descent m g02 g12 g22 g32 hc2.1 hc2.2.1 hc2.2.2 with ⟨⟨a02, ha02⟩, ⟨a12, ha12⟩, ⟨a22, ha22⟩, ⟨a32, ha32⟩⟩
    rcases odd_vector_descent m g03 g13 g23 g33 hc3.1 hc3.2.1 hc3.2.2 with ⟨⟨a03, ha03⟩, ⟨a13, ha13⟩, ⟨a23, ha23⟩, ⟨a33, ha33⟩⟩
    rw [ha00, ha01, ha02, ha03, ha10, ha11, ha12, ha13, ha20, ha21, ha22, ha23, ha30, ha31, ha32, ha33]
    rw [det4_row_scale]
    refine ⟨det4 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33, ?_⟩
    have hpow : (3 : Int) ^ (m + 1) * (3 : Int) ^ m * (3 : Int) ^ (m + 1) * (3 : Int) ^ (m + 1) = (3 : Int) ^ (4 * m + 3) := by
      rw [← Int.pow_add, ← Int.pow_add, ← Int.pow_add]; congr 1; omega
    rw [hpow]

private theorem tridiagonal_identities (x y z : Int) :
    let p2 := x * y - 9 * z ^ 2
    let p3 := z * p2 - 3 * x ^ 3
    let p4 := (x - y) * p3 - 9 * y ^ 2 * p2
    (x * (9 * y) - (9 * z) * (9 * z) = 9 * p2) ∧
    (x * ((9 * y) * (3 * z) - (9 * x) * (9 * x)) - (9 * z) * ((9 * z) * (3 * z) - 0) = 27 * p3) ∧
    (p4 = exampleQuartic x y z) ∧
    (p2 - x * y = 9 * (-z ^ 2)) ∧
    (p3 - z * p2 = 3 * (-x ^ 3)) ∧
    (p4 - (x - y) * p3 = 9 * (-y ^ 2 * (x * y - 9 * z ^ 2))) ∧
    (exampleQuartic x y z - x * y * z * (x - y) =
      3 * (-x ^ 4 + x ^ 3 * y - 3 * x * y ^ 3 - 3 * x * z ^ 3 + 27 * y ^ 2 * z ^ 2 + 3 * y * z ^ 3)) := by
  dsimp only; unfold exampleQuartic
  exact ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

private theorem int_mod3_12 (a b : Int) :
    (3 * a + 1) * (3 * b + 2) + 1 = 3 * (3 * a * b + 2 * a + b + 1) := by grind

private theorem int_mod3_21 (a b : Int) :
    (3 * a + 2) * (3 * b + 1) + 1 = 3 * (3 * a * b + a + 2 * b + 1) := by grind

theorem smooth_all_unit_fibers_tridiagonal_hw_plus1 (x y z : Int)
    (hunit : ¬ ((3 : Int) ∣ exampleQuartic x y z)) :
    let _p1 := x
    let p2 := x * y - 9 * z ^ 2
    let p3 := z * p2 - 3 * x ^ 3
    let p4 := (x - y) * p3 - 9 * y ^ 2 * p2
    (x * (9 * y) - (9 * z) * (9 * z) = 9 * p2) ∧
    (x * ((9 * y) * (3 * z) - (9 * x) * (9 * x)) - (9 * z) * ((9 * z) * (3 * z) - 0) = 27 * p3) ∧
    (p4 = exampleQuartic x y z) ∧
    (¬ ((3 : Int) ∣ x) ∧ ¬ ((3 : Int) ∣ y) ∧ ¬ ((3 : Int) ∣ z) ∧ ¬ ((3 : Int) ∣ x - y) ∧ (3 : Int) ∣ x * y + 1) ∧
    ((9 : Int) ∣ p2 - x * y ∧ (3 : Int) ∣ p3 - z * p2 ∧ (9 : Int) ∣ p4 - (x - y) * p3) := by
  dsimp only
  have hid := tridiagonal_identities x y z
  have hmod3 : (3 : Int) ∣ exampleQuartic x y z - x * y * z * (x - y) := ⟨_, hid.2.2.2.2.2.2⟩
  have hprod_ndvd : ¬ ((3 : Int) ∣ x * y * z * (x - y)) := by
    intro h
    rcases h with ⟨k1, hk1⟩
    rcases hmod3 with ⟨k2, hk2⟩
    exact hunit ⟨k1 + k2, by omega⟩
  have hnx : ¬ ((3 : Int) ∣ x) := fun ⟨k, hk⟩ => hprod_ndvd ⟨k * y * z * (x - y), by rw [hk]; simp only [Int.mul_assoc]⟩
  have hny : ¬ ((3 : Int) ∣ y) := fun ⟨k, hk⟩ => hprod_ndvd ⟨x * k * z * (x - y), by
    rw [hk]; have : x * (3 * k) = 3 * (x * k) := by rw [← Int.mul_assoc, Int.mul_comm x 3, Int.mul_assoc]
    rw [this]; simp only [Int.mul_assoc]⟩
  have hnz : ¬ ((3 : Int) ∣ z) := fun ⟨k, hk⟩ => hprod_ndvd ⟨x * y * k * (x - y), by
    rw [hk]; have : x * y * (3 * k) = 3 * (x * y * k) := by rw [← Int.mul_assoc, Int.mul_comm (x * y) 3, Int.mul_assoc]
    rw [this]; simp only [Int.mul_assoc]⟩
  have hnxy : ¬ ((3 : Int) ∣ x - y) := fun ⟨k, hk⟩ => hprod_ndvd ⟨x * y * z * k, by
    rw [hk, ← Int.mul_assoc, Int.mul_comm (x * y * z) 3, Int.mul_assoc]⟩
  have hxy_neg1 : (3 : Int) ∣ x * y + 1 := by
    have hx0 : x % 3 ≠ 0 := by intro h; exact hnx ⟨x / 3, by have := Int.mul_ediv_add_emod x 3; omega⟩
    have hy0 : y % 3 ≠ 0 := by intro h; exact hny ⟨y / 3, by have := Int.mul_ediv_add_emod y 3; omega⟩
    have hxy0 : (x - y) % 3 ≠ 0 := by intro h; exact hnxy ⟨(x - y) / 3, by have := Int.mul_ediv_add_emod (x - y) 3; omega⟩
    have hxm : x % 3 = 1 ∨ x % 3 = 2 := by omega
    have hym : y % 3 = 1 ∨ y % 3 = 2 := by omega
    rcases hxm with hx1 | hx2 <;> rcases hym with hy1 | hy2
    · exfalso; apply hxy0; omega
    · have hxq : x = 3 * (x / 3) + 1 := by have := Int.mul_ediv_add_emod x 3; omega
      have hyq : y = 3 * (y / 3) + 2 := by have := Int.mul_ediv_add_emod y 3; omega
      refine ⟨3 * (x / 3) * (y / 3) + 2 * (x / 3) + (y / 3) + 1, ?_⟩
      conv => lhs; rw [hxq, hyq]
      exact int_mod3_12 (x / 3) (y / 3)
    · have hxq : x = 3 * (x / 3) + 2 := by have := Int.mul_ediv_add_emod x 3; omega
      have hyq : y = 3 * (y / 3) + 1 := by have := Int.mul_ediv_add_emod y 3; omega
      refine ⟨3 * (x / 3) * (y / 3) + (x / 3) + 2 * (y / 3) + 1, ?_⟩
      conv => lhs; rw [hxq, hyq]
      exact int_mod3_21 (x / 3) (y / 3)
    · exfalso; apply hxy0; omega
  exact ⟨hid.1, hid.2.1, hid.2.2.1, ⟨hnx, hny, hnz, hnxy, hxy_neg1⟩,
         ⟨⟨_, hid.2.2.2.1⟩, ⟨_, hid.2.2.2.2.1⟩, ⟨_, hid.2.2.2.2.2.1⟩⟩⟩

def Mat4 (R : Type) := Fin 4 → Fin 4 → R

def mulM4 {R : Type} [CommRing R] (A B : Mat4 R) : Mat4 R :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j

def transM4 {R : Type} (A : Mat4 R) : Mat4 R := fun i j => A j i

def smulM4 {R : Type} [CommRing R] (c : R) (A : Mat4 R) : Mat4 R := fun i j => c * A i j

def idM4 {R : Type} [CommRing R] : Mat4 R := fun i j => if i = j then 1 else 0

def matUnit4 {R : Type} [CommRing R] (a b : Fin 4) : Mat4 R :=
  fun i j => if i = a ∧ j = b then 1 else 0

def mulVec4 {R : Type} [CommRing R] (A : Mat4 R) (v : Fin 4 → R) : Fin 4 → R :=
  fun i => A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 + A i 3 * v 3

theorem mulM4_assoc {R : Type} [CommRing R] (A B C : Mat4 R) :
    mulM4 (mulM4 A B) C = mulM4 A (mulM4 B C) := by
  funext i j; unfold mulM4; grind

theorem smulM4_mul_left {R : Type} [CommRing R] (c : R) (A B : Mat4 R) :
    mulM4 (smulM4 c A) B = smulM4 c (mulM4 A B) := by
  funext i j; unfold mulM4 smulM4; grind

theorem smulM4_mul_right {R : Type} [CommRing R] (c : R) (A B : Mat4 R) :
    mulM4 A (smulM4 c B) = smulM4 c (mulM4 A B) := by
  funext i j; unfold mulM4 smulM4; grind

theorem ring_arith4 {R : Type} [CommRing R] (x y z : R) :
    (x * 0 = 0 ∧ 0 * x = 0 ∧ x * 1 = x ∧ 1 * x = x) ∧
    (x + 0 = x ∧ 0 + x = x) ∧
    (x * (y * z) = y * (x * z)) := by
  exact ⟨⟨by grind, by grind, by grind, by grind⟩, ⟨by grind, by grind⟩, by grind⟩

theorem mulM4_id_left {R : Type} [CommRing R] (A : Mat4 R) :
    mulM4 idM4 A = A := by
  funext i j; unfold mulM4 idM4
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => change (1 : R) * A 0 j + 0 * A 1 j + 0 * A 2 j + 0 * A 3 j = A 0 j; grind
  | 1 => change (0 : R) * A 0 j + 1 * A 1 j + 0 * A 2 j + 0 * A 3 j = A 1 j; grind
  | 2 => change (0 : R) * A 0 j + 0 * A 1 j + 1 * A 2 j + 0 * A 3 j = A 2 j; grind
  | 3 => change (0 : R) * A 0 j + 0 * A 1 j + 0 * A 2 j + 1 * A 3 j = A 3 j; grind
  | _ + 4 => omega

theorem integral_lattice_operator_stability_specZ {R : Type} [CommRing R]
    (g A Mi G adjG Hi Si Xi : Mat4 R) (c pd u : R)
    (hG : G = smulM4 c (mulM4 (transM4 g) (mulM4 A g)))
    (hHi : Hi = smulM4 c (mulM4 (transM4 g) (mulM4 Mi g)))
    (hadj : mulM4 adjG G = smulM4 (pd * u) idM4)
    (hSi : mulM4 A Si = smulM4 pd Mi)
    (hXi : mulM4 g Xi = mulM4 Si g) :
    smulM4 (pd * u) Xi = smulM4 pd (mulM4 adjG Hi) := by
  have h1 : mulM4 G Xi = smulM4 pd Hi := by
    rw [hG, hHi, smulM4_mul_left, mulM4_assoc, mulM4_assoc, hXi, ← mulM4_assoc A Si g, hSi,
        smulM4_mul_left, smulM4_mul_right]
    funext i j; unfold smulM4; grind
  have h2 : mulM4 (mulM4 adjG G) Xi = mulM4 adjG (mulM4 G Xi) := mulM4_assoc adjG G Xi
  rw [hadj, smulM4_mul_left, mulM4_id_left, h1, smulM4_mul_right] at h2
  exact h2

private theorem list_sum_mulVec4 {R : Type} [CommRing R] (w : Fin 4 → R) (i : Fin 4) :
    ∀ (cs : List (R × Mat4 R)),
      (cs.map (fun p => p.1 * mulVec4 p.2 w i)).sum =
      (cs.map (fun p => p.1 * p.2 i 0)).sum * w 0 +
      (cs.map (fun p => p.1 * p.2 i 1)).sum * w 1 +
      (cs.map (fun p => p.1 * p.2 i 2)).sum * w 2 +
      (cs.map (fun p => p.1 * p.2 i 3)).sum * w 3
  | [] => by simp only [List.map_nil, List.sum_nil]; grind
  | x :: xs => by
    have ih := list_sum_mulVec4 w i xs
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    unfold mulVec4
    grind

private theorem matUnit4_dot_vec {R : Type} [CommRing R] (ph : R) (a b i : Fin 4) (w : Fin 4 → R) :
    (ph * matUnit4 a b i 0) * w 0 + (ph * matUnit4 a b i 1) * w 1 +
    (ph * matUnit4 a b i 2) * w 2 + (ph * matUnit4 a b i 3) * w 3 =
    (if i = a then ph else 0) * w b := by
  unfold matUnit4
  by_cases hia : i = a
  · simp only [hia, ite_true, true_and]
    rcases b with ⟨bv, hbv⟩
    match bv with
    | 0 => change (ph * 1) * w 0 + (ph * 0) * w 1 + (ph * 0) * w 2 + (ph * 0) * w 3 = ph * w 0; grind
    | 1 => change (ph * 0) * w 0 + (ph * 1) * w 1 + (ph * 0) * w 2 + (ph * 0) * w 3 = ph * w 1; grind
    | 2 => change (ph * 0) * w 0 + (ph * 0) * w 1 + (ph * 1) * w 2 + (ph * 0) * w 3 = ph * w 2; grind
    | 3 => change (ph * 0) * w 0 + (ph * 0) * w 1 + (ph * 0) * w 2 + (ph * 1) * w 3 = ph * w 3; grind
    | _ + 4 => omega
  · simp only [hia, ite_false, false_and]; grind

theorem word_basis_forces_ph_containment {R : Type} [CommRing R]
    (K0 : (Fin 4 → R) → Prop)
    (hzero : K0 (fun _ => 0))
    (hadd : ∀ u v, K0 u → K0 v → K0 (fun i => u i + v i))
    (hsmul : ∀ (c : R) (v : Fin 4 → R), K0 v → K0 (fun i => c * v i))
    (Ws : List (Mat4 R))
    (hstab : ∀ W ∈ Ws, ∀ v, K0 v → K0 (mulVec4 W v))
    (w : Fin 4 → R) (hw : K0 w) (b : Fin 4) (inv : R) (hinv : inv * w b = 1)
    (ph : R) (a : Fin 4)
    (combo : List (R × Mat4 R))
    (hmem : ∀ p ∈ combo, p.2 ∈ Ws)
    (hrep : ∀ i j : Fin 4,
      (combo.map (fun p => p.1 * p.2 i j)).sum = ph * matUnit4 a b i j) :
    K0 (fun i => if i = a then ph else 0) := by
  have hlin : ∀ (cs : List (R × Mat4 R)), (∀ p ∈ cs, p.2 ∈ Ws) →
      K0 (fun i => (cs.map (fun p => p.1 * mulVec4 p.2 w i)).sum) := by
    intro cs hcs
    induction cs with
    | nil => simpa using hzero
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hx : K0 (fun i => x.1 * mulVec4 x.2 w i) :=
        hsmul x.1 (mulVec4 x.2 w) (hstab x.2 (hcs x (List.mem_cons_self ..)) w hw)
      have hxs := ih (fun y hy => hcs y (List.mem_cons_of_mem x hy))
      exact hadd _ _ hx hxs
  have hK_sum := hlin combo hmem
  have heq : (fun i => (combo.map (fun p => p.1 * mulVec4 p.2 w i)).sum) =
             (fun i => (if i = a then ph else 0) * w b) := by
    funext i
    rw [list_sum_mulVec4 w i combo, hrep i 0, hrep i 1, hrep i 2, hrep i 3]
    exact matUnit4_dot_vec ph a b i w
  rw [heq] at hK_sum
  have hscaled := hsmul inv _ hK_sum
  have hfinal : (fun i => inv * ((if i = a then ph else 0) * w b)) = (fun i => if i = a then ph else 0) := by
    funext i
    by_cases hia : i = a
    · simp only [hia, ite_true]
      rw [(ring_arith4 inv ph (w b)).2.2, hinv, (ring_arith4 ph ph ph).1.2.2.1]
    · simp only [hia, ite_false, (ring_arith4 (w b) (w b) (w b)).1.2.1, (ring_arith4 inv inv inv).1.1]
  rw [hfinal] at hscaled
  exact hscaled

end ThirdIntersection.IntegralLattices
