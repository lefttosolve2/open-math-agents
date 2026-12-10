import OMAReductions.R_oeis_a329478_R1_H2_R1_H2_R1_H2_R1

/-!
Kernel-checked algebraic certificate for `oeis-a329478.R1.H2.R1.H2.R1.H2.R1.H2` over `Z[1/30][k]/(P8)[X]`.
-/

namespace OMA.P_oeis_a329478_R1_H2_R1_H2_R1_H2_R1_H2

open Polynomial OMA.R_oeis_a329478_R1_H2_R1_H2_R1_H2_R1

private lemma cancel_of_inv {R : Type*} [CommRing R] {c u x y : R}
    (hcu : c * u = 1) (h : c * x = c * y) : x = y := by
  linear_combination u * h - (x - y) * hcu

private lemma inv_pow {R : Type*} [CommRing R] {c u : R} (h : c * u = 1) (n : ℕ) :
    c ^ n * u ^ n = 1 := by
  rw [← mul_pow, h, one_pow]

private lemma inv_mul {R : Type*} [CommRing R] {c1 u1 c2 u2 : R}
    (h1 : c1 * u1 = 1) (h2 : c2 * u2 = 1) : (c1 * c2) * (u1 * u2) = 1 := by
  linear_combination c2 * u2 * h1 + h2

private structure R8 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ
  c7 : ℤ
  deriving DecidableEq

private def zero8 : R8 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
private def ofInt8 (z : ℤ) : R8 := ⟨z, 0, 0, 0, 0, 0, 0, 0⟩

private def add8 (a b : R8) : R8 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3,
   a.c4 + b.c4, a.c5 + b.c5, a.c6 + b.c6, a.c7 + b.c7⟩

private def neg8 (a : R8) : R8 :=
  ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4, -a.c5, -a.c6, -a.c7⟩

private def sub8 (a b : R8) : R8 := add8 a (neg8 b)

private def scale8 (s : ℤ) (a : R8) : R8 :=
  ⟨s * a.c0, s * a.c1, s * a.c2, s * a.c3, s * a.c4, s * a.c5, s * a.c6, s * a.c7⟩

private def mulK8 (a : R8) : R8 :=
  ⟨-a.c7, a.c0 + a.c7, a.c1 - 7 * a.c7, a.c2 - 7 * a.c7,
   a.c3, a.c4 + 7 * a.c7, a.c5 - 7 * a.c7, a.c6 - a.c7⟩

private def mul8 (a b : R8) : R8 :=
  let r := scale8 a.c7 b
  let r := add8 (scale8 a.c6 b) (mulK8 r)
  let r := add8 (scale8 a.c5 b) (mulK8 r)
  let r := add8 (scale8 a.c4 b) (mulK8 r)
  let r := add8 (scale8 a.c3 b) (mulK8 r)
  let r := add8 (scale8 a.c2 b) (mulK8 r)
  let r := add8 (scale8 a.c1 b) (mulK8 r)
  add8 (scale8 a.c0 b) (mulK8 r)

private def eval8 {O : Type*} [CommRing O] (k : O) (a : R8) : O :=
  (a.c0 : O) + (a.c1 : O) * k + (a.c2 : O) * k ^ 2 + (a.c3 : O) * k ^ 3 +
  (a.c4 : O) * k ^ 4 + (a.c5 : O) * k ^ 5 + (a.c6 : O) * k ^ 6 + (a.c7 : O) * k ^ 7

private lemma eval8_zero8 {O : Type*} [CommRing O] (k : O) : eval8 k zero8 = 0 := by
  simp only [eval8, zero8, Int.cast_zero, zero_mul, add_zero]

private lemma eval8_ofInt8 {O : Type*} [CommRing O] (k : O) (z : ℤ) :
    eval8 k (ofInt8 z) = (z : O) := by
  simp only [eval8, ofInt8, Int.cast_zero, zero_mul, add_zero]

private lemma eval8_add8 {O : Type*} [CommRing O] (k : O) (a b : R8) :
    eval8 k (add8 a b) = eval8 k a + eval8 k b := by
  simp only [eval8, add8, Int.cast_add]; ring

private lemma eval8_neg8 {O : Type*} [CommRing O] (k : O) (a : R8) :
    eval8 k (neg8 a) = -(eval8 k a) := by
  simp only [eval8, neg8, Int.cast_neg]; ring

private lemma eval8_sub8 {O : Type*} [CommRing O] (k : O) (a b : R8) :
    eval8 k (sub8 a b) = eval8 k a - eval8 k b := by
  rw [sub8, eval8_add8, eval8_neg8, sub_eq_add_neg]

private lemma eval8_scale8 {O : Type*} [CommRing O] (k : O) (s : ℤ) (a : R8) :
    eval8 k (scale8 s a) = (s : O) * eval8 k a := by
  simp only [eval8, scale8, Int.cast_mul]; ring

private lemma eval8_mulK8 {O : Type*} [CommRing O] {k : O}
    (hk : k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0) (a : R8) :
    eval8 k (mulK8 a) = k * eval8 k a := by
  simp only [eval8, mulK8, Int.cast_neg, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  linear_combination -((a.c7 : O)) * hk

private lemma eval8_mul8 {O : Type*} [CommRing O] {k : O}
    (hk : k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0) (a b : R8) :
    eval8 k (mul8 a b) = eval8 k a * eval8 k b := by
  simp only [mul8, eval8_add8, eval8_scale8, eval8_mulK8 hk]
  dsimp only [eval8]
  ring

private noncomputable def evalX {O : Type*} [CommRing O] (k : O) : List R8 → O[X]
  | [] => 0
  | a :: ps => C (eval8 k a) + X * evalX k ps

private def addX : List R8 → List R8 → List R8
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => add8 a b :: addX ps qs

private def negX : List R8 → List R8
  | [] => []
  | a :: ps => neg8 a :: negX ps

private def subX (p q : List R8) : List R8 := addX p (negX q)

private def scale8X (s : R8) : List R8 → List R8
  | [] => []
  | a :: ps => mul8 s a :: scale8X s ps

private def scaleIntX (s : ℤ) : List R8 → List R8
  | [] => []
  | a :: ps => scale8 s a :: scaleIntX s ps

private def mulX : List R8 → List R8 → List R8
  | [], _ => []
  | a :: ps, q => addX (scale8X a q) (zero8 :: mulX ps q)

private def derivX : List R8 → List R8
  | [] => []
  | [_] => []
  | _ :: b :: ps => addX (b :: ps) (zero8 :: derivX (b :: ps))

private def get8 : List R8 → ℕ → R8
  | [], _ => zero8
  | a :: _, 0 => a
  | _ :: ps, i + 1 => get8 ps i

private def isZeroX : List R8 → Bool
  | [] => true
  | a :: ps => decide (a = zero8) && isZeroX ps

private lemma evalX_addX {O : Type*} [CommRing O] (k : O) :
    ∀ p q : List R8, evalX k (addX p q) = evalX k p + evalX k q
  | [], q => by simp [addX, evalX]
  | a :: ps, [] => by simp [addX, evalX]
  | a :: ps, b :: qs => by
    simp only [addX, evalX, eval8_add8, map_add, evalX_addX k ps qs]; ring

private lemma evalX_negX {O : Type*} [CommRing O] (k : O) :
    ∀ p : List R8, evalX k (negX p) = -(evalX k p)
  | [] => by simp [negX, evalX]
  | a :: ps => by
    simp only [negX, evalX, eval8_neg8, map_neg, evalX_negX k ps]; ring

private lemma evalX_subX {O : Type*} [CommRing O] (k : O) (p q : List R8) :
    evalX k (subX p q) = evalX k p - evalX k q := by
  rw [subX, evalX_addX, evalX_negX, sub_eq_add_neg]

private lemma evalX_scale8X {O : Type*} [CommRing O] {k : O}
    (hk : k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0)
    (s : R8) : ∀ p : List R8, evalX k (scale8X s p) = C (eval8 k s) * evalX k p
  | [] => by simp [scale8X, evalX]
  | a :: ps => by
    simp only [scale8X, evalX, eval8_mul8 hk, map_mul, evalX_scale8X hk s ps]; ring

private lemma evalX_scaleIntX {O : Type*} [CommRing O] (k : O) (s : ℤ) :
    ∀ p : List R8, evalX k (scaleIntX s p) = (s : O[X]) * evalX k p
  | [] => by simp [scaleIntX, evalX]
  | a :: ps => by
    simp only [scaleIntX, evalX, eval8_scale8, map_mul, map_intCast,
      evalX_scaleIntX k s ps]; ring

private lemma evalX_mulX {O : Type*} [CommRing O] {k : O}
    (hk : k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0) :
    ∀ p q : List R8, evalX k (mulX p q) = evalX k p * evalX k q
  | [], _ => by simp [mulX, evalX]
  | a :: ps, q => by
    simp only [mulX, evalX_addX, evalX_scale8X hk, evalX, eval8_zero8, map_zero, zero_add,
      evalX_mulX hk ps q]; ring

private lemma evalX_derivX {O : Type*} [CommRing O] (k : O) :
    ∀ p : List R8, derivative (evalX k p) = evalX k (derivX p)
  | [] => by simp [evalX, derivX]
  | [_] => by simp [evalX, derivX]
  | a :: b :: ps => by
    change derivative (C (eval8 k a) + X * evalX k (b :: ps)) =
      evalX k (addX (b :: ps) (zero8 :: derivX (b :: ps)))
    rw [derivative_add, derivative_C, zero_add, derivative_mul, derivative_X, one_mul,
      evalX_derivX k (b :: ps), evalX_addX]
    change evalX k (b :: ps) + X * evalX k (derivX (b :: ps)) =
      evalX k (b :: ps) + (C (eval8 k zero8) + X * evalX k (derivX (b :: ps)))
    rw [eval8_zero8, map_zero, zero_add]

private lemma evalX_eq_zero_of_isZeroX {O : Type*} [CommRing O] (k : O) :
    ∀ p : List R8, isZeroX p = true → evalX k p = 0
  | [], _ => rfl
  | a :: ps, h => by
    simp only [isZeroX, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [evalX, h.1, eval8_zero8, map_zero, zero_add,
      evalX_eq_zero_of_isZeroX k ps h.2, mul_zero]

private lemma evalX_eq_of_sub_zero {O : Type*} [CommRing O] (k : O) (p q : List R8)
    (h : isZeroX (subX p q) = true) : evalX k p = evalX k q := by
  have hz := evalX_eq_zero_of_isZeroX k (subX p q) h
  rw [evalX_subX] at hz
  exact sub_eq_zero.mp hz

private lemma natDegree_evalX_le {O : Type*} [CommRing O] (k : O) :
    ∀ p : List R8, (evalX k p).natDegree ≤ p.length - 1
  | [] => by simp [evalX]
  | [a] => by simp [evalX]
  | a :: b :: ps => by
    have ih := natDegree_evalX_le k (b :: ps)
    simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
    change (C (eval8 k a) + X * evalX k (b :: ps)).natDegree ≤ ps.length + 1
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C _).le.trans (Nat.zero_le _)
    · exact (natDegree_mul_le).trans (by have := natDegree_X_le (R := O); omega)

private lemma coeff_evalX {O : Type*} [CommRing O] (k : O) :
    ∀ (p : List R8) (i : ℕ), (evalX k p).coeff i = eval8 k (get8 p i)
  | [], _ => by simp [evalX, get8, eval8_zero8]
  | a :: _, 0 => by simp [evalX, get8]
  | _ :: ps, i + 1 => by
    rw [evalX, get8, coeff_add, coeff_C, if_neg (Nat.succ_ne_zero i), zero_add, coeff_X_mul]
    exact coeff_evalX k ps i

private def gtR8 : R8 := ⟨2, 23, 26, -15, -15, 21, 4, 3⟩
private def aR8 : R8 := ⟨65, -60, 475, 350, -730, 439, 26, 67⟩
private def bR8 : R8 := ⟨-17, 52, -192, 208, -107, 18, -12, 2⟩
private def NR8 : List R8 :=
  [⟨178560, -344875, 1480385, 139565, -1157970, 809715, 78145, 125195⟩,
  ⟨113328, -407392, 1499152, -2056320, 1318480, -364896, 93424, -49344⟩,
  ⟨-78112, 88192, -474816, -795520, 1222880, -664576, -20224, -100608⟩,
  ⟨-13824, 9472, -122112, -48640, 143360, -93952, -7424, -14336⟩,
  ⟨-4352, -5888, -6656, 3840, 3840, -5376, -1024, -768⟩]
private def DenR8 : List R8 :=
  [⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨-85, 260, -960, 1040, -535, 90, -60, 10⟩,
  ⟨-12, 72, 68, -600, 600, -236, 16, -36⟩,
  ⟨80, 0, 0, 0, 0, 0, 0, 0⟩]
private def WpR8 : List R8 := subX (mulX (derivX NR8) DenR8) (mulX NR8 (derivX DenR8))
private def FR8 : List R8 := [zero8, scale8 2 bR8, aR8, ofInt8 32]

private def MR8 : List R8 := subX NR8 (scaleIntX 256 (zero8 :: DenR8))
private def D2R8 : List R8 := mulX DenR8 DenR8
private def M2R8 : List R8 := mulX MR8 MR8
private def SR8 : List R8 := scale8X (mul8 gtR8 gtR8) (mulX D2R8 M2R8)
private def aXR8 : List R8 := [aR8, ofInt8 32]
private def subCommonR8 : List R8 :=
  addX (scaleIntX 8 (mulX aXR8 SR8))
    (scale8X (mul8 gtR8 gtR8) (mulX (mulX NR8 DenR8) M2R8))
private def TpR8 : List R8 := subX (scaleIntX 5 WpR8) (scaleIntX 256 (scale8X gtR8 D2R8))
private def TmR8 : List R8 := subX (scaleIntX (-5) WpR8) (scaleIntX 256 (scale8X gtR8 D2R8))
private def numPR8 : List R8 := subX (scaleIntX 8 (mulX FR8 (mulX TpR8 TpR8))) subCommonR8
private def numMR8 : List R8 := subX (scaleIntX 8 (mulX FR8 (mulX TmR8 TmR8))) subCommonR8

private def ZpR8 : List R8 :=
  [⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨-463740, -674550, 793650, -18128025, 19963500, -9332820, 148350, -1404525⟩,
  ⟨-545760, 2991660, -10254180, 21517900, -17473400, 6539220, -710020, 945460⟩,
  ⟨683552, -1738048, 6907488, -4225280, 132320, 1139136, 401056, 193664⟩,
  ⟨-80320, 73600, -434240, -1020800, 1450240, -765120, -16640, -115520⟩,
  ⟨-7936, 11008, -89088, 0, 64000, -48128, -5376, -7424⟩,
  ⟨-512, -5888, -6656, 3840, 3840, -5376, -1024, -768⟩]
private def NpR8 : List R8 :=
  [⟨379940, -738470, 3163970, 242975, -2408500, 1697420, 167790, 264235⟩,
  ⟨528640, -1409140, 5531420, -3986900, 795400, 577620, 330780, 105460⟩,
  ⟨131936, -702784, 2414624, -4952960, 3980640, -1473152, 164128, -214208⟩,
  ⟨18048, -183808, 610304, -1643520, 1445760, -578816, 42496, -85248⟩,
  ⟨30688, -44928, 310688, -167360, -32960, 79904, 20416, 12704⟩,
  ⟨15360, 0, 0, 0, 0, 0, 0, 0⟩]
private def ZmR8 : List R8 :=
  [⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨-5138, 11012, -45782, 8080, 21730, -18284, -2554, -2856⟩,
  ⟨-2768, 4728, -21584, -9520, 25400, -15864, -1096, -2432⟩,
  ⟨-368, -96, -2064, -3040, 4960, -2864, -128, -432⟩,
  ⟨-144, 184, 208, -120, -120, 168, 32, 24⟩]
private def NmR8 : List R8 :=
  [⟨1263, -2242, 9887, 3270, -10380, 6659, 514, 1021⟩,
  ⟨224, -1904, 6552, -16560, 14280, -5608, 448, -824⟩,
  ⟨-604, 2224, -5524, 2040, 1240, -1252, -248, -212⟩,
  ⟨640, 0, 0, 0, 0, 0, 0, 0⟩]

private lemma check_plus :
    isZeroX (subX (mulX NpR8 numPR8) (scaleIntX 256 (mulX ZpR8 SR8))) = true := by
  decide +kernel

private lemma check_minus :
    isZeroX (subX (mulX NmR8 numMR8) (scaleIntX 256 (mulX ZmR8 SR8))) = true := by
  decide +kernel

private lemma check_monics :
    get8 NpR8 5 = ofInt8 15360 ∧ get8 NmR8 3 = ofInt8 640 := by
  decide +kernel

private theorem proof_main : OMA.R_oeis_a329478_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro O _ k gt a b N Den Wp hk h30 hgt ha hb hN hDen hWp F M S hF hM hS
  obtain ⟨u30, hu30⟩ := h30.exists_left_inv
  let u2 : O := 15 * u30
  let u3 : O := 10 * u30
  let u5 : O := 6 * u30
  have hu2 : (2 : O) * u2 = 1 := by dsimp only [u2]; linear_combination hu30
  have hu3 : (3 : O) * u3 = 1 := by dsimp only [u3]; linear_combination hu30
  have hu5 : (5 : O) * u5 = 1 := by dsimp only [u5]; linear_combination hu30
  have hgt_e : (5 : O) * gt = eval8 k gtR8 := by
    rw [hgt]; simp only [eval8, gtR8, Int.cast_neg, Int.cast_ofNat]; ring
  have ha_e : (32 : O) * a = eval8 k aR8 := by
    have h : (32 : O) * a = 65 - 60 * k + 475 * k ^ 2 + 350 * k ^ 3 - 730 * k ^ 4 + 439 * k ^ 5 + 26 * k ^ 6 + 67 * k ^ 7 := by linear_combination ha
    rw [h]; simp only [eval8, aR8, Int.cast_neg, Int.cast_ofNat]; ring
  have hb_e : (16 : O) * b = eval8 k bR8 := by
    have h : (16 : O) * b = -(17) + 52 * k - 192 * k ^ 2 + 208 * k ^ 3 - 107 * k ^ 4 + 18 * k ^ 5 - 12 * k ^ 6 + 2 * k ^ 7 := by linear_combination hb
    rw [h]; simp only [eval8, bR8, Int.cast_neg, Int.cast_ofNat]; ring
  have hN_e : (20480 : O[X]) * N = evalX k NR8 := by
    have hN' := b12g_bridge_N k N hN
    have h20 : (20480 : O[X]) = 2 ^ 12 * 5 := by ring
    rw [h20, hN']
    simp only [evalX, eval8, NR8, Int.cast_neg, Int.cast_ofNat, map_add, map_mul, map_pow, map_neg, map_ofNat]
    ring
  have hDen_e : (80 : O[X]) * Den = evalX k DenR8 := by
    have hDen' := b12g_bridge_Den k Den hDen
    have h80 : (80 : O[X]) = 2 ^ 4 * 5 := by ring
    rw [h80, hDen']
    simp only [evalX, eval8, DenR8, Int.cast_zero, Int.cast_neg, Int.cast_ofNat, map_add, map_mul, map_pow, map_neg, map_ofNat, map_zero]
    ring
  have hN_eq : N = C (u2 ^ 12 * u5) * evalX k NR8 := by
    have hi : (20480 : O) * (u2 ^ 12 * u5) = 1 := by
      have h := inv_mul (inv_pow hu2 12) hu5; linear_combination h
    have hC : (20480 : O[X]) * C (u2 ^ 12 * u5) = 1 := by
      rw [show (20480 : O[X]) = C (20480 : O) by simp only [map_ofNat], ← map_mul, hi, map_one]
    apply cancel_of_inv hC
    rw [hN_e, ← mul_assoc, hC, one_mul]
  have hDen_eq : Den = C (u2 ^ 4 * u5) * evalX k DenR8 := by
    have hi : (80 : O) * (u2 ^ 4 * u5) = 1 := by
      have h := inv_mul (inv_pow hu2 4) hu5; linear_combination h
    have hC : (80 : O[X]) * C (u2 ^ 4 * u5) = 1 := by
      rw [show (80 : O[X]) = C (80 : O) by simp only [map_ofNat], ← map_mul, hi, map_one]
    apply cancel_of_inv hC
    rw [hDen_e, ← mul_assoc, hC, one_mul]
  have hNd_eq : derivative N = C (u2 ^ 12 * u5) * evalX k (derivX NR8) := by
    rw [hN_eq, derivative_mul, derivative_C, zero_mul, zero_add, evalX_derivX]
  have hDd_eq : derivative Den = C (u2 ^ 4 * u5) * evalX k (derivX DenR8) := by
    rw [hDen_eq, derivative_mul, derivative_C, zero_mul, zero_add, evalX_derivX]
  have hWp_eq : Wp = C (u2 ^ 16 * u5 ^ 2) * evalX k WpR8 := by
    rw [hWp, hNd_eq, hDd_eq, hDen_eq, hN_eq]
    simp only [WpR8, evalX_subX, evalX_mulX hk, map_mul, map_pow]
    ring
  have hWp_e : (1638400 : O[X]) * Wp = evalX k WpR8 := by
    have hi : (1638400 : O) * (u2 ^ 16 * u5 ^ 2) = 1 := by
      have h := inv_mul (inv_pow hu2 16) (inv_pow hu5 2); linear_combination h
    have hC : (1638400 : O[X]) * C (u2 ^ 16 * u5 ^ 2) = 1 := by
      rw [show (1638400 : O[X]) = C (1638400 : O) by simp only [map_ofNat], ← map_mul, hi, map_one]
    rw [hWp_eq, ← mul_assoc, hC, one_mul]
  have hF_e : (32 : O[X]) * (X ^ 3 + C a * X ^ 2 + C b * X) = evalX k FR8 := by
    simp only [FR8, evalX, eval8_zero8, eval8_scale8, eval8_ofInt8, Int.cast_ofNat]
    rw [← ha_e, ← hb_e]
    simp only [map_zero, map_mul, map_ofNat, zero_add, mul_zero, add_zero]
    ring

  have hF_e' : (32 : O[X]) * F = evalX k FR8 := by rw [hF]; exact hF_e
  have hM_e : (20480 : O[X]) * M = evalX k MR8 := by
    rw [hM]; simp only [MR8, evalX_subX, evalX_scaleIntX, evalX, eval8_zero8, map_zero, zero_add,
      ← hN_e, ← hDen_e, Int.cast_ofNat]; ring
  have hD2_e : (6400 : O[X]) * Den ^ 2 = evalX k D2R8 := by
    simp only [D2R8, evalX_mulX hk, ← hDen_e]; ring
  have hM2_e : ((20480 : O[X]) ^ 2) * M ^ 2 = evalX k M2R8 := by
    simp only [M2R8, evalX_mulX hk, ← hM_e]; ring
  have hS_e : ((2 : O[X]) ^ 32 * (5 : O[X]) ^ 6) * S = evalX k SR8 := by
    rw [hS]; simp only [SR8, evalX_scale8X hk, evalX_mulX hk, eval8_mul8 hk, ← hgt_e, ← hD2_e, ← hM2_e]
    simp only [map_mul, map_pow, map_ofNat]; ring
  have haX_e : (32 : O[X]) * (C a + X) = evalX k aXR8 := by
    simp only [aXR8, evalX, eval8_ofInt8, ← ha_e, map_mul, map_ofNat, Int.cast_ofNat, mul_zero, add_zero]
    ring
  have hSub_e : ((2 : O[X]) ^ 40 * (5 : O[X]) ^ 6) * ((C a + X) * S + C (gt ^ 2) * N * Den * M ^ 2) =
      evalX k subCommonR8 := by
    simp only [subCommonR8, evalX_addX, evalX_scaleIntX, evalX_scale8X hk, evalX_mulX hk, eval8_mul8 hk,
      ← haX_e, ← hS_e, ← hgt_e, ← hN_e, ← hDen_e, ← hM2_e, map_mul, map_pow, map_ofNat, Int.cast_ofNat]
    ring
  have hTp_e : ((2 : O[X]) ^ 16 * (5 : O[X]) ^ 3) * (Wp - C gt * Den ^ 2) = evalX k TpR8 := by
    simp only [TpR8, evalX_subX, evalX_scaleIntX, evalX_scale8X hk, ← hWp_e, ← hgt_e, ← hD2_e,
      map_mul, map_ofNat, Int.cast_ofNat]
    ring
  have hTm_e : ((2 : O[X]) ^ 16 * (5 : O[X]) ^ 3) * (-Wp - C gt * Den ^ 2) = evalX k TmR8 := by
    simp only [TmR8, evalX_subX, evalX_scaleIntX, evalX_scale8X hk, ← hWp_e, ← hgt_e, ← hD2_e,
      map_mul, map_ofNat, Int.cast_neg, Int.cast_ofNat]
    ring
  have hNumP_e : ((2 : O[X]) ^ 40 * (5 : O[X]) ^ 6) *
      (F * (Wp - C gt * Den ^ 2) ^ 2 - (C a + X) * S - C (gt ^ 2) * N * Den * M ^ 2) =
      evalX k numPR8 := by
    simp only [numPR8, evalX_subX, evalX_scaleIntX, evalX_mulX hk, ← hF_e', ← hTp_e, ← hSub_e,
      Int.cast_ofNat]
    ring
  have hNumM_e : ((2 : O[X]) ^ 40 * (5 : O[X]) ^ 6) *
      (F * (-Wp - C gt * Den ^ 2) ^ 2 - (C a + X) * S - C (gt ^ 2) * N * Den * M ^ 2) =
      evalX k numMR8 := by
    simp only [numMR8, evalX_subX, evalX_scaleIntX, evalX_mulX hk, ← hF_e', ← hTm_e, ← hSub_e,
      Int.cast_ofNat]
    ring
  let Zp : O[X] := C (u2 ^ 10 * u3 * u5) * evalX k ZpR8
  let Np : O[X] := C (u2 ^ 10 * u3 * u5) * evalX k NpR8
  let Zm : O[X] := C (u2 ^ 7 * u5) * evalX k ZmR8
  let Nm : O[X] := C (u2 ^ 7 * u5) * evalX k NmR8
  have hiP : (15360 : O) * (u2 ^ 10 * u3 * u5) = 1 := by
    have h := (inv_mul (inv_mul (inv_pow hu2 10) hu3) hu5); linear_combination h
  have hCP : (15360 : O[X]) * C (u2 ^ 10 * u3 * u5) = 1 := by
    rw [show (15360 : O[X]) = C (15360 : O) by simp only [map_ofNat], ← map_mul, hiP, map_one]
  have hiM : (640 : O) * (u2 ^ 7 * u5) = 1 := by
    have h := (inv_mul (inv_pow hu2 7) hu5); linear_combination h
  have hCM : (640 : O[X]) * C (u2 ^ 7 * u5) = 1 := by
    rw [show (640 : O[X]) = C (640 : O) by simp only [map_ofNat], ← map_mul, hiM, map_one]
  have hZp_e : (15360 : O[X]) * Zp = evalX k ZpR8 := by dsimp only [Zp]; rw [← mul_assoc, hCP, one_mul]
  have hNp_e : (15360 : O[X]) * Np = evalX k NpR8 := by dsimp only [Np]; rw [← mul_assoc, hCP, one_mul]
  have hZm_e : (640 : O[X]) * Zm = evalX k ZmR8 := by dsimp only [Zm]; rw [← mul_assoc, hCM, one_mul]
  have hNm_e : (640 : O[X]) * Nm = evalX k NmR8 := by dsimp only [Nm]; rw [← mul_assoc, hCM, one_mul]
  have hEqp : Np * (F * (Wp - C gt * Den ^ 2) ^ 2 - (C a + X) * S - C (gt ^ 2) * N * Den * M ^ 2) = Zp * S := by
    have hi : ((2 : O) ^ 50 * (3 : O) ^ 1 * (5 : O) ^ 7) * (u2 ^ 50 * u3 * u5 ^ 7) = 1 := by
      have h := (inv_mul (inv_mul (inv_pow hu2 50) hu3) (inv_pow hu5 7)); linear_combination h
    have hC : C ((2 : O) ^ 50 * (3 : O) ^ 1 * (5 : O) ^ 7) * C (u2 ^ 50 * u3 * u5 ^ 7) = (1 : O[X]) := by
      rw [← map_mul, hi, map_one]
    apply cancel_of_inv hC
    have hEq := evalX_eq_of_sub_zero k _ _ check_plus
    simp only [evalX_mulX hk, evalX_scaleIntX, ← hNp_e, ← hNumP_e, ← hZp_e, ← hS_e, Int.cast_ofNat] at hEq
    simp only [map_mul, map_pow, map_ofNat] at hEq ⊢
    linear_combination hEq
  have hEqm : Nm * (F * (-Wp - C gt * Den ^ 2) ^ 2 - (C a + X) * S - C (gt ^ 2) * N * Den * M ^ 2) = Zm * S := by
    have hi : ((2 : O) ^ 47 * (5 : O) ^ 7) * (u2 ^ 47 * u5 ^ 7) = 1 := by
      have h := (inv_mul (inv_pow hu2 47) (inv_pow hu5 7)); linear_combination h
    have hC : C ((2 : O) ^ 47 * (5 : O) ^ 7) * C (u2 ^ 47 * u5 ^ 7) = (1 : O[X]) := by
      rw [← map_mul, hi, map_one]
    apply cancel_of_inv hC
    have hEq := evalX_eq_of_sub_zero k _ _ check_minus
    simp only [evalX_mulX hk, evalX_scaleIntX, ← hNm_e, ← hNumM_e, ← hZm_e, ← hS_e, Int.cast_ofNat] at hEq
    simp only [map_mul, map_pow, map_ofNat] at hEq ⊢
    linear_combination hEq
  refine ⟨Zp, Np, Zm, Nm, hEqp, hEqm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (natDegree_evalX_le k ZpR8)
  · exact (natDegree_C_mul_le _ _).trans (natDegree_evalX_le k NpR8)
  · apply cancel_of_inv hiP
    have hc := congrArg (fun p : O[X] => p.coeff 5) hNp_e
    rw [show (15360 : O[X]) = C (15360 : O) by simp only [map_ofNat], coeff_C_mul, coeff_evalX] at hc
    have hm := congrArg (eval8 k) check_monics.1
    rw [eval8_ofInt8, ← hc] at hm
    simp only [Int.cast_ofNat] at hm
    linear_combination hm
  · exact (natDegree_C_mul_le _ _).trans (natDegree_evalX_le k ZmR8)
  · exact (natDegree_C_mul_le _ _).trans (natDegree_evalX_le k NmR8)
  · apply cancel_of_inv hiM
    have hc := congrArg (fun p : O[X] => p.coeff 3) hNm_e
    rw [show (640 : O[X]) = C (640 : O) by simp only [map_ofNat], coeff_C_mul, coeff_evalX] at hc
    have hm := congrArg (eval8 k) check_monics.2
    rw [eval8_ofInt8, ← hc] at hm
    simp only [Int.cast_ofNat] at hm
    linear_combination hm

end OMA.P_oeis_a329478_R1_H2_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a329478_R1_H2_R1_H2_R1_H2_R1.H2 :=
  OMA.P_oeis_a329478_R1_H2_R1_H2_R1_H2_R1_H2.proof_main
