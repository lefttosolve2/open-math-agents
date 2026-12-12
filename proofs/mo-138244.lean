import OMAStatements.S_mo_138244
import Mathlib.Tactic.Linarith

namespace OMA.P_mo_138244

open OMA.S_mo_138244

private lemma fin3_elim {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

private lemma fin4_elim {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

private lemma mat3Mul_assoc (A B C : Fin 3 → Fin 3 → ℝ) :
    mat3Mul (mat3Mul A B) C = mat3Mul A (mat3Mul B C) := by
  funext i j
  unfold mat3Mul
  ring

private lemma mat3Mul_id_left (A : Fin 3 → Fin 3 → ℝ) : mat3Mul mat3Id A = A := by
  funext i j
  revert i; refine fin3_elim ?_ ?_ ?_ <;>
  (unfold mat3Mul mat3Id; simp)

private lemma mat3Mul_id_right (A : Fin 3 → Fin 3 → ℝ) : mat3Mul A mat3Id = A := by
  funext i j
  revert j; refine fin3_elim ?_ ?_ ?_ <;>
  (unfold mat3Mul mat3Id; simp)

private lemma mat3Vec_mul (A B : Fin 3 → Fin 3 → ℝ) (v : Fin 3 → ℝ) :
    mat3Vec (mat3Mul A B) v = mat3Vec A (mat3Vec B v) := by
  funext i
  unfold mat3Vec mat3Mul
  ring

private lemma minkInner_rot45 (q : ℝ) (hq : q ^ 2 = 2) (u v : Fin 3 → ℝ) :
    minkInner (mat3Vec (rot45 q) u) (mat3Vec (rot45 q) v) = minkInner u v := by
  simp only [minkInner, mat3Vec, rot45]
  calc _ = (u 0 * v 0 + u 1 * v 1 - u 2 * v 2) + (q ^ 2 - 2) * (u 0 * v 0 + u 1 * v 1) / 2 := by
            ring
    _ = u 0 * v 0 + u 1 * v 1 - u 2 * v 2 := by rw [hq]; ring

private lemma minkInner_rot45Inv (q : ℝ) (hq : q ^ 2 = 2) (u v : Fin 3 → ℝ) :
    minkInner (mat3Vec (rot45Inv q) u) (mat3Vec (rot45Inv q) v) = minkInner u v := by
  simp only [minkInner, mat3Vec, rot45Inv]
  calc _ = (u 0 * v 0 + u 1 * v 1 - u 2 * v 2) + (q ^ 2 - 2) * (u 0 * v 0 + u 1 * v 1) / 2 := by
            ring
    _ = u 0 * v 0 + u 1 * v 1 - u 2 * v 2 := by rw [hq]; ring

private lemma minkInner_bolzaT (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q)
    (u v : Fin 3 → ℝ) :
    minkInner (mat3Vec (bolzaT q s) u) (mat3Vec (bolzaT q s) v) = minkInner u v := by
  simp only [minkInner, mat3Vec, bolzaT]
  have hid : (5 + 4 * q) ^ 2 - (2 * (1 + q) * s) ^ 2 = 1 := by
    calc (5 + 4 * q) ^ 2 - (2 * (1 + q) * s) ^ 2
        = (5 + 4 * q) ^ 2 - 4 * (1 + q) ^ 2 * s ^ 2 := by ring
      _ = (5 + 4 * q) ^ 2 - 4 * (1 + q) ^ 2 * (2 + 2 * q) := by rw [hs]
      _ = 1 - 8 * (q ^ 2 - 2) * (q + 1) := by ring
      _ = 1 := by rw [hq]; ring
  calc _ = ((5 + 4 * q) ^ 2 - (2 * (1 + q) * s) ^ 2) * (u 0 * v 0 - u 2 * v 2) + u 1 * v 1 := by
            ring
    _ = 1 * (u 0 * v 0 - u 2 * v 2) + u 1 * v 1 := by rw [hid]
    _ = u 0 * v 0 + u 1 * v 1 - u 2 * v 2 := by ring

private lemma rot45_mul_inv (q : ℝ) (hq : q ^ 2 = 2) :
    mat3Mul (rot45 q) (rot45Inv q) = mat3Id := by
  funext i j
  revert j; refine fin3_elim ?_ ?_ ?_ <;>
  (revert i; refine fin3_elim ?_ ?_ ?_) <;>
  (unfold mat3Mul rot45 rot45Inv mat3Id; simp;
   first | done | (calc _ = q ^ 2 / 2 := by ring
                     _ = 1 := by rw [hq]; ring))

private lemma rot45Inv_mul (q : ℝ) (hq : q ^ 2 = 2) :
    mat3Mul (rot45Inv q) (rot45 q) = mat3Id := by
  funext i j
  revert j; refine fin3_elim ?_ ?_ ?_ <;>
  (revert i; refine fin3_elim ?_ ?_ ?_) <;>
  (unfold mat3Mul rot45 rot45Inv mat3Id; simp;
   first | done | (calc _ = q ^ 2 / 2 := by ring
                     _ = 1 := by rw [hq]; ring))

private lemma bolzaT_mul_inv (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (bolzaT q s) (bolzaTInv q s) = mat3Id := by
  have hid : (5 + 4 * q) ^ 2 - (2 * (1 + q) * s) ^ 2 = 1 := by
    calc (5 + 4 * q) ^ 2 - (2 * (1 + q) * s) ^ 2
        = (5 + 4 * q) ^ 2 - 4 * (1 + q) ^ 2 * s ^ 2 := by ring
      _ = (5 + 4 * q) ^ 2 - 4 * (1 + q) ^ 2 * (2 + 2 * q) := by rw [hs]
      _ = 1 - 8 * (q ^ 2 - 2) * (q + 1) := by ring
      _ = 1 := by rw [hq]; ring
  funext i j
  revert j; refine fin3_elim ?_ ?_ ?_ <;>
  (revert i; refine fin3_elim ?_ ?_ ?_) <;>
  (unfold mat3Mul bolzaT bolzaTInv mat3Id; simp;
   first | done | (ring; done) | (calc _ = (5 + 4 * q) ^ 2 - (2 * (1 + q) * s) ^ 2 := by ring
                     _ = 1 := hid))

private lemma bolzaTInv_mul (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (bolzaTInv q s) (bolzaT q s) = mat3Id := by
  have hid : (5 + 4 * q) ^ 2 - (2 * (1 + q) * s) ^ 2 = 1 := by
    calc (5 + 4 * q) ^ 2 - (2 * (1 + q) * s) ^ 2
        = (5 + 4 * q) ^ 2 - 4 * (1 + q) ^ 2 * s ^ 2 := by ring
      _ = (5 + 4 * q) ^ 2 - 4 * (1 + q) ^ 2 * (2 + 2 * q) := by rw [hs]
      _ = 1 - 8 * (q ^ 2 - 2) * (q + 1) := by ring
      _ = 1 := by rw [hq]; ring
  funext i j
  revert j; refine fin3_elim ?_ ?_ ?_ <;>
  (revert i; refine fin3_elim ?_ ?_ ?_) <;>
  (unfold mat3Mul bolzaT bolzaTInv mat3Id; simp;
   first | done | (ring; done) | (calc _ = (5 + 4 * q) ^ 2 - (2 * (1 + q) * s) ^ 2 := by ring
                     _ = 1 := hid))

private def bolzaW (q s : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => -14 - 10 * q
  | 0, 1 => 9 + 6 * q
  | 0, 2 => (8 + 5 * q) * s
  | 1, 0 => 3 + 2 * q
  | 1, 1 => -2 - 2 * q
  | 1, 2 => (-2 - q) * s
  | 2, 0 => (-6 - 5 * q) * s
  | 2, 1 => (4 + 3 * q) * s
  | 2, 2 => 17 + 12 * q

private def bolzaW2 (q s : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => -29 - 20 * q
  | 0, 1 => 12 + 8 * q
  | 0, 2 => (14 + 10 * q) * s
  | 1, 0 => 12 + 8 * q
  | 1, 1 => -5 - 4 * q
  | 1, 2 => (-6 - 4 * q) * s
  | 2, 0 => (-14 - 10 * q) * s
  | 2, 1 => (6 + 4 * q) * s
  | 2, 2 => 33 + 24 * q

private lemma rot45_pow4 (q : ℝ) (hq : q ^ 2 = 2) :
    mat3Mul (rot45 q) (mat3Mul (rot45 q) (mat3Mul (rot45 q) (rot45 q))) =
    fun i j => if i = j then (if i = 2 then 1 else -1) else 0 := by
  have hq4 : q ^ 4 = 4 := by calc q ^ 4 = (q ^ 2) ^ 2 := by ring
                               _ = 4 := by rw [hq]; ring
  funext i j
  revert j; refine fin3_elim ?_ ?_ ?_ <;>
  (revert i; refine fin3_elim ?_ ?_ ?_) <;>
  (unfold mat3Mul rot45; simp;
   first | done | (calc _ = -(q ^ 4) / 4 := by ring
                     _ = -1 := by rw [hq4]; ring))

private lemma rot45_pow4_conj_T (q s : ℝ) (hq : q ^ 2 = 2) :
    let R4 := mat3Mul (rot45 q) (mat3Mul (rot45 q) (mat3Mul (rot45 q) (rot45 q)))
    mat3Mul R4 (bolzaT q s) = mat3Mul (bolzaTInv q s) R4 := by
  dsimp only
  rw [rot45_pow4 q hq]
  funext i j
  revert j; refine fin3_elim ?_ ?_ ?_ <;>
  (revert i; refine fin3_elim ?_ ?_ ?_) <;>
  (unfold mat3Mul bolzaT bolzaTInv; simp)

private lemma rot45_pow4_sq (q : ℝ) (hq : q ^ 2 = 2) :
    let R4 := mat3Mul (rot45 q) (mat3Mul (rot45 q) (mat3Mul (rot45 q) (rot45 q)))
    mat3Mul R4 R4 = mat3Id := by
  dsimp only
  rw [rot45_pow4 q hq]
  funext i j
  revert j; refine fin3_elim ?_ ?_ ?_ <;>
  (revert i; refine fin3_elim ?_ ?_ ?_) <;>
  (unfold mat3Mul mat3Id; simp)

private noncomputable def bolzaTR (q s : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 5 * q / 2 + 4
  | 0, 1 => -(5 * q / 2) - 4
  | 0, 2 => 2 * (1 + q) * s
  | 1, 0 => q / 2
  | 1, 1 => q / 2
  | 1, 2 => 0
  | 2, 0 => (2 + q) * s
  | 2, 1 => -((2 + q) * s)
  | 2, 2 => 5 + 4 * q

private noncomputable def bolzaTiR (q s : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 5 * q / 2 + 4
  | 0, 1 => -(5 * q / 2) - 4
  | 0, 2 => -(2 * (1 + q) * s)
  | 1, 0 => q / 2
  | 1, 1 => q / 2
  | 1, 2 => 0
  | 2, 0 => -((2 + q) * s)
  | 2, 1 => (2 + q) * s
  | 2, 2 => 5 + 4 * q

private lemma bolzaTR_eq (q s : ℝ) (hq : q ^ 2 = 2) :
    mat3Mul (bolzaT q s) (rot45 q) = bolzaTR q s := by
  funext i j
  revert j; refine fin3_elim ?_ ?_ ?_
  · revert i; refine fin3_elim ?_ ?_ ?_
    · simp only [mat3Mul, bolzaT, rot45, bolzaTR]
      calc _ = (5*q/2 + 4) + (2) * (q ^ 2 - 2) := by ring
        _ = _ := by rw [hq]; ring
    · simp only [mat3Mul, bolzaT, rot45, bolzaTR]; ring
    · simp only [mat3Mul, bolzaT, rot45, bolzaTR]
      calc _ = (s*(q + 2)) + (s) * (q ^ 2 - 2) := by ring
        _ = _ := by rw [hq]; ring
  · revert i; refine fin3_elim ?_ ?_ ?_
    · simp only [mat3Mul, bolzaT, rot45, bolzaTR]
      calc _ = (-5*q/2 - 4) + (-2) * (q ^ 2 - 2) := by ring
        _ = _ := by rw [hq]; ring
    · simp only [mat3Mul, bolzaT, rot45, bolzaTR]; ring
    · simp only [mat3Mul, bolzaT, rot45, bolzaTR]
      calc _ = (s*(-q - 2)) + (-s) * (q ^ 2 - 2) := by ring
        _ = _ := by rw [hq]; ring
  · revert i; refine fin3_elim ?_ ?_ ?_
    · simp only [mat3Mul, bolzaT, rot45, bolzaTR]; ring
    · simp only [mat3Mul, bolzaT, rot45, bolzaTR]; ring
    · simp only [mat3Mul, bolzaT, rot45, bolzaTR]; ring

private lemma bolzaTiR_eq (q s : ℝ) (hq : q ^ 2 = 2) :
    mat3Mul (bolzaTInv q s) (rot45 q) = bolzaTiR q s := by
  funext i j
  revert j; refine fin3_elim ?_ ?_ ?_
  · revert i; refine fin3_elim ?_ ?_ ?_
    · simp only [mat3Mul, bolzaTInv, rot45, bolzaTiR]
      calc _ = (5*q/2 + 4) + (2) * (q ^ 2 - 2) := by ring
        _ = _ := by rw [hq]; ring
    · simp only [mat3Mul, bolzaTInv, rot45, bolzaTiR]; ring
    · simp only [mat3Mul, bolzaTInv, rot45, bolzaTiR]
      calc _ = (s*(-q - 2)) + (-s) * (q ^ 2 - 2) := by ring
        _ = _ := by rw [hq]; ring
  · revert i; refine fin3_elim ?_ ?_ ?_
    · simp only [mat3Mul, bolzaTInv, rot45, bolzaTiR]
      calc _ = (-5*q/2 - 4) + (-2) * (q ^ 2 - 2) := by ring
        _ = _ := by rw [hq]; ring
    · simp only [mat3Mul, bolzaTInv, rot45, bolzaTiR]; ring
    · simp only [mat3Mul, bolzaTInv, rot45, bolzaTiR]
      calc _ = (s*(q + 2)) + (s) * (q ^ 2 - 2) := by ring
        _ = _ := by rw [hq]; ring
  · revert i; refine fin3_elim ?_ ?_ ?_
    · simp only [mat3Mul, bolzaTInv, rot45, bolzaTiR]; ring
    · simp only [mat3Mul, bolzaTInv, rot45, bolzaTiR]; ring
    · simp only [mat3Mul, bolzaTInv, rot45, bolzaTiR]; ring

private lemma bolzaW_eq (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (bolzaT q s) (mat3Mul (rot45 q) (mat3Mul (bolzaTInv q s) (rot45 q))) =
    bolzaW q s := by
  rw [← mat3Mul_assoc, bolzaTR_eq q s hq, bolzaTiR_eq q s hq]
  funext i j
  revert j; refine fin3_elim ?_ ?_ ?_
  · revert i; refine fin3_elim ?_ ?_ ?_
    · simp only [mat3Mul, bolzaTR, bolzaTiR, bolzaW]
      calc _ = (-10*q - 14) + (-2*q^2 - 6*q - 4) * (s ^ 2 - (2 + 2 * q)) + (-4*q - 11) * (q ^ 2 - 2) := by ring
        _ = _ := by rw [hs, hq]; ring
    · simp only [mat3Mul, bolzaTR, bolzaTiR, bolzaW]
      calc _ = (2*q + 3) + (3/2) * (q ^ 2 - 2) := by ring
        _ = _ := by rw [hq]; ring
    · simp only [mat3Mul, bolzaTR, bolzaTiR, bolzaW]
      calc _ = (s*(-5*q - 6)) + (-2*s) * (q ^ 2 - 2) := by ring
        _ = _ := by rw [hq]; ring
  · revert i; refine fin3_elim ?_ ?_ ?_
    · simp only [mat3Mul, bolzaTR, bolzaTiR, bolzaW]
      calc _ = (6*q + 9) + (2*q^2 + 6*q + 4) * (s ^ 2 - (2 + 2 * q)) + (4*q + 17/2) * (q ^ 2 - 2) := by ring
        _ = _ := by rw [hs, hq]; ring
    · simp only [mat3Mul, bolzaTR, bolzaTiR, bolzaW]
      calc _ = (-2*q - 2) + (-1) * (q ^ 2 - 2) := by ring
        _ = _ := by rw [hq]; ring
    · simp only [mat3Mul, bolzaTR, bolzaTiR, bolzaW]
      calc _ = (s*(3*q + 4)) + (s) * (q ^ 2 - 2) := by ring
        _ = _ := by rw [hq]; ring
  · revert i; refine fin3_elim ?_ ?_ ?_
    · simp only [mat3Mul, bolzaTR, bolzaTiR, bolzaW]
      calc _ = (s*(5*q + 8)) + (3*s) * (q ^ 2 - 2) := by ring
        _ = _ := by rw [hq]; ring
    · simp only [mat3Mul, bolzaTR, bolzaTiR, bolzaW]
      calc _ = (s*(-q - 2)) + (-s) * (q ^ 2 - 2) := by ring
        _ = _ := by rw [hq]; ring
    · simp only [mat3Mul, bolzaTR, bolzaTiR, bolzaW]
      calc _ = (12*q + 17) + (-2*q^2 - 6*q - 4) * (s ^ 2 - (2 + 2 * q)) + (-4*q) * (q ^ 2 - 2) := by ring
        _ = _ := by rw [hs, hq]; ring

private lemma bolzaW2_eq (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (bolzaW q s) (bolzaW q s) = bolzaW2 q s := by
  funext i j
  revert j; refine fin3_elim ?_ ?_ ?_
  · revert i; refine fin3_elim ?_ ?_ ?_
    · simp only [mat3Mul, bolzaW, bolzaW2]
      calc _ = (-20*q - 29) + (-25*q^2 - 70*q - 48) * (s ^ 2 - (2 + 2 * q)) + (-50*q - 78) * (q ^ 2 - 2) := by ring
        _ = _ := by rw [hs, hq]; ring
    · simp only [mat3Mul, bolzaW, bolzaW2]
      calc _ = (8*q + 12) + (5*q^2 + 16*q + 12) * (s ^ 2 - (2 + 2 * q)) + (10*q + 18) * (q ^ 2 - 2) := by ring
        _ = _ := by rw [hs, hq]; ring
    · simp only [mat3Mul, bolzaW, bolzaW2]
      calc _ = (s*(-10*q - 14)) + (-4*s) * (q ^ 2 - 2) := by ring
        _ = _ := by rw [hq]; ring
  · revert i; refine fin3_elim ?_ ?_ ?_
    · simp only [mat3Mul, bolzaW, bolzaW2]
      calc _ = (8*q + 12) + (15*q^2 + 44*q + 32) * (s ^ 2 - (2 + 2 * q)) + (30*q + 46) * (q ^ 2 - 2) := by ring
        _ = _ := by rw [hs, hq]; ring
    · simp only [mat3Mul, bolzaW, bolzaW2]
      calc _ = (-4*q - 5) + (-3*q^2 - 10*q - 8) * (s ^ 2 - (2 + 2 * q)) + (-6*q - 10) * (q ^ 2 - 2) := by ring
        _ = _ := by rw [hs, hq]; ring
    · simp only [mat3Mul, bolzaW, bolzaW2]; ring
  · revert i; refine fin3_elim ?_ ?_ ?_
    · simp only [mat3Mul, bolzaW, bolzaW2]
      calc _ = (s*(10*q + 14)) + (4*s) * (q ^ 2 - 2) := by ring
        _ = _ := by rw [hq]; ring
    · simp only [mat3Mul, bolzaW, bolzaW2]; ring
    · simp only [mat3Mul, bolzaW, bolzaW2]
      calc _ = (24*q + 33) + (-28*q^2 - 80*q - 56) * (s ^ 2 - (2 + 2 * q)) + (-56*q - 72) * (q ^ 2 - 2) := by ring
        _ = _ := by rw [hs, hq]; ring

private lemma bolzaW2_sq (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (bolzaW2 q s) (bolzaW2 q s) = mat3Id := by
  funext i j
  revert j; refine fin3_elim ?_ ?_ ?_
  · revert i; refine fin3_elim ?_ ?_ ?_
    · simp [mat3Mul, bolzaW2, mat3Id]
      calc _ = (1) + (-100*q^2 - 280*q - 196) * (s ^ 2 - (2 + 2 * q)) + (-200*q - 296) * (q ^ 2 - 2) := by ring
        _ = _ := by rw [hs, hq]; ring
    · simp [mat3Mul, bolzaW2, mat3Id]
      calc _ = (0) + (40*q^2 + 116*q + 84) * (s ^ 2 - (2 + 2 * q)) + (80*q + 120) * (q ^ 2 - 2) := by ring
        _ = _ := by rw [hs, hq]; ring
    · simp [mat3Mul, bolzaW2, mat3Id]
      calc _ = (0) + (-8*s) * (q ^ 2 - 2) := by ring
        _ = _ := by rw [hq]; ring
  · revert i; refine fin3_elim ?_ ?_ ?_
    · simp [mat3Mul, bolzaW2, mat3Id]
      calc _ = (0) + (40*q^2 + 116*q + 84) * (s ^ 2 - (2 + 2 * q)) + (80*q + 120) * (q ^ 2 - 2) := by ring
        _ = _ := by rw [hs, hq]; ring
    · simp [mat3Mul, bolzaW2, mat3Id]
      calc _ = (1) + (-16*q^2 - 48*q - 36) * (s ^ 2 - (2 + 2 * q)) + (-32*q - 48) * (q ^ 2 - 2) := by ring
        _ = _ := by rw [hs, hq]; ring
    · simp [mat3Mul, bolzaW2, mat3Id]; first | done | ring
  · revert i; refine fin3_elim ?_ ?_ ?_
    · simp [mat3Mul, bolzaW2, mat3Id]
      calc _ = (0) + (8*s) * (q ^ 2 - 2) := by ring
        _ = _ := by rw [hq]; ring
    · simp [mat3Mul, bolzaW2, mat3Id]; first | done | ring
    · simp [mat3Mul, bolzaW2, mat3Id]
      calc _ = (1) + (-116*q^2 - 328*q - 232) * (s ^ 2 - (2 + 2 * q)) + (-232*q - 312) * (q ^ 2 - 2) := by ring
        _ = _ := by rw [hs, hq]; ring

private lemma part1_proof (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    (∀ k : Fin 4, ∀ u v : Fin 3 → ℝ,
       minkInner (mat3Vec (bolzaGen q s k) u) (mat3Vec (bolzaGen q s k) v) = minkInner u v) ∧
    (∀ k : Fin 4,
       mat3Mul (bolzaGen q s k) (bolzaGenInv q s k) = mat3Id ∧
       mat3Mul (bolzaGenInv q s k) (bolzaGen q s k) = mat3Id) ∧
    (let a := bolzaGen q s 0
     let b' := bolzaGenInv q s 1
     let c := bolzaGen q s 2
     let d' := bolzaGenInv q s 3
     let aInv := bolzaGenInv q s 0
     let b'Inv := bolzaGen q s 1
     let cInv := bolzaGenInv q s 2
     let d'Inv := bolzaGen q s 3
     mat3Mul a (mat3Mul b' (mat3Mul c (mat3Mul d'
       (mat3Mul aInv (mat3Mul b'Inv (mat3Mul cInv d'Inv)))))) = mat3Id) := by
  have hRRi := rot45_mul_inv q hq
  have hRiR := rot45Inv_mul q hq
  have hTTi := bolzaT_mul_inv q s hq hs
  have hTiT := bolzaTInv_mul q s hq hs
  have hRRi_l : ∀ X, mat3Mul (rot45 q) (mat3Mul (rot45Inv q) X) = X := fun X => by
    rw [← mat3Mul_assoc, hRRi, mat3Mul_id_left]
  have hRiR_l : ∀ X, mat3Mul (rot45Inv q) (mat3Mul (rot45 q) X) = X := fun X => by
    rw [← mat3Mul_assoc, hRiR, mat3Mul_id_left]
  have hTTi_l : ∀ X, mat3Mul (bolzaT q s) (mat3Mul (bolzaTInv q s) X) = X := fun X => by
    rw [← mat3Mul_assoc, hTTi, mat3Mul_id_left]
  have hTiT_l : ∀ X, mat3Mul (bolzaTInv q s) (mat3Mul (bolzaT q s) X) = X := fun X => by
    rw [← mat3Mul_assoc, hTiT, mat3Mul_id_left]
  refine ⟨?_, ?_, ?_⟩
  · refine fin4_elim ?_ ?_ ?_ ?_
    · intro u v; exact minkInner_bolzaT q s hq hs u v
    · intro u v
      unfold bolzaGen
      simp only [mat3Vec_mul]
      rw [minkInner_rot45 q hq, minkInner_bolzaT q s hq hs, minkInner_rot45Inv q hq]
    · intro u v
      unfold bolzaGen
      simp only [mat3Vec_mul]
      rw [minkInner_rot45 q hq, minkInner_rot45 q hq, minkInner_bolzaT q s hq hs,
          minkInner_rot45Inv q hq, minkInner_rot45Inv q hq]
    · intro u v
      unfold bolzaGen
      simp only [mat3Vec_mul]
      rw [minkInner_rot45 q hq, minkInner_rot45 q hq, minkInner_rot45 q hq,
          minkInner_bolzaT q s hq hs,
          minkInner_rot45Inv q hq, minkInner_rot45Inv q hq, minkInner_rot45Inv q hq]
  · refine fin4_elim ?_ ?_ ?_ ?_
    · exact ⟨hTTi, hTiT⟩
    · constructor
      · unfold bolzaGen bolzaGenInv
        simp only [mat3Mul_assoc, hRiR_l, hTTi_l, hRRi]
      · unfold bolzaGen bolzaGenInv
        simp only [mat3Mul_assoc, hRiR_l, hTiT_l, hRRi]
    · constructor
      · unfold bolzaGen bolzaGenInv
        simp only [mat3Mul_assoc, hRiR_l, hTTi_l, hRRi_l, hRRi]
      · unfold bolzaGen bolzaGenInv
        simp only [mat3Mul_assoc, hRiR_l, hTiT_l, hRRi_l, hRRi]
    · constructor
      · unfold bolzaGen bolzaGenInv
        simp only [mat3Mul_assoc, hRiR_l, hTTi_l, hRRi_l, hRRi]
      · unfold bolzaGen bolzaGenInv
        simp only [mat3Mul_assoc, hRiR_l, hTiT_l, hRRi_l, hRRi]
  · dsimp only
    unfold bolzaGen bolzaGenInv
    set R := rot45 q
    set Ri := rot45Inv q
    set T := bolzaT q s
    set Ti := bolzaTInv q s
    have hRRi' : mat3Mul R Ri = mat3Id := hRRi
    have hRiR' : mat3Mul Ri R = mat3Id := hRiR
    have hR4T : mat3Mul (mat3Mul R (mat3Mul R (mat3Mul R R))) T =
        mat3Mul Ti (mat3Mul R (mat3Mul R (mat3Mul R R))) := rot45_pow4_conj_T q s hq
    have hR4sq : mat3Mul (mat3Mul R (mat3Mul R (mat3Mul R R)))
        (mat3Mul R (mat3Mul R (mat3Mul R R))) = mat3Id := rot45_pow4_sq q hq
    have hRRi_l' : ∀ X, mat3Mul R (mat3Mul Ri X) = X := hRRi_l
    have hRiR_l' : ∀ X, mat3Mul Ri (mat3Mul R X) = X := hRiR_l
    have hR4Ri : mat3Mul (mat3Mul R (mat3Mul R (mat3Mul R R))) (mat3Mul Ri (mat3Mul Ri (mat3Mul Ri Ri))) =
        mat3Id := by
      simp only [mat3Mul_assoc, hRRi_l', hRRi']
    have hR4_inv : mat3Mul Ri (mat3Mul Ri (mat3Mul Ri Ri)) = mat3Mul R (mat3Mul R (mat3Mul R R)) := by
      calc mat3Mul Ri (mat3Mul Ri (mat3Mul Ri Ri))
          = mat3Mul mat3Id (mat3Mul Ri (mat3Mul Ri (mat3Mul Ri Ri))) := (mat3Mul_id_left _).symm
        _ = mat3Mul (mat3Mul (mat3Mul R (mat3Mul R (mat3Mul R R))) (mat3Mul R (mat3Mul R (mat3Mul R R))))
              (mat3Mul Ri (mat3Mul Ri (mat3Mul Ri Ri))) := by rw [← hR4sq]
        _ = mat3Mul (mat3Mul R (mat3Mul R (mat3Mul R R)))
              (mat3Mul (mat3Mul R (mat3Mul R (mat3Mul R R))) (mat3Mul Ri (mat3Mul Ri (mat3Mul Ri Ri)))) := by
            rw [mat3Mul_assoc]
        _ = mat3Mul R (mat3Mul R (mat3Mul R R)) := by rw [hR4Ri, mat3Mul_id_right]
    have hhalf :
        mat3Mul T (mat3Mul (mat3Mul R (mat3Mul Ti Ri))
          (mat3Mul (mat3Mul R (mat3Mul R (mat3Mul T (mat3Mul Ri Ri))))
            (mat3Mul R (mat3Mul R (mat3Mul R (mat3Mul Ti (mat3Mul Ri (mat3Mul Ri Ri)))))))) =
        mat3Mul (bolzaW2 q s) (mat3Mul R (mat3Mul R (mat3Mul R R))) := by
      have hW := bolzaW_eq q s hq hs
      have hW2 := bolzaW2_eq q s hq hs
      have hsimp :
          mat3Mul T (mat3Mul (mat3Mul R (mat3Mul Ti Ri))
            (mat3Mul (mat3Mul R (mat3Mul R (mat3Mul T (mat3Mul Ri Ri))))
              (mat3Mul R (mat3Mul R (mat3Mul R (mat3Mul Ti (mat3Mul Ri (mat3Mul Ri Ri)))))))) =
          mat3Mul (mat3Mul (mat3Mul T (mat3Mul R (mat3Mul Ti R)))
                           (mat3Mul T (mat3Mul R (mat3Mul Ti R))))
                  (mat3Mul Ri (mat3Mul Ri (mat3Mul Ri Ri))) := by
        simp only [mat3Mul_assoc, hRiR_l', hRRi_l']
      rw [hsimp, hW, hW2, hR4_inv]
    have hR4Ti : mat3Mul (mat3Mul R (mat3Mul R (mat3Mul R R))) Ti =
        mat3Mul T (mat3Mul R (mat3Mul R (mat3Mul R R))) := by
      calc mat3Mul (mat3Mul R (mat3Mul R (mat3Mul R R))) Ti
          = mat3Mul (mat3Mul (mat3Mul R (mat3Mul R (mat3Mul R R))) Ti) mat3Id := (mat3Mul_id_right _).symm
        _ = mat3Mul (mat3Mul (mat3Mul R (mat3Mul R (mat3Mul R R))) Ti)
              (mat3Mul (mat3Mul R (mat3Mul R (mat3Mul R R))) (mat3Mul R (mat3Mul R (mat3Mul R R)))) := by
            rw [← hR4sq]
        _ = mat3Mul (mat3Mul R (mat3Mul R (mat3Mul R R)))
              (mat3Mul (mat3Mul Ti (mat3Mul R (mat3Mul R (mat3Mul R R))))
                       (mat3Mul R (mat3Mul R (mat3Mul R R)))) := by simp only [mat3Mul_assoc]
        _ = mat3Mul (mat3Mul R (mat3Mul R (mat3Mul R R)))
              (mat3Mul (mat3Mul (mat3Mul R (mat3Mul R (mat3Mul R R))) T)
                       (mat3Mul R (mat3Mul R (mat3Mul R R)))) := by rw [← hR4T]
        _ = mat3Mul (mat3Mul (mat3Mul R (mat3Mul R (mat3Mul R R))) (mat3Mul R (mat3Mul R (mat3Mul R R))))
              (mat3Mul T (mat3Mul R (mat3Mul R (mat3Mul R R)))) := by simp only [mat3Mul_assoc]
        _ = mat3Mul T (mat3Mul R (mat3Mul R (mat3Mul R R))) := by rw [hR4sq, mat3Mul_id_left]
    have hR4R : mat3Mul (mat3Mul R (mat3Mul R (mat3Mul R R))) R =
        mat3Mul R (mat3Mul R (mat3Mul R (mat3Mul R R))) := by
      simp only [mat3Mul_assoc]
    have hR4Ri1 : mat3Mul (mat3Mul R (mat3Mul R (mat3Mul R R))) Ri =
        mat3Mul Ri (mat3Mul R (mat3Mul R (mat3Mul R R))) := by
      calc mat3Mul (mat3Mul R (mat3Mul R (mat3Mul R R))) Ri
          = mat3Mul Ri (mat3Mul R (mat3Mul (mat3Mul R (mat3Mul R (mat3Mul R R))) Ri)) := by
            simp only [← mat3Mul_assoc, hRiR', mat3Mul_id_left]
        _ = mat3Mul Ri (mat3Mul R (mat3Mul R (mat3Mul R R))) := by
            simp only [mat3Mul_assoc, hRRi', mat3Mul_id_right]
    have hsecond :
        mat3Mul (mat3Mul R (mat3Mul R (mat3Mul R R)))
          (mat3Mul Ti (mat3Mul (mat3Mul R (mat3Mul T Ri))
            (mat3Mul (mat3Mul R (mat3Mul R (mat3Mul Ti (mat3Mul Ri Ri))))
              (mat3Mul R (mat3Mul R (mat3Mul R (mat3Mul T (mat3Mul Ri (mat3Mul Ri Ri))))))))) =
        mat3Mul (bolzaW2 q s) mat3Id := by
      have hcomm :
          mat3Mul (mat3Mul R (mat3Mul R (mat3Mul R R)))
            (mat3Mul Ti (mat3Mul (mat3Mul R (mat3Mul T Ri))
              (mat3Mul (mat3Mul R (mat3Mul R (mat3Mul Ti (mat3Mul Ri Ri))))
                (mat3Mul R (mat3Mul R (mat3Mul R (mat3Mul T (mat3Mul Ri (mat3Mul Ri Ri))))))))) =
          mat3Mul (mat3Mul T (mat3Mul (mat3Mul R (mat3Mul Ti Ri))
            (mat3Mul (mat3Mul R (mat3Mul R (mat3Mul T (mat3Mul Ri Ri))))
              (mat3Mul R (mat3Mul R (mat3Mul R (mat3Mul Ti (mat3Mul Ri (mat3Mul Ri Ri)))))))))
            (mat3Mul R (mat3Mul R (mat3Mul R R))) := by
        generalize mat3Mul R (mat3Mul R (mat3Mul R R)) = R4 at hR4T hR4Ti hR4R hR4Ri1 ⊢
        have hR4T_l : ∀ X, mat3Mul R4 (mat3Mul T X) = mat3Mul Ti (mat3Mul R4 X) := fun X => by
          rw [← mat3Mul_assoc, hR4T, mat3Mul_assoc]
        have hR4Ti_l : ∀ X, mat3Mul R4 (mat3Mul Ti X) = mat3Mul T (mat3Mul R4 X) := fun X => by
          rw [← mat3Mul_assoc, hR4Ti, mat3Mul_assoc]
        have hR4R_l : ∀ X, mat3Mul R4 (mat3Mul R X) = mat3Mul R (mat3Mul R4 X) := fun X => by
          rw [← mat3Mul_assoc, hR4R, mat3Mul_assoc]
        have hR4Ri_l : ∀ X, mat3Mul R4 (mat3Mul Ri X) = mat3Mul Ri (mat3Mul R4 X) := fun X => by
          rw [← mat3Mul_assoc, hR4Ri1, mat3Mul_assoc]
        simp only [mat3Mul_assoc, hR4T_l, hR4Ti_l, hR4R_l, hR4Ri_l, hR4Ri1]
      rw [hcomm, hhalf, mat3Mul_assoc, hR4sq]
    have hsplit :
        mat3Mul T (mat3Mul (mat3Mul R (mat3Mul Ti Ri))
          (mat3Mul (mat3Mul R (mat3Mul R (mat3Mul T (mat3Mul Ri Ri))))
            (mat3Mul (mat3Mul R (mat3Mul R (mat3Mul R (mat3Mul Ti (mat3Mul Ri (mat3Mul Ri Ri))))))
              (mat3Mul Ti (mat3Mul (mat3Mul R (mat3Mul T Ri))
                (mat3Mul (mat3Mul R (mat3Mul R (mat3Mul Ti (mat3Mul Ri Ri))))
                  (mat3Mul R (mat3Mul R (mat3Mul R (mat3Mul T (mat3Mul Ri (mat3Mul Ri Ri)))))))))))) =
        mat3Mul
          (mat3Mul T (mat3Mul (mat3Mul R (mat3Mul Ti Ri))
            (mat3Mul (mat3Mul R (mat3Mul R (mat3Mul T (mat3Mul Ri Ri))))
              (mat3Mul R (mat3Mul R (mat3Mul R (mat3Mul Ti (mat3Mul Ri (mat3Mul Ri Ri)))))))))
          (mat3Mul Ti (mat3Mul (mat3Mul R (mat3Mul T Ri))
            (mat3Mul (mat3Mul R (mat3Mul R (mat3Mul Ti (mat3Mul Ri Ri))))
              (mat3Mul R (mat3Mul R (mat3Mul R (mat3Mul T (mat3Mul Ri (mat3Mul Ri Ri))))))))) := by
      simp only [mat3Mul_assoc]
    rw [hsplit, hhalf, mat3Mul_assoc, hsecond, mat3Mul_id_right, bolzaW2_sq q s hq hs]

private lemma rot45Inv_origin (q : ℝ) : mat3Vec (rot45Inv q) bolzaOrigin = bolzaOrigin := by
  funext i; revert i; refine fin3_elim ?_ ?_ ?_ <;>
  (unfold mat3Vec rot45Inv bolzaOrigin; simp)

private lemma gen_origin (q s : ℝ) (hq : q ^ 2 = 2) :
    (mat3Vec (bolzaGen q s 0) bolzaOrigin = fun i => match i with | 0 => 2 * (1 + q) * s | 1 => 0 | 2 => 5 + 4 * q) ∧
    (mat3Vec (bolzaGenInv q s 0) bolzaOrigin = fun i => match i with | 0 => -(2 * (1 + q) * s) | 1 => 0 | 2 => 5 + 4 * q) ∧
    (mat3Vec (bolzaGen q s 1) bolzaOrigin = fun i => match i with | 0 => (2 + q) * s | 1 => (2 + q) * s | 2 => 5 + 4 * q) ∧
    (mat3Vec (bolzaGenInv q s 1) bolzaOrigin = fun i => match i with | 0 => -((2 + q) * s) | 1 => -((2 + q) * s) | 2 => 5 + 4 * q) ∧
    (mat3Vec (bolzaGen q s 2) bolzaOrigin = fun i => match i with | 0 => 0 | 1 => 2 * (1 + q) * s | 2 => 5 + 4 * q) ∧
    (mat3Vec (bolzaGenInv q s 2) bolzaOrigin = fun i => match i with | 0 => 0 | 1 => -(2 * (1 + q) * s) | 2 => 5 + 4 * q) ∧
    (mat3Vec (bolzaGen q s 3) bolzaOrigin = fun i => match i with | 0 => -((2 + q) * s) | 1 => (2 + q) * s | 2 => 5 + 4 * q) ∧
    (mat3Vec (bolzaGenInv q s 3) bolzaOrigin = fun i => match i with | 0 => (2 + q) * s | 1 => -((2 + q) * s) | 2 => 5 + 4 * q) := by
  have hRi := rot45Inv_origin q
  have h0 : mat3Vec (bolzaGen q s 0) bolzaOrigin =
      fun i => match i with | 0 => 2 * (1 + q) * s | 1 => 0 | 2 => 5 + 4 * q := by
    funext i; revert i; refine fin3_elim ?_ ?_ ?_ <;>
    (unfold bolzaGen mat3Vec bolzaT bolzaOrigin; simp)
  have h0i : mat3Vec (bolzaGenInv q s 0) bolzaOrigin =
      fun i => match i with | 0 => -(2 * (1 + q) * s) | 1 => 0 | 2 => 5 + 4 * q := by
    funext i; revert i; refine fin3_elim ?_ ?_ ?_ <;>
    (unfold bolzaGenInv mat3Vec bolzaTInv bolzaOrigin; simp)
  have h1 : mat3Vec (bolzaGen q s 1) bolzaOrigin =
      fun i => match i with | 0 => (2 + q) * s | 1 => (2 + q) * s | 2 => 5 + 4 * q := by
    have hstep : mat3Vec (bolzaGen q s 1) bolzaOrigin = mat3Vec (rot45 q) (mat3Vec (bolzaGen q s 0) bolzaOrigin) := by
      unfold bolzaGen; simp only [mat3Vec_mul, hRi]
    rw [hstep, h0]
    funext i; revert i; refine fin3_elim ?_ ?_ ?_
    · simp [mat3Vec, rot45]; calc q / 2 * (2 * (1 + q) * s) = (q + q ^ 2) * s := by ring
                                _ = (q + 2) * s := by rw [hq]
                                _ = (2 + q) * s := by ring
    · simp [mat3Vec, rot45]; calc q / 2 * (2 * (1 + q) * s) = (q + q ^ 2) * s := by ring
                                _ = (q + 2) * s := by rw [hq]
                                _ = (2 + q) * s := by ring
    · simp [mat3Vec, rot45]
  have h1i : mat3Vec (bolzaGenInv q s 1) bolzaOrigin =
      fun i => match i with | 0 => -((2 + q) * s) | 1 => -((2 + q) * s) | 2 => 5 + 4 * q := by
    have hstep : mat3Vec (bolzaGenInv q s 1) bolzaOrigin = mat3Vec (rot45 q) (mat3Vec (bolzaGenInv q s 0) bolzaOrigin) := by
      unfold bolzaGenInv; simp only [mat3Vec_mul, hRi]
    rw [hstep, h0i]
    funext i; revert i; refine fin3_elim ?_ ?_ ?_
    · simp [mat3Vec, rot45]; calc q / 2 * (2 * (1 + q) * s) = (q + q ^ 2) * s := by ring
                                _ = (q + 2) * s := by rw [hq]
                                _ = (2 + q) * s := by ring
    · simp [mat3Vec, rot45]; calc q / 2 * (2 * (1 + q) * s) = (q + q ^ 2) * s := by ring
                                _ = (q + 2) * s := by rw [hq]
                                _ = (2 + q) * s := by ring
    · simp [mat3Vec, rot45]
  have h2 : mat3Vec (bolzaGen q s 2) bolzaOrigin =
      fun i => match i with | 0 => 0 | 1 => 2 * (1 + q) * s | 2 => 5 + 4 * q := by
    have hstep : mat3Vec (bolzaGen q s 2) bolzaOrigin = mat3Vec (rot45 q) (mat3Vec (bolzaGen q s 1) bolzaOrigin) := by
      unfold bolzaGen; simp only [mat3Vec_mul, hRi]
    rw [hstep, h1]
    funext i; revert i; refine fin3_elim ?_ ?_ ?_
    · simp [mat3Vec, rot45]
    · simp [mat3Vec, rot45]; calc q / 2 * ((2 + q) * s) + q / 2 * ((2 + q) * s) = (2 * q + q ^ 2) * s := by ring
                                _ = (2 * q + 2) * s := by rw [hq]
                                _ = 2 * (1 + q) * s := by ring
    · simp [mat3Vec, rot45]
  have h2i : mat3Vec (bolzaGenInv q s 2) bolzaOrigin =
      fun i => match i with | 0 => 0 | 1 => -(2 * (1 + q) * s) | 2 => 5 + 4 * q := by
    have hstep : mat3Vec (bolzaGenInv q s 2) bolzaOrigin = mat3Vec (rot45 q) (mat3Vec (bolzaGenInv q s 1) bolzaOrigin) := by
      unfold bolzaGenInv; simp only [mat3Vec_mul, hRi]
    rw [hstep, h1i]
    funext i; revert i; refine fin3_elim ?_ ?_ ?_
    · simp [mat3Vec, rot45]
    · simp [mat3Vec, rot45]; calc -(q / 2 * ((2 + q) * s)) + -(q / 2 * ((2 + q) * s)) = -((2 * q + q ^ 2) * s) := by ring
                                _ = -((2 * q + 2) * s) := by rw [hq]
                                _ = -(2 * (1 + q) * s) := by ring
    · simp [mat3Vec, rot45]
  have h3 : mat3Vec (bolzaGen q s 3) bolzaOrigin =
      fun i => match i with | 0 => -((2 + q) * s) | 1 => (2 + q) * s | 2 => 5 + 4 * q := by
    have hstep : mat3Vec (bolzaGen q s 3) bolzaOrigin = mat3Vec (rot45 q) (mat3Vec (bolzaGen q s 2) bolzaOrigin) := by
      unfold bolzaGen; simp only [mat3Vec_mul, hRi]
    rw [hstep, h2]
    funext i; revert i; refine fin3_elim ?_ ?_ ?_
    · simp [mat3Vec, rot45]; calc q / 2 * (2 * (1 + q) * s) = (q + q ^ 2) * s := by ring
                                _ = (q + 2) * s := by rw [hq]
                                _ = (2 + q) * s := by ring
    · simp [mat3Vec, rot45]; calc q / 2 * (2 * (1 + q) * s) = (q + q ^ 2) * s := by ring
                                _ = (q + 2) * s := by rw [hq]
                                _ = (2 + q) * s := by ring
    · simp [mat3Vec, rot45]
  have h3i : mat3Vec (bolzaGenInv q s 3) bolzaOrigin =
      fun i => match i with | 0 => (2 + q) * s | 1 => -((2 + q) * s) | 2 => 5 + 4 * q := by
    have hstep : mat3Vec (bolzaGenInv q s 3) bolzaOrigin = mat3Vec (rot45 q) (mat3Vec (bolzaGenInv q s 2) bolzaOrigin) := by
      unfold bolzaGenInv; simp only [mat3Vec_mul, hRi]
    rw [hstep, h2i]
    funext i; revert i; refine fin3_elim ?_ ?_ ?_
    · simp [mat3Vec, rot45]; calc q / 2 * (2 * (1 + q) * s) = (q + q ^ 2) * s := by ring
                                _ = (q + 2) * s := by rw [hq]
                                _ = (2 + q) * s := by ring
    · simp [mat3Vec, rot45]; calc q / 2 * (2 * (1 + q) * s) = (q + q ^ 2) * s := by ring
                                _ = (q + 2) * s := by rw [hq]
                                _ = (2 + q) * s := by ring
    · simp [mat3Vec, rot45]
  exact ⟨h0, h0i, h1, h1i, h2, h2i, h3, h3i⟩

private lemma inDirichlet_iff (q s : ℝ) (hq : q ^ 2 = 2) (hqpos : 0 < q)
    (hs : s ^ 2 = 2 + 2 * q) (hspos : 0 < s) (p : Fin 3 → ℝ) :
    inDirichlet q s p ↔
      (|p 0| ≤ (q - 1) * s * p 2 ∧
       |p 1| ≤ (q - 1) * s * p 2 ∧
       |p 0 + p 1| ≤ (2 - q) * s * p 2 ∧
       |p 0 - p 1| ≤ (2 - q) * s * p 2) := by
  obtain ⟨hg0, hgi0, hg1, hgi1, hg2, hgi2, hg3, hgi3⟩ := gen_origin q s hq
  have h1q_pos : 0 < 1 + q := by linarith
  have h2q_pos : 0 < 2 + q := by linarith
  have hc1_pos : 0 < 2 * (1 + q) * s := mul_pos (mul_pos (by linarith) h1q_pos) hspos
  have hc2_pos : 0 < (2 + q) * s := mul_pos h2q_pos hspos
  have hscale1 : 2 * (1 + q) * s * ((q - 1) * s) = 4 + 4 * q := by
    calc 2 * (1 + q) * s * ((q - 1) * s) = 2 * (q ^ 2 - 1) * s ^ 2 := by ring
      _ = 2 * (2 - 1) * (2 + 2 * q) := by rw [hq, hs]
      _ = 4 + 4 * q := by ring
  have hscale2 : (2 + q) * s * ((2 - q) * s) = 4 + 4 * q := by
    calc (2 + q) * s * ((2 - q) * s) = (4 - q ^ 2) * s ^ 2 := by ring
      _ = (4 - 2) * (2 + 2 * q) := by rw [hq, hs]
      _ = 4 + 4 * q := by ring
  have hpair : ∀ (c a b : ℝ), 0 < c →
      (c * a ≤ c * b ∧ -(c * a) ≤ c * b ↔ |a| ≤ b) := by
    intro c a b hc
    rw [abs_le]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨le_of_mul_le_mul_left (by linarith) hc, le_of_mul_le_mul_left h1 hc⟩
    · rintro ⟨h1, h2⟩
      exact ⟨mul_le_mul_of_nonneg_left h2 (le_of_lt hc),
             by have := mul_le_mul_of_nonneg_left h1 (le_of_lt hc); linarith⟩
  have h0_iff :
      (-minkInner p bolzaOrigin ≤ -minkInner p (mat3Vec (bolzaGen q s 0) bolzaOrigin) ∧
       -minkInner p bolzaOrigin ≤ -minkInner p (mat3Vec (bolzaGenInv q s 0) bolzaOrigin)) ↔
      |p 0| ≤ (q - 1) * s * p 2 := by
    rw [hg0, hgi0]; unfold minkInner bolzaOrigin
    rw [← hpair (2 * (1 + q) * s) (p 0) ((q - 1) * s * p 2) hc1_pos]
    have hmul : 2 * (1 + q) * s * ((q - 1) * s * p 2) = (4 + 4 * q) * p 2 := by
      calc _ = (2 * (1 + q) * s * ((q - 1) * s)) * p 2 := by ring
        _ = (4 + 4 * q) * p 2 := by rw [hscale1]
    rw [hmul]
    constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩)
  have h2_iff :
      (-minkInner p bolzaOrigin ≤ -minkInner p (mat3Vec (bolzaGen q s 2) bolzaOrigin) ∧
       -minkInner p bolzaOrigin ≤ -minkInner p (mat3Vec (bolzaGenInv q s 2) bolzaOrigin)) ↔
      |p 1| ≤ (q - 1) * s * p 2 := by
    rw [hg2, hgi2]; unfold minkInner bolzaOrigin
    rw [← hpair (2 * (1 + q) * s) (p 1) ((q - 1) * s * p 2) hc1_pos]
    have hmul : 2 * (1 + q) * s * ((q - 1) * s * p 2) = (4 + 4 * q) * p 2 := by
      calc _ = (2 * (1 + q) * s * ((q - 1) * s)) * p 2 := by ring
        _ = (4 + 4 * q) * p 2 := by rw [hscale1]
    rw [hmul]
    constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩)
  have h1_iff :
      (-minkInner p bolzaOrigin ≤ -minkInner p (mat3Vec (bolzaGen q s 1) bolzaOrigin) ∧
       -minkInner p bolzaOrigin ≤ -minkInner p (mat3Vec (bolzaGenInv q s 1) bolzaOrigin)) ↔
      |p 0 + p 1| ≤ (2 - q) * s * p 2 := by
    rw [hg1, hgi1]; unfold minkInner bolzaOrigin
    rw [← hpair ((2 + q) * s) (p 0 + p 1) ((2 - q) * s * p 2) hc2_pos]
    have hmul : (2 + q) * s * ((2 - q) * s * p 2) = (4 + 4 * q) * p 2 := by
      calc _ = ((2 + q) * s * ((2 - q) * s)) * p 2 := by ring
        _ = (4 + 4 * q) * p 2 := by rw [hscale2]
    rw [hmul]
    constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩)
  have h3_iff :
      (-minkInner p bolzaOrigin ≤ -minkInner p (mat3Vec (bolzaGen q s 3) bolzaOrigin) ∧
       -minkInner p bolzaOrigin ≤ -minkInner p (mat3Vec (bolzaGenInv q s 3) bolzaOrigin)) ↔
      |p 0 - p 1| ≤ (2 - q) * s * p 2 := by
    rw [hg3, hgi3]; unfold minkInner bolzaOrigin
    rw [← hpair ((2 + q) * s) (p 0 - p 1) ((2 - q) * s * p 2) hc2_pos]
    have hmul : (2 + q) * s * ((2 - q) * s * p 2) = (4 + 4 * q) * p 2 := by
      calc _ = ((2 + q) * s * ((2 - q) * s)) * p 2 := by ring
        _ = (4 + 4 * q) * p 2 := by rw [hscale2]
    rw [hmul]
    constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩)
  unfold inDirichlet
  constructor
  · intro h
    exact ⟨h0_iff.mp (h 0), h2_iff.mp (h 2), h1_iff.mp (h 1), h3_iff.mp (h 3)⟩
  · rintro ⟨c0, c2, c1, c3⟩
    refine fin4_elim (h0_iff.mpr c0) (h1_iff.mpr c1) (h2_iff.mpr c2) (h3_iff.mpr c3)

private lemma octagon_norm_bound {u v A B : ℝ}
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (huA : u ≤ A) (hvA : v ≤ A)
    (huvB : u + v ≤ B) (hAB : A < B) :
    u ^ 2 + v ^ 2 ≤ A ^ 2 + (B - A) ^ 2 ∧
    (u ^ 2 + v ^ 2 = A ^ 2 + (B - A) ^ 2 ↔
      (u = A ∧ v = B - A) ∨ (u = B - A ∧ v = A)) := by
  have hBA_pos : 0 < B - A := sub_pos.mpr hAB
  have hle : u ^ 2 + v ^ 2 ≤ A ^ 2 + (B - A) ^ 2 := by
    rcases le_total (u + v) A with hsmall | hbig
    · have h1 : u ^ 2 + v ^ 2 ≤ (u + v) ^ 2 := by nlinarith
      have h2 : (u + v) ^ 2 ≤ A ^ 2 := by nlinarith
      nlinarith
    · have h1 : 0 ≤ (A - u) * (A - v) := mul_nonneg (sub_nonneg.mpr huA) (sub_nonneg.mpr hvA)
      have h2 : 0 ≤ (B - (u + v)) * ((B - A) + (u + v - A)) :=
        mul_nonneg (sub_nonneg.mpr huvB) (by linarith)
      have hid : A ^ 2 + (B - A) ^ 2 - (u ^ 2 + v ^ 2) =
          2 * ((A - u) * (A - v)) + (B - (u + v)) * ((B - A) + (u + v - A)) := by ring
      linarith
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    rcases le_total (u + v) A with hsmall | hbig
    · have h1 : u ^ 2 + v ^ 2 ≤ A ^ 2 := by nlinarith
      nlinarith
    · have h1 : 0 ≤ (A - u) * (A - v) := mul_nonneg (sub_nonneg.mpr huA) (sub_nonneg.mpr hvA)
      have h2 : 0 ≤ (B - (u + v)) * ((B - A) + (u + v - A)) :=
        mul_nonneg (sub_nonneg.mpr huvB) (by linarith)
      have hid : 2 * ((A - u) * (A - v)) + (B - (u + v)) * ((B - A) + (u + v - A)) = 0 := by
        linarith
      have hterm1 : (A - u) * (A - v) = 0 := by linarith
      have hterm2 : (B - (u + v)) * ((B - A) + (u + v - A)) = 0 := by linarith
      have hsum_pos : 0 < (B - A) + (u + v - A) := by linarith
      have huv_eq : u + v = B := by
        rcases mul_eq_zero.mp hterm2 with h | h
        · linarith
        · linarith
      rcases mul_eq_zero.mp hterm1 with hu_eq | hv_eq
      · left; exact ⟨by linarith, by linarith⟩
      · right; exact ⟨by linarith, by linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring

private lemma part2_and_3_proof (q s : ℝ) (hq : q ^ 2 = 2) (hqpos : 0 < q)
    (hs : s ^ 2 = 2 + 2 * q) (hspos : 0 < s) :
    ((∀ p : Fin 3 → ℝ, isBolzaVertex q s p → onH2 p ∧ inDirichlet q s p) ∧
     isBolzaVertex q s (bolzaV0 q s) ∧
     isBolzaVertex q s (mat3Vec (bolzaGenInv q s 0) (bolzaV0 q s)) ∧
     isBolzaVertex q s (mat3Vec (bolzaGenInv q s 1) (bolzaV0 q s))) ∧
    (∀ p : Fin 3 → ℝ, onH2 p → inDirichlet q s p →
      -minkInner p bolzaOrigin ≤ 3 + 2 * q ∧
      (-minkInner p bolzaOrigin = 3 + 2 * q ↔ isBolzaVertex q s p)) := by
  have hq_gt1 : 1 < q := by nlinarith
  have hq_lt2 : q < 2 := by nlinarith
  have hq3 : q ^ 3 = 2 * q := by calc q ^ 3 = q ^ 2 * q := by ring
                                    _ = 2 * q := by rw [hq]
  have hq4 : q ^ 4 = 4 := by calc q ^ 4 = (q ^ 2) ^ 2 := by ring
                                _ = 4 := by rw [hq]; ring
  have hA_val : (q - 1) * s * (3 + 2 * q) = (1 + q) * s := by
    calc (q - 1) * s * (3 + 2 * q) = (2 * q ^ 2 + q - 3) * s := by ring
      _ = (2 * 2 + q - 3) * s := by rw [hq]
      _ = (1 + q) * s := by ring
  have hB_val : (2 - q) * s * (3 + 2 * q) = (2 + q) * s := by
    calc (2 - q) * s * (3 + 2 * q) = (6 + q - 2 * q ^ 2) * s := by ring
      _ = (6 + q - 2 * 2) * s := by rw [hq]
      _ = (2 + q) * s := by ring
  have hvert_ok : ∀ p : Fin 3 → ℝ, isBolzaVertex q s p → onH2 p ∧ inDirichlet q s p := by
    rintro p ⟨ht, hxy⟩
    have hsq : p 0 ^ 2 + p 1 ^ 2 = (1 + q) ^ 2 * s ^ 2 + s ^ 2 := by
      rcases hxy with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have s0 : p 0 ^ 2 = ((1 + q) * s) ^ 2 := by rw [← sq_abs (p 0), h0]
        have s1 : p 1 ^ 2 = s ^ 2 := by rw [← sq_abs (p 1), h1]
        rw [s0, s1]; ring
      · have s0 : p 0 ^ 2 = s ^ 2 := by rw [← sq_abs (p 0), h0]
        have s1 : p 1 ^ 2 = ((1 + q) * s) ^ 2 := by rw [← sq_abs (p 1), h1]
        rw [s0, s1]; ring
    have hon : onH2 p := by
      refine ⟨?_, by linarith⟩
      unfold minkInner
      have hp01 : p 0 * p 0 + p 1 * p 1 = p 0 ^ 2 + p 1 ^ 2 := by ring
      have hp2 : p 2 * p 2 = (3 + 2 * q) ^ 2 := by rw [ht]; ring
      rw [hp01, hsq, hp2, hs]
      ring_nf; simp only [hq, hq3]; ring
    have hdir : inDirichlet q s p := by
      rw [inDirichlet_iff q s hq hqpos hs hspos p, ht, hA_val, hB_val]
      have hsum : |p 0| + |p 1| = (2 + q) * s := by
        rcases hxy with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> (rw [h0, h1]; ring)
      have habs_add : |p 0 + p 1| ≤ |p 0| + |p 1| := abs_add_le (p 0) (p 1)
      have habs_sub : |p 0 - p 1| ≤ |p 0| + |p 1| := abs_sub (p 0) (p 1)
      refine ⟨?_, ?_, by linarith, by linarith⟩
      · rcases hxy with ⟨h0, _⟩ | ⟨h0, _⟩
        · linarith
        · rw [h0]; nlinarith
      · rcases hxy with ⟨_, h1⟩ | ⟨_, h1⟩
        · rw [h1]; nlinarith
        · linarith
    exact ⟨hon, hdir⟩
  have hv0 : isBolzaVertex q s (bolzaV0 q s) := by
    refine ⟨rfl, Or.inl ⟨?_, ?_⟩⟩
    · unfold bolzaV0; exact abs_of_pos (mul_pos (by linarith) hspos)
    · unfold bolzaV0; exact abs_of_pos hspos
  have haInv_v0 : isBolzaVertex q s (mat3Vec (bolzaGenInv q s 0) (bolzaV0 q s)) := by
    have h0 : mat3Vec (bolzaGenInv q s 0) (bolzaV0 q s) 0 = -((1 + q) * s) := by
      change mat3Vec (bolzaTInv q s) (bolzaV0 q s) 0 = -((1 + q) * s)
      simp [mat3Vec, bolzaTInv, bolzaV0]; ring
    have h1 : mat3Vec (bolzaGenInv q s 0) (bolzaV0 q s) 1 = s := by
      change mat3Vec (bolzaTInv q s) (bolzaV0 q s) 1 = s
      simp [mat3Vec, bolzaTInv, bolzaV0]
    have h2 : mat3Vec (bolzaGenInv q s 0) (bolzaV0 q s) 2 = 3 + 2 * q := by
      change mat3Vec (bolzaTInv q s) (bolzaV0 q s) 2 = 3 + 2 * q
      simp [mat3Vec, bolzaTInv, bolzaV0]
      calc -(2 * (1 + q) * s * ((1 + q) * s)) + (5 + 4 * q) * (3 + 2 * q)
          = -2 * (1 + q) ^ 2 * s ^ 2 + (5 + 4 * q) * (3 + 2 * q) := by ring
        _ = -2 * (1 + q) ^ 2 * (2 + 2 * q) + (5 + 4 * q) * (3 + 2 * q) := by rw [hs]
        _ = 3 + 2 * q - 4 * (q + 1) * (q ^ 2 - 2) := by ring
        _ = 3 + 2 * q := by rw [hq]; ring
    refine ⟨h2, Or.inl ⟨?_, ?_⟩⟩
    · rw [h0, abs_neg]; exact abs_of_pos (mul_pos (by linarith) hspos)
    · rw [h1]; exact abs_of_pos hspos
  have hbInv_v0 : isBolzaVertex q s (mat3Vec (bolzaGenInv q s 1) (bolzaV0 q s)) := by
    have hstep1 : mat3Vec (rot45Inv q) (bolzaV0 q s) =
        fun i => match i with | 0 => (1 + q) * s | 1 => -s | 2 => 3 + 2 * q := by
      funext i; revert i; refine fin3_elim ?_ ?_ ?_
      · simp [mat3Vec, rot45Inv, bolzaV0]
        calc q / 2 * ((1 + q) * s) + q / 2 * s = q * s + q ^ 2 / 2 * s := by ring
          _ = q * s + 2 / 2 * s := by rw [hq]
          _ = (1 + q) * s := by ring
      · simp [mat3Vec, rot45Inv, bolzaV0]
        calc -(q / 2 * ((1 + q) * s)) + q / 2 * s = -(q ^ 2 / 2) * s := by ring
          _ = -(2 / 2) * s := by rw [hq]
          _ = -s := by ring
      · simp [mat3Vec, rot45Inv, bolzaV0]
    have hstep2 : mat3Vec (bolzaTInv q s) (mat3Vec (rot45Inv q) (bolzaV0 q s)) =
        fun i => match i with | 0 => -((1 + q) * s) | 1 => -s | 2 => 3 + 2 * q := by
      rw [hstep1]
      funext i; revert i; refine fin3_elim ?_ ?_ ?_
      · simp [mat3Vec, bolzaTInv]; ring
      · simp [mat3Vec, bolzaTInv]
      · simp [mat3Vec, bolzaTInv]
        calc -(2 * (1 + q) * s * ((1 + q) * s)) + (5 + 4 * q) * (3 + 2 * q)
            = -2 * (1 + q) ^ 2 * s ^ 2 + (5 + 4 * q) * (3 + 2 * q) := by ring
          _ = -2 * (1 + q) ^ 2 * (2 + 2 * q) + (5 + 4 * q) * (3 + 2 * q) := by rw [hs]
          _ = 3 + 2 * q - 4 * (q + 1) * (q ^ 2 - 2) := by ring
          _ = 3 + 2 * q := by rw [hq]; ring
    have hstep3 : mat3Vec (bolzaGenInv q s 1) (bolzaV0 q s) =
        fun i => match i with | 0 => -s | 1 => -((1 + q) * s) | 2 => 3 + 2 * q := by
      have hmul : mat3Vec (bolzaGenInv q s 1) (bolzaV0 q s) =
          mat3Vec (rot45 q) (mat3Vec (bolzaTInv q s) (mat3Vec (rot45Inv q) (bolzaV0 q s))) := by
        unfold bolzaGenInv; simp only [mat3Vec_mul]
      rw [hmul, hstep2]
      funext i; revert i; refine fin3_elim ?_ ?_ ?_
      · simp [mat3Vec, rot45]
        calc -(q / 2 * ((1 + q) * s)) + q / 2 * s = -(q ^ 2 / 2) * s := by ring
          _ = -(2 / 2) * s := by rw [hq]
          _ = -s := by ring
      · simp [mat3Vec, rot45]
        calc -(q / 2 * ((1 + q) * s)) + -(q / 2 * s) = -q * s - q ^ 2 / 2 * s := by ring
          _ = -q * s - 2 / 2 * s := by rw [hq]
          _ = -((1 + q) * s) := by ring
      · simp [mat3Vec, rot45]
    have h0 : mat3Vec (bolzaGenInv q s 1) (bolzaV0 q s) 0 = -s := by rw [hstep3]
    have h1 : mat3Vec (bolzaGenInv q s 1) (bolzaV0 q s) 1 = -((1 + q) * s) := by rw [hstep3]
    have h2 : mat3Vec (bolzaGenInv q s 1) (bolzaV0 q s) 2 = 3 + 2 * q := by rw [hstep3]
    refine ⟨h2, Or.inr ⟨?_, ?_⟩⟩
    · rw [h0, abs_neg]; exact abs_of_pos hspos
    · rw [h1, abs_neg]; exact abs_of_pos (mul_pos (by linarith) hspos)
  refine ⟨⟨hvert_ok, hv0, haInv_v0, hbInv_v0⟩, ?_⟩
  intro p hon hdir
  have hmink : -minkInner p bolzaOrigin = p 2 := by unfold minkInner bolzaOrigin; ring
  rw [hmink]
  obtain ⟨hH2, ht_pos⟩ := hon
  have hxy_sq : |p 0| ^ 2 + |p 1| ^ 2 = p 2 ^ 2 - 1 := by
    rw [sq_abs, sq_abs]
    unfold minkInner at hH2
    linarith
  obtain ⟨hc0, hc1, hcadd, hcsub⟩ := (inDirichlet_iff q s hq hqpos hs hspos p).mp hdir
  have hsum_le : |p 0| + |p 1| ≤ (2 - q) * s * p 2 := by
    rcases le_total 0 (p 0) with hx | hx <;> rcases le_total 0 (p 1) with hy | hy
    · rw [abs_of_nonneg hx, abs_of_nonneg hy]
      have := le_abs_self (p 0 + p 1); linarith
    · rw [abs_of_nonneg hx, abs_of_nonpos hy]
      have := le_abs_self (p 0 - p 1); linarith
    · rw [abs_of_nonpos hx, abs_of_nonneg hy]
      have := neg_le_abs (p 0 - p 1); linarith
    · rw [abs_of_nonpos hx, abs_of_nonpos hy]
      have := neg_le_abs (p 0 + p 1); linarith
  set A := (q - 1) * s * p 2
  set B := (2 - q) * s * p 2
  have hAB : A < B := by
    have hcoeff : q - 1 < 2 - q := by nlinarith
    have hsp : 0 < s * p 2 := mul_pos hspos ht_pos
    calc A = (q - 1) * (s * p 2) := by ring
      _ < (2 - q) * (s * p 2) := mul_lt_mul_of_pos_right hcoeff hsp
      _ = B := by ring
  obtain ⟨hbound, heq_iff⟩ := octagon_norm_bound (abs_nonneg (p 0)) (abs_nonneg (p 1)) hc0 hc1 hsum_le hAB
  have hcoeff_sq : A ^ 2 + (B - A) ^ 2 = (1 - (17 - 12 * q)) * p 2 ^ 2 := by
    have hsub : B - A = (3 - 2 * q) * s * p 2 := by ring
    rw [hsub]
    calc ((q - 1) * s * p 2) ^ 2 + ((3 - 2 * q) * s * p 2) ^ 2
        = ((q - 1) ^ 2 + (3 - 2 * q) ^ 2) * s ^ 2 * p 2 ^ 2 := by ring
      _ = ((q - 1) ^ 2 + (3 - 2 * q) ^ 2) * (2 + 2 * q) * p 2 ^ 2 := by rw [hs]
      _ = (1 - (17 - 12 * q)) * p 2 ^ 2 := by ring_nf; simp only [hq, hq3]; ring
  have hinv_prod : (17 - 12 * q) * (3 + 2 * q) ^ 2 = 1 := by
    ring_nf; simp only [hq, hq3]; ring
  have h17_pos : 0 < 17 - 12 * q := by nlinarith
  have ht_sq_le : p 2 ^ 2 ≤ (3 + 2 * q) ^ 2 := by
    have h1 : (17 - 12 * q) * p 2 ^ 2 ≤ 1 := by linarith
    have h2 : (17 - 12 * q) * p 2 ^ 2 ≤ (17 - 12 * q) * (3 + 2 * q) ^ 2 := by linarith
    exact le_of_mul_le_mul_left h2 h17_pos
  have ht_le : p 2 ≤ 3 + 2 * q := by nlinarith
  refine ⟨ht_le, ?_⟩
  constructor
  · intro ht_eq
    have hnorm_eq : |p 0| ^ 2 + |p 1| ^ 2 = A ^ 2 + (B - A) ^ 2 := by
      rw [hxy_sq, hcoeff_sq, ht_eq]
      linarith
    have hor := heq_iff.mp hnorm_eq
    have hAval' : A = (1 + q) * s := by rw [show A = (q - 1) * s * p 2 from rfl, ht_eq, hA_val]
    have hBAval' : B - A = s := by
      calc B - A = (2 - q) * s * p 2 - (q - 1) * s * p 2 := rfl
        _ = (2 - q) * s * (3 + 2 * q) - (q - 1) * s * (3 + 2 * q) := by rw [ht_eq]
        _ = (2 + q) * s - (1 + q) * s := by rw [hB_val, hA_val]
        _ = s := by ring
    rw [hBAval', hAval'] at hor
    exact ⟨ht_eq, hor⟩
  · intro hv
    exact hv.1

private lemma part4_proof (q s : ℝ) (hq : q ^ 2 = 2) (hqpos : 0 < q)
    (hs : s ^ 2 = 2 + 2 * q) (hspos : 0 < s) :
    onH2 (bolzaM0 q s) ∧ inDirichlet q s (bolzaM0 q s) ∧
    onH2 (bolzaM2 q s) ∧ inDirichlet q s (bolzaM2 q s) ∧
    -minkInner (bolzaM0 q s) bolzaOrigin = 1 + q ∧
    -minkInner (bolzaM2 q s) bolzaOrigin = 1 + q ∧
    -minkInner (bolzaM0 q s) (bolzaM2 q s) = 3 + 2 * q ∧
    -minkInner (bolzaM0 q s) (bolzaM2 q s) = -minkInner bolzaOrigin (bolzaV0 q s) := by
  have hq_gt1 : 1 < q := by nlinarith
  have hs_le_A : s ≤ (q - 1) * s * (1 + q) := by
    have heq : (q - 1) * s * (1 + q) = s := by
      calc (q - 1) * s * (1 + q) = (q ^ 2 - 1) * s := by ring
        _ = (2 - 1) * s := by rw [hq]
        _ = s := by ring
    linarith
  have hs_le_B : s ≤ (2 - q) * s * (1 + q) := by
    have heq : (2 - q) * s * (1 + q) = q * s := by
      calc (2 - q) * s * (1 + q) = (2 + q - q ^ 2) * s := by ring
        _ = (2 + q - 2) * s := by rw [hq]
        _ = q * s := by ring
    rw [heq]; nlinarith
  have hM0_H2 : onH2 (bolzaM0 q s) := by
    refine ⟨?_, by unfold bolzaM0; linarith⟩
    unfold minkInner bolzaM0
    calc s * s + 0 * 0 - (1 + q) * (1 + q) = s ^ 2 - (1 + 2 * q + q ^ 2) := by ring
      _ = (2 + 2 * q) - (1 + 2 * q + 2) := by rw [hs, hq]
      _ = -1 := by ring
  have hM2_H2 : onH2 (bolzaM2 q s) := by
    refine ⟨?_, by unfold bolzaM2; linarith⟩
    unfold minkInner bolzaM2
    calc 0 * 0 + s * s - (1 + q) * (1 + q) = s ^ 2 - (1 + 2 * q + q ^ 2) := by ring
      _ = (2 + 2 * q) - (1 + 2 * q + 2) := by rw [hs, hq]
      _ = -1 := by ring
  have hM0_dir : inDirichlet q s (bolzaM0 q s) := by
    rw [inDirichlet_iff q s hq hqpos hs hspos (bolzaM0 q s)]
    unfold bolzaM0
    rw [abs_of_pos hspos, abs_zero, add_zero, sub_zero, abs_of_pos hspos]
    exact ⟨hs_le_A, by nlinarith, hs_le_B, hs_le_B⟩
  have hM2_dir : inDirichlet q s (bolzaM2 q s) := by
    rw [inDirichlet_iff q s hq hqpos hs hspos (bolzaM2 q s)]
    unfold bolzaM2
    rw [abs_zero, abs_of_pos hspos, zero_add, zero_sub, abs_neg, abs_of_pos hspos]
    exact ⟨by nlinarith, hs_le_A, hs_le_B, hs_le_B⟩
  refine ⟨hM0_H2, hM0_dir, hM2_H2, hM2_dir, ?_, ?_, ?_, ?_⟩
  · unfold minkInner bolzaM0 bolzaOrigin; ring
  · unfold minkInner bolzaM2 bolzaOrigin; ring
  · unfold minkInner bolzaM0 bolzaM2
    calc -(s * 0 + 0 * s - (1 + q) * (1 + q)) = 1 + 2 * q + q ^ 2 := by ring
      _ = 1 + 2 * q + 2 := by rw [hq]
      _ = 3 + 2 * q := by ring
  · unfold minkInner bolzaM0 bolzaM2 bolzaOrigin bolzaV0
    calc -(s * 0 + 0 * s - (1 + q) * (1 + q)) = 1 + 2 * q + q ^ 2 := by ring
      _ = 1 + 2 * q + 2 := by rw [hq]
      _ = -(0 * ((1 + q) * s) + 0 * s - 1 * (3 + 2 * q)) := by ring

end OMA.P_mo_138244

theorem OMA.solution : type_of% @OMA.S_mo_138244.main := by
  intro q s hq hqpos hs hspos
  obtain ⟨h2, h3⟩ := OMA.P_mo_138244.part2_and_3_proof q s hq hqpos hs hspos
  exact ⟨OMA.P_mo_138244.part1_proof q s hq hs, h2, h3,
         OMA.P_mo_138244.part4_proof q s hq hqpos hs hspos⟩
