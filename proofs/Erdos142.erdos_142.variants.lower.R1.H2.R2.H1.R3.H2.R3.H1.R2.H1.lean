import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H1_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R3.H2.R3.H1.R2.H1
-- Credit: @BobAlex1234

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H1_R2.H1 := by
  intro k p _ hk F
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hH : Fintype.card (Fin (k - 1) → ZMod p) = p ^ (k - 1) := by
    simp [Fintype.card_fun, Fintype.card_fin, Fintype.card_eq_nat_card, Nat.card_zmod]
  have hinner : ∀ x, 𝔼 h : Fin (k - 1) → ZMod p, F x h =
      (∑ h : Fin (k - 1) → ZMod p, F x h) / (p ^ (k - 1) : ℝ) := by
    intro x
    have hmul := Fintype.card_mul_expect (fun h : Fin (k - 1) → ZMod p => F x h)
    rw [hH] at hmul
    rw [mul_comm] at hmul
    exact (eq_div_iff (by positivity)).mpr hmul
  have houter : 𝔼 x : ZMod p, 𝔼 h : Fin (k - 1) → ZMod p, F x h =
      (∑ x : ZMod p, 𝔼 h : Fin (k - 1) → ZMod p, F x h) / p := by
    have hmul := Fintype.card_mul_expect (fun x : ZMod p => 𝔼 h : Fin (k - 1) → ZMod p, F x h)
    have hcard : Fintype.card (ZMod p) = p := by
      simp [Fintype.card_eq_nat_card, Nat.card_zmod]
    rw [hcard] at hmul
    rw [mul_comm] at hmul
    exact (eq_div_iff (by positivity)).mpr hmul
  have hpull : ∑ x : ZMod p, ((∑ h : Fin (k - 1) → ZMod p, F x h) / (p ^ (k - 1) : ℝ)) =
      (∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p, F x h) / (p ^ (k - 1) : ℝ) := by
    simp [div_eq_mul_inv, Finset.sum_mul]
  have hpow : (p ^ (k - 1) : ℝ) * p = (p : ℝ) ^ k := by
    have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
    calc
      (p ^ (k - 1) : ℝ) * p = ((p ^ (k - 1) * p : ℕ) : ℝ) := by simp [Nat.cast_mul]
      _ = ((p ^ k : ℕ) : ℝ) := by rw [← hk1, Nat.pow_succ]
      _ = (p : ℝ) ^ k := by simp
  calc
    𝔼 x : ZMod p, 𝔼 h : Fin (k - 1) → ZMod p, F x h
        = (∑ x : ZMod p, 𝔼 h : Fin (k - 1) → ZMod p, F x h) / p := houter
    _ = (∑ x : ZMod p, (∑ h : Fin (k - 1) → ZMod p, F x h) / (p ^ (k - 1) : ℝ)) / p := by
          rw [Finset.sum_congr rfl (fun x _ => hinner x)]
    _ = ((∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p, F x h) / (p ^ (k - 1) : ℝ)) / p := by
          rw [hpull]
    _ = (∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p, F x h) / ((p ^ (k - 1) : ℝ) * p) := by
          rw [div_div]
    _ = (∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p, F x h) / (p : ℝ) ^ k := by
          rw [hpow]

