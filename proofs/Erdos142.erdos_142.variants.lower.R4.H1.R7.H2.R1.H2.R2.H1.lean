import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R2
import Mathlib

open Erdos142 Filter Real

lemma erdos142_r_mono_all (k : ℕ) : Monotone (r k) := by
  intro x y hxy
  unfold r Set.IsAPOfLengthFree.maxCard
  apply csSup_le_csSup'
  · refine ⟨y, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  · rintro _ ⟨S, hS, hf, rfl⟩
    exact ⟨S, hS.trans (Finset.Icc_subset_Icc_right hxy), hf, rfl⟩

lemma erdos142_dyadic_log_transfer {k : ℕ} {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hdy : ∀ᶠ j : ℕ in atTop,
      (r k (2 ^ j) : ℝ) ≤ C * (2 : ℝ) ^ j / (j : ℝ) ^ (1 + ε)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ C' * (N : ℝ) / Real.log (N : ℝ) ^ (1 + ε) := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hdy
  let a : ℝ := 1 + ε
  let C' : ℝ := 2 * C * (Real.log 2) ^ a
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC'pos : 0 < C' := by
    dsimp [C']
    positivity
  refine ⟨C', hC'pos, eventually_atTop.mpr ⟨max 2 (2 ^ J), fun N hN => ?_⟩⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hNJ : 2 ^ J ≤ N := (le_max_right _ _).trans hN
  let j : ℕ := Nat.log 2 N + 1
  have hjJ : J ≤ j := by
    have hlog : J ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) hNJ
    dsimp [j]
    omega
  have hdyj := hJ j hjJ
  have hNle : N ≤ 2 ^ j := by
    dsimp [j]
    exact (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N).le
  have hrle : (r k N : ℝ) ≤ (r k (2 ^ j) : ℝ) := by
    exact_mod_cast erdos142_r_mono_all k hNle
  have hpow2 : 2 ^ j ≤ 2 * N := by
    have hfloor := Nat.pow_log_le_self 2 (x := N) (by omega)
    dsimp [j]
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 hfloor
  have hpow2R : (2 : ℝ) ^ j ≤ 2 * (N : ℝ) := by exact_mod_cast hpow2
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogNpos : 0 < Real.log (N : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) hN2)
  have hupperR : (N : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hNle
  have hjpos : 0 < (j : ℝ) := by positivity
  have hjlogpos : 0 < (j : ℝ) * Real.log 2 := mul_pos hjpos hlog2pos
  have hlogle : Real.log (N : ℝ) ≤ (j : ℝ) * Real.log 2 := by
    have hlt := Real.log_le_log hNpos hupperR
    have hp : Real.log ((2 : ℝ) ^ j) = (j : ℝ) * Real.log 2 := by
      rw [Real.log_pow]
    exact hp ▸ hlt
  have ha_nonneg : 0 ≤ a := by dsimp [a]; positivity
  have hrpowle : Real.log (N : ℝ) ^ a ≤ ((j : ℝ) * Real.log 2) ^ a :=
    Real.rpow_le_rpow hlogNpos.le hlogle ha_nonneg
  have hstep1 : C * (2 : ℝ) ^ j / (j : ℝ) ^ a ≤ C * (2 * (N : ℝ)) / (j : ℝ) ^ a := by
    have hnum : C * (2 : ℝ) ^ j ≤ C * (2 * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow2R hC.le
    exact div_le_div_of_nonneg_right hnum (Real.rpow_nonneg (Nat.cast_nonneg j) a)
  have hscale : C * (2 * (N : ℝ)) / (j : ℝ) ^ a =
      C' * (N : ℝ) / ((j : ℝ) * Real.log 2) ^ a := by
    rw [Real.mul_rpow (Nat.cast_nonneg j) hlog2pos.le]
    have hlpos : (Real.log 2) ^ a ≠ 0 := (Real.rpow_pos_of_pos hlog2pos a).ne'
    dsimp [C']
    field_simp [hlpos]
  have hstep2 : C' * (N : ℝ) / ((j : ℝ) * Real.log 2) ^ a ≤
      C' * (N : ℝ) / Real.log (N : ℝ) ^ a := by
    exact div_le_div_of_nonneg_left (by positivity)
      (Real.rpow_pos_of_pos hlogNpos a) hrpowle
  calc (r k N : ℝ)
      ≤ (r k (2 ^ j) : ℝ) := hrle
    _ ≤ C * (2 : ℝ) ^ j / (j : ℝ) ^ a := hdyj
    _ ≤ C * (2 * (N : ℝ)) / (j : ℝ) ^ a := hstep1
    _ = C' * (N : ℝ) / ((j : ℝ) * Real.log 2) ^ a := hscale
    _ ≤ C' * (N : ℝ) / Real.log (N : ℝ) ^ a := hstep2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R2.H1 := by
  intro k C ε hC hε hdy
  exact erdos142_dyadic_log_transfer hC hε hdy
