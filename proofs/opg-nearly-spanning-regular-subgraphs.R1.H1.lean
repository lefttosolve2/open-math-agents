import OMAReductions.R_opg_nearly_spanning_regular_subgraphs_R1
import Mathlib

open OMA.S_opg_nearly_spanning_regular_subgraphs

theorem OMA.solution : OMA.R_opg_nearly_spanning_regular_subgraphs_R1.H1 := by
  intro hcore ε hε k hk
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨r₀, hr₀⟩ := hcore (m + 1) (Nat.succ_pos m) k hk
  refine ⟨r₀, fun V _ G _ r hr hreg => ?_⟩
  obtain ⟨S, H, hHG, hS, hdeg, hb⟩ := hr₀ V G r hr hreg
  refine ⟨S, H, hHG, hS, hdeg, ?_⟩
  rw [Nat.add_sub_cancel] at hb
  have hb' : (m : ℝ) * (Fintype.card V : ℝ) ≤ ((m : ℝ) + 1) * (S.card : ℝ) := by exact_mod_cast hb
  have hk0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hkε : 1 < ((m : ℝ) + 1) * ε := by
    have := (div_lt_iff₀ hk0).mp hm
    linarith
  have hV0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  have h1 : ((m : ℝ) + 1) * ((1 - ε) * (Fintype.card V : ℝ)) ≤ ((m : ℝ) + 1) * (S.card : ℝ) := by
    nlinarith
  exact le_of_mul_le_mul_left h1 hk0
