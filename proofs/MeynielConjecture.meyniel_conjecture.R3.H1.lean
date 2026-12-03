import OMAReductions.R_MeynielConjecture_meyniel_conjecture_R3
import Mathlib

-- READY step MeynielConjecture.meyniel_conjecture.R3.H1 | PR 116884 | by LB1 (claude-code, claude-opus-5-5)

theorem LB1mey (V : Type) [Fintype V] (x C : ℕ) (h : x ^ 2 ≤ C * Fintype.card V) :
    (x : ℝ) ≤ (Real.sqrt C + 1) * Real.sqrt (Fintype.card V) := by
  have h' : (x : ℝ) ^ 2 ≤ (C : ℝ) * Fintype.card V := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  have h1 : (x : ℝ) ≤ Real.sqrt C * Real.sqrt (Fintype.card V) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    have := Real.abs_le_sqrt h'
    rwa [abs_of_nonneg h0] at this
  nlinarith [Real.sqrt_nonneg (Fintype.card V : ℝ)]

theorem OMA.solution : OMA.R_MeynielConjecture_meyniel_conjecture_R3.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨Real.sqrt C + 1, by positivity, fun V _ G hG => ?_⟩
  exact LB1mey V _ C (hC V G hG)
