import OMAStatements.S_mo_404188
import Mathlib

open OMA.S_mo_404188 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_404188.main := by
  intro d _ _ z hz
  have hp0 : ∀ c : Fin (d + 1) → ℝ, poly d c 0 = c 0 := by
    intro c
    simp [poly, Fin.sum_univ_succ]
  apply measure_mono_null (t := {c : Fin (d + 1) → ℝ | c 0 = 0})
  · rintro c ⟨hbox, hnn, hmf⟩
    show c 0 = 0
    have h0 := hnn 0
    rw [hp0] at h0
    by_contra hne
    have hpos : 0 < poly d c 0 := by rw [hp0]; exact lt_of_le_of_ne h0 (Ne.symm hne)
    have hle : mf d c ≤ ((poly d c 0 : ℝ) : EReal) := iInf₂_le 0 hpos
    rw [hp0] at hle
    have h1 : c 0 ≤ 1 := (hbox 0).2
    have : (z : EReal) < (c 0 : EReal) := lt_of_lt_of_le hmf hle
    have : z < c 0 := by exact_mod_cast this
    linarith
  · rw [volume_pi]
    exact Measure.pi_hyperplane _ 0 0
