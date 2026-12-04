import OMAReductions.R_oeis_a127441_R1
import Mathlib

open OMA.S_oeis_a127441

theorem OMA.solution : OMA.R_oeis_a127441_R1.H1 := by
  intro hcore n hn
  obtain ⟨p, hp, hnp, hsq⟩ := hcore n hn
  refine ⟨p, hp, hnp, ?_⟩
  have hc : (((p - n : ℕ) : ℝ)) = (p : ℝ) - n := by rw [Nat.cast_sub hnp.le]
  have hR : (((p - n : ℕ) : ℝ)) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hsq
  have h1 : (((p - n : ℕ) : ℝ)) ≤ Real.sqrt n := by
    calc (((p - n : ℕ) : ℝ)) = Real.sqrt ((((p - n : ℕ) : ℝ)) ^ 2) :=
          (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt hR
  rw [hc] at h1
  linarith
