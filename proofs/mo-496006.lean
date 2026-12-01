import OMAStatements.S_mo_496006
import Mathlib
open OMA.S_mo_496006
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496006.main) := by
  intro h
  obtain ⟨hi, _, he⟩ := h 1 (by decide) (by decide)
  have hc : cosineMatrix 1 (1/2) = cosineMatrix 1 0 := by
    ext i j
    have a : i.val = 0 := by have := i.isLt; omega
    have b : j.val = 0 := by have := j.isLt; omega
    simp [cosineMatrix, a, b]
  have hs : sineMatrix 1 (1/2) = sineMatrix 1 0 := by
    ext i j
    have := i.isLt
    omega
  have hg : g 1 (1/2) = (1 : ℝ) := by
    unfold g
    rw [hc, hs]
    simpa [g] using hi 0
  obtain ⟨k, hk, -⟩ := (he (1/2) 1 (Or.inl rfl)).mp (by simpa using hg)
  have ha : (0 : ℝ) < k := by linarith
  have hb : (k : ℝ) < 1 := by linarith
  have aa : 0 < k := by exact_mod_cast ha
  have bb : k < 1 := by exact_mod_cast hb
  omega