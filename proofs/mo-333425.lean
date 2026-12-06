import OMAStatements.S_mo_333425
import Mathlib

/-!
# Proof of mo-333425

Proves that `flow 1` fixes the first coordinate on `AddCircle 1`, while no
positive `t` returns any point to itself because `(t : AddCircle 1) = 0` and
`(√2 * t : AddCircle 1) = 0` would make `√2` rational.
-/

open OMA.S_mo_333425

theorem OMA.solution : type_of% @OMA.S_mo_333425.main := by
  constructor
  · intro p
    simp [flow]
  · intro p t ht hflow
    have h1 : (t : AngleCircle) = 0 := by
      have := congrArg Prod.fst hflow
      simpa [flow] using this
    have h2 : ((Real.sqrt 2 * t : ℝ) : AngleCircle) = 0 := by
      have := congrArg Prod.snd hflow
      simpa [flow] using this
    rw [AddCircle.coe_eq_zero_iff] at h1 h2
    obtain ⟨k, hk⟩ := h1
    obtain ⟨m, hm⟩ := h2
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : (k : ℝ) * 1 = t := by simpa using hk
      linarith
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
    have hrat : Real.sqrt 2 = ((m : ℚ) / (k : ℚ) : ℚ) := by
      have hk1 : (k : ℝ) = t := by simpa using hk
      have hm1 : (m : ℝ) = Real.sqrt 2 * t := by simpa using hm
      push_cast
      field_simp
      rw [hk1, hm1]
    exact irrational_sqrt_two.ne_rat ((m : ℚ) / (k : ℚ)) hrat
