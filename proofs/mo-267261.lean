import OMAStatements.S_mo_267261
import Mathlib

open OMA.S_mo_267261

theorem OMA.solution : type_of% @OMA.S_mo_267261.main := by
  intro t ht
  have hlt : Real.exp (-t) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have hnn : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hu : 1 < Real.exp (t / 2) := by
    rw [Real.one_lt_exp_iff]; linarith
  have hu0 : 0 < Real.exp (t / 2) := Real.exp_pos _
  have e1 : Real.exp (-t) = (Real.exp (t / 2) * Real.exp (t / 2))⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg]; congr 1; ring
  have e2 : Real.exp (-(t / 2)) = (Real.exp (t / 2))⁻¹ := Real.exp_neg _
  have hne : Real.exp (t / 2) * Real.exp (t / 2) - 1 ≠ 0 := by nlinarith
  have hne2 : Real.exp (t / 2) ^ 2 - 1 ≠ 0 := by nlinarith
  have hmain : 1 / (1 - Real.exp (-t)) = Real.exp (t / 2) / (Real.exp (t / 2) - Real.exp (-(t / 2))) := by
    rw [e1, e2]
    have h1 : Real.exp (t / 2) - (Real.exp (t / 2))⁻¹ ≠ 0 := by
      intro h; field_simp at h; nlinarith
    have h2 : 1 - (Real.exp (t / 2) * Real.exp (t / 2))⁻¹ ≠ 0 := by
      intro h; field_simp at h; nlinarith
    field_simp
  refine ⟨?_, hmain, ?_⟩
  · have := hasSum_geometric_of_lt_one hnn hlt
    have e : (fun n : ℕ => Real.exp (-((n : ℝ) * t))) = fun n : ℕ => Real.exp (-t) ^ n := by
      funext n; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [e, one_div]; exact this
  · rw [hmain, Real.sinh_eq]; congr 1; ring
