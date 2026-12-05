import OMAStatements.S_mo_419300
import Mathlib

/-!
The statement is false for N = 2, R = 1, γ = 1. Take u r = √r - 1, v r = 1 / (2 √r) and
w r = -(1 / (4 r √r)): on (0, 1) we have u' = v, v' = w and 2 w + v / r = 0. So f = 0 and M = 0
are allowed, and the conclusion would give v (1/2) = 0, which is false.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419300.main) := by
  intro h
  obtain ⟨C, -, hC⟩ := h 2 le_rfl 1 one_pos 1 (by norm_num)
  have hcw : ContinuousOn (fun r : ℝ => -(1 / (4 * r * Real.sqrt r))) (Set.Ioo 0 1) := by
    refine (ContinuousOn.div continuousOn_const ?_ ?_).neg
    · exact ((continuous_const.mul continuous_id).mul Real.continuous_sqrt).continuousOn
    · intro r hr
      have h1 : 0 < r := hr.1
      have h2 : 0 < Real.sqrt r := Real.sqrt_pos.mpr h1
      positivity
  have alg : ∀ s : ℝ, 0 < s →
      (0 * (2 * s) - 1 * (2 * (1 / (2 * s)))) / (2 * s) ^ 2 = -(1 / (4 * (s * s) * s)) ∧
      (1 + (1 : ℝ)) * (-(1 / (4 * (s * s) * s))) + (((2 : ℕ) : ℝ) - 1) * (1 / (2 * s)) / (s * s)
        = 0 := by
    intro s hs
    have hs0 : s ≠ 0 := hs.ne'
    constructor
    · field_simp
      ring
    · push_cast
      field_simp
      ring
  have hd : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ => Real.sqrt r - 1) (1 / (2 * Real.sqrt r)) r ∧
      HasDerivAt (fun r : ℝ => 1 / (2 * Real.sqrt r)) (-(1 / (4 * r * Real.sqrt r))) r ∧
      (1 + (1 : ℝ)) * (-(1 / (4 * r * Real.sqrt r))) +
        (((2 : ℕ) : ℝ) - 1) * (1 / (2 * Real.sqrt r)) / r = 0 := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hs : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
    have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr0.le
    have h1 : HasDerivAt (fun r : ℝ => Real.sqrt r) (1 / (2 * Real.sqrt r)) r :=
      Real.hasDerivAt_sqrt hr0.ne'
    have h2 : HasDerivAt (fun r : ℝ => 2 * Real.sqrt r) (2 * (1 / (2 * Real.sqrt r))) r :=
      h1.const_mul 2
    obtain ⟨a1, a2⟩ := alg (Real.sqrt r) hs
    rw [hsq] at a1 a2
    exact ⟨h1.sub_const 1,
      ((hasDerivAt_const (x := r) (c := (1 : ℝ))).fun_div h2 (mul_pos two_pos hs).ne').congr_deriv a1,
      a2⟩
  have key := hC (fun r => Real.sqrt r - 1) (fun r => 1 / (2 * Real.sqrt r))
    (fun r => -(1 / (4 * r * Real.sqrt r))) (fun _ => 0)
    ((Real.continuous_sqrt.sub continuous_const).continuousOn) (by simp) hcw hd 0 le_rfl
    (fun r _ => by simp) (1 / 2) ⟨by norm_num, by norm_num⟩
  have hpos : 0 < 1 / (2 * Real.sqrt (1 / 2)) := by
    have h3 : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
    positivity
  have key' : |1 / (2 * Real.sqrt (1 / 2))| ≤ C * 0 := key
  rw [mul_zero, abs_of_pos hpos] at key'
  exact absurd key' (not_le.mpr hpos)
