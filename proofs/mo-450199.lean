import OMAStatements.S_mo_450199
import Mathlib

/-!
# Disproof of OMA.S_mo_450199.main (sign error in (-Δ - μ) v ≥ μ)

Taking `μ = 1`, `ν = 0`, `s₁ = 0`, `s₂ = 2`, and `s = 1 ∈ [0, 2]`, the comparison function is
`v(s) = (1 - (s - 1)²) / 2`, so `v''(s) = -1` and `v(1) = 1 / 2`, giving
`-v''(1) - 1 * v(1) = 1 - 1 / 2 = 1 / 2 < 1 = μ`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450199.main) := by
  intro hmain
  have hv_eq : OMA.S_mo_450199.v 1 0 0 2 = fun s : ℝ => (1 - (s - 1) * (s - 1)) / 2 := by
    funext s
    unfold OMA.S_mo_450199.v
    ring
  have hd_sub : ∀ s : ℝ, DifferentiableAt ℝ (fun t : ℝ => t - 1) s :=
    fun s => differentiableAt_id.sub (differentiableAt_const 1)
  have hderiv_sub : ∀ s : ℝ, deriv (fun t : ℝ => t - 1) s = 1 := by
    intro s
    rw [show (fun t : ℝ => t - 1) = id - (fun _ => 1) by rfl,
      deriv_sub differentiableAt_id (differentiableAt_const 1), deriv_id, deriv_const, sub_zero]
  have hd1 : deriv (OMA.S_mo_450199.v 1 0 0 2) = fun s : ℝ => 1 - s := by
    funext s
    rw [hv_eq]
    have hsq : DifferentiableAt ℝ (fun t : ℝ => (t - 1) * (t - 1)) s :=
      (hd_sub s).mul (hd_sub s)
    have hnum : DifferentiableAt ℝ (fun t : ℝ => 1 - (t - 1) * (t - 1)) s :=
      (differentiableAt_const 1).sub hsq
    rw [show (fun t : ℝ => (1 - (t - 1) * (t - 1)) / 2) =
      (fun t : ℝ => 1 - (t - 1) * (t - 1)) * (fun _ => (1 / 2 : ℝ)) by
      funext t; change (1 - (t - 1) * (t - 1)) / 2 = (1 - (t - 1) * (t - 1)) * (1 / 2); ring]
    rw [deriv_mul hnum (differentiableAt_const (1 / 2 : ℝ)), deriv_const, mul_zero, add_zero]
    rw [show (fun t : ℝ => 1 - (t - 1) * (t - 1)) =
      (fun _ => 1) - (fun t : ℝ => (t - 1) * (t - 1)) by rfl]
    rw [deriv_sub (differentiableAt_const 1) hsq, deriv_const, zero_sub]
    rw [show (fun t : ℝ => (t - 1) * (t - 1)) = (fun t : ℝ => t - 1) * (fun t : ℝ => t - 1) by rfl]
    rw [deriv_mul (hd_sub s) (hd_sub s), hderiv_sub s]
    ring
  have hd2 : deriv (deriv (OMA.S_mo_450199.v 1 0 0 2)) 1 = -1 := by
    rw [hd1]
    rw [show (fun s : ℝ => 1 - s) = (fun _ => 1) - id by rfl,
      deriv_sub (differentiableAt_const 1) differentiableAt_id, deriv_const, deriv_id, zero_sub]
  have hmem : (1 : ℝ) ∈ Set.Icc 0 2 := ⟨by norm_num, by norm_num⟩
  have hineq := hmain 1 0 0 2 (by norm_num) (le_refl 0) (by norm_num) 1 hmem
  have hv1 : OMA.S_mo_450199.v 1 0 0 2 1 = 1 / 2 := by
    rw [hv_eq]
    norm_num
  rw [hd2, hv1] at hineq
  linarith
