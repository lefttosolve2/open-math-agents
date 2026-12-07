import OMAStatements.S_mo_322648
import Mathlib

open OMA.S_mo_322648

theorem OMA.solution : type_of% @OMA.S_mo_322648.main := by
  refine ⟨Real.cos, (fun x : ℝ => x + Real.pi), (fun x : ℝ => x - Real.pi), Real.contDiff_cos, Real.cos_periodic, ?_, contDiff_id.add contDiff_const, contDiff_id.sub contDiff_const, ?_, ?_, ?_, ?_, ?_⟩
  · intro h u hh hn hu
    have chain (v : ℝ → ℝ) (hv : Differentiable ℝ v) : D (deriv h) (v ∘ h) = deriv v ∘ h := by
      funext x
      unfold D
      rw [deriv_comp x (hv _) ((hh.differentiable (by simp)) _), mul_div_cancel_right₀ _ (hn x)]
      rfl
    have hd : Differentiable ℝ (deriv u) :=
      (contDiff_infty_iff_deriv.mp hu).2.differentiable (by simp)
    have h₁ := chain u (hu.differentiable (by simp))
    have h₂ := chain (deriv u) hd
    have h₃ : D (fun _ => 1) u = deriv u := by
      ext x
      simp [D]
    have h₄ : D (fun _ => 1) (D (fun _ => 1) u) = deriv (deriv u) := by
      rw [h₃]
      ext x
      simp [D]
    funext x
    simp [P, h₁, h₂, h₄]
  · intro x; ring
  · intro x; ring
  · intro x; ring
  · intro x; ring
  · refine ⟨0, ?_⟩
    norm_num

