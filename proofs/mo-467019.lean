import OMAStatements.S_mo_467019
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_467019.main := by
  have hu : ContDiff ℝ ⊤ OMA.S_mo_467019.u := by
    change ContDiff ℝ ⊤ (fun x : ℝ => Real.exp (x^2)); fun_prop
  have hf : ContDiff ℝ ⊤ (fun x : ℝ => -(2 + 4*x^2)) := by fun_prop
  have hsq : ∀ x : ℝ, HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
    intro x
    have h := (hasDerivAt_id x).pow 2
    change HasDerivAt (fun y : ℝ => y^2) ((2:ℝ) * x^(2-1:ℕ) * 1) x at h
    simpa using h
  have h1 : ∀ x : ℝ, deriv OMA.S_mo_467019.u x = (2*x) * Real.exp (x^2) := by
    intro x
    have h := (Real.hasDerivAt_exp (x^2)).comp x (hsq x)
    rw [mul_comm]; exact h.deriv
  have h2 : ∀ x : ℝ, deriv (deriv OMA.S_mo_467019.u) x = (2 + 4*x^2) * Real.exp (x^2) := by
    intro x
    rw [show deriv OMA.S_mo_467019.u = (fun y : ℝ => (2*y) * Real.exp (y^2)) by funext y; exact h1 y]
    have he := (Real.hasDerivAt_exp (x^2)).comp x (hsq x)
    have hp := (hasDerivAt_const x 2).mul (hasDerivAt_id x)
    have hh := hp.mul he
    have heq : (fun y : ℝ => (2*y) * Real.exp (y^2)) = ((fun z : ℝ => 2) * id * (fun z : ℝ => Real.exp (z^2))) := by
      rfl
    rw [heq]
    convert hh.deriv using 1 <;> dsimp [Function.comp_def] <;> ring
  refine ⟨hu, hf, ?_, ?_⟩
  · intro x; rw [h2]; dsimp [OMA.S_mo_467019.u]; ring
  · rintro ⟨c, hc⟩
    have hz := hc 0; have hone := hc 1
    rw [h2] at hz hone
    simp [OMA.S_mo_467019.u] at hz hone
    have ep : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
