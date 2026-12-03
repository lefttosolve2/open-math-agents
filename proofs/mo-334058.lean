import OMAStatements.S_mo_334058

namespace OMA.P_mo_334058
open OMA.S_mo_334058 MeasureTheory

theorem solution : (∀ x : ℝ, deriv (fun y : ℝ => deriv (fun _ : ℝ => (1:ℝ)) y) x = 0) ∧
  MemLp (fun _ : ℝ => (0:ℝ)) 2 volume ∧ ¬ MemLp (fun _ : ℝ => (1:ℝ)) 2 volume := by
  refine ⟨fun x => ?_, MemLp.zero, ?_⟩
  · have h1 : (fun y : ℝ => deriv (fun _ : ℝ => (1 : ℝ)) y) = fun _ => (0 : ℝ) := by
      ext y; exact deriv_const y (1 : ℝ)
    rw [h1, deriv_const]
  · intro h
    have hlt := h.eLpNorm_lt_top
    have heq : eLpNorm (fun _ : ℝ => (1 : ℝ)) 2 (volume : Measure ℝ) = ⊤ := by
      rw [eLpNorm_const' (1 : ℝ) (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤)]
      simp
    rw [heq] at hlt
    exact lt_irrefl _ hlt

end OMA.P_mo_334058

theorem OMA.solution : type_of% @OMA.S_mo_334058.main := OMA.P_mo_334058.solution
