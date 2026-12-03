import OMAStatements.S_mo_203822

namespace OMA.P_mo_203822

open OMA.S_mo_203822

theorem solution : ∀ (E : ℝ → ℝ) (B R σ : ℝ), 1 < R → σ ≠ 0 →
    ((σ^2 = (∫ x in (0 : ℝ)..1,
      (((1/2 : ℝ) * E ((x+B)/(Real.sqrt (2*(R-1))*σ)) +
         (1/2 : ℝ) * E ((x-B)/(Real.sqrt (2*(R-1))*σ)))^((1 : ℕ)-1)) * x)) ↔
      (σ = Real.sqrt 2 / 2 ∨ σ = -Real.sqrt 2 / 2)) := by
  intro E B R σ _ _
  simp only [Nat.sub_self, pow_zero, one_mul, integral_id]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · intro h
    have hfac : (σ - Real.sqrt 2 / 2) * (σ + Real.sqrt 2 / 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> nlinarith

end OMA.P_mo_203822

theorem OMA.solution : type_of% @OMA.S_mo_203822.main := OMA.P_mo_203822.solution
