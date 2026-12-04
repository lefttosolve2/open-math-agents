import OMAStatements.S_arxiv_1803_09558
import Mathlib

namespace OMA.D180309

open Polynomial

theorem key_main : type_of% @OMA.S_arxiv_1803_09558.main := by
  intro k _ p _ hp f hf hsupport
  have hnot : ∀ g : LaurentSeries k, g ^ p ≠ f := by
    intro g hg
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [zero_pow hp.ne_zero] at hg
      exact hf hg.symm
    have hord : f.order = p • g.order := by
      rw [← hg, HahnSeries.order_pow]
    have hdvd : (p : ℤ) ∣ f.order := by
      rw [hord, nsmul_eq_mul]
      exact dvd_mul_right _ _
    exact HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hf).symm (hsupport _ hdvd)
  haveI : Fact (Irreducible (X ^ p - C f)) := ⟨X_pow_sub_C_irreducible_of_prime hp hnot⟩
  exact Field.toIsField _

end OMA.D180309

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_09558.main := OMA.D180309.key_main
