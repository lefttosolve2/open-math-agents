import OMAStatements.S_arxiv_2101_01961
import Mathlib

open OMA.S_arxiv_2101_01961 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_01961.main := by
  rintro ⟨r, v, h⟩
  simp only [z, gamma, Prod.ext_iff, Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul,
    Prod.smul_fst, Prod.smul_snd] at h
  obtain ⟨h1, -, h3⟩ := h
  have hx2 : (x₂ : R) ^ 2 ≠ 0 := pow_ne_zero _ (MvPolynomial.X_ne_zero _)
  have hr : r = -(5 * x₁ ^ 14) - x₂ ^ 10 * v.2.2 := by
    apply mul_right_cancel₀ hx2
    linear_combination -h3
  let e : R →+* ℚ := MvPolynomial.eval (fun b => if b then 0 else 1)
  have := congrArg e h1
  rw [hr] at this
  simp [e] at this
  norm_num at this
