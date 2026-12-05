import OMAStatements.S_arxiv_2206_05177
import Mathlib

-- Problem: T_i f = t f forces f symmetric in x_i, x_{i+1} (arXiv 2206.05177, Remark 1)
-- Upstream: formal-conjectures statements/arxiv-2206.05177.lean (declaration
-- OMA.S_arxiv_2206_05177.main)
-- T_i f = t f leaves (t x_i - x_{i+1})/(x_i - x_{i+1}) (K f - f) = 0 in the fraction field.
-- Both t x_i - x_{i+1} and x_i - x_{i+1} are nonzero (coefficient -1 at x_{i+1}), and the
-- embedding into the fraction field is injective, so K f = f.

namespace OMA.P220605177

open MvPolynomial OMA.S_arxiv_2206_05177

theorem lin_ne_zero {N : ℕ} (c : Kqt) (a b : Fin N) (hab : a ≠ b) :
    (C c * X a - X b : MvPolynomial (Fin N) Kqt) ≠ 0 := by
  intro h
  have := congrArg (coeff (Finsupp.single b 1)) h
  rw [coeff_sub, coeff_C_mul, coeff_X', coeff_X, coeff_zero] at this
  have hs : Finsupp.single a 1 ≠ Finsupp.single b 1 := by
    intro e
    exact hab (Finsupp.single_left_injective one_ne_zero e)
  rw [if_neg hs] at this
  simp at this

end OMA.P220605177

open OMA.P220605177 MvPolynomial OMA.S_arxiv_2206_05177 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2206_05177.main := by
  intro N i hi f h
  have hinj : Function.Injective (emb N) := IsFractionRing.injective _ _
  have hab : (⟨i, by omega⟩ : Fin N) ≠ ⟨i + 1, hi⟩ := by
    intro e
    have := congrArg Fin.val e
    simp at this
  unfold heckeT at h
  have h0 := add_eq_left.1 h
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exfalso
    rcases div_eq_zero_iff.1 h1 with h2 | h2
    · apply lin_ne_zero tpar _ _ hab
      apply hinj
      rw [h2, map_zero]
    · apply lin_ne_zero 1 _ _ hab
      apply hinj
      rw [map_zero, ← h2, C_1, one_mul]
  · exact hinj (sub_eq_zero.1 h1)
