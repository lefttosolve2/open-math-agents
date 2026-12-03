import OMAStatements.S_arxiv_2504_19330
import Mathlib

theorem OMA.sos_nonneg {n : ℕ} (q : MvPolynomial (Fin n) ℝ)
    (h : OMA.S_arxiv_2504_19330.IsSOS q) (x : Fin n → ℝ) : 0 ≤ MvPolynomial.eval x q := by
  obtain ⟨k, s, rfl⟩ := h
  simp only [map_sum, map_pow]
  exact Finset.sum_nonneg (fun j _ => sq_nonneg _)

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_19330.main := by
  intro n I w l
  constructor
  · rintro ⟨p, hp, h⟩ x hx
    have h0 : 0 ≤ MvPolynomial.eval x (l - ∑ i, p i * w i) := by
      rcases h with h | h
      · exact h x
      · exact OMA.sos_nonneg _ h x
    have hs : 0 ≤ ∑ i, MvPolynomial.eval x (p i) * MvPolynomial.eval x (w i) :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (OMA.sos_nonneg _ (hp i) x) (hx i))
    simp only [map_sub, map_sum, map_mul] at h0
    linarith
  · rintro ⟨ε, p, hε, hp, h⟩ x hx
    have h0 : 0 ≤ MvPolynomial.eval x (l - MvPolynomial.C ε - ∑ i, p i * w i) := by
      rcases h with h | h
      · exact h x
      · exact OMA.sos_nonneg _ h x
    have hs : 0 ≤ ∑ i, MvPolynomial.eval x (p i) * MvPolynomial.eval x (w i) :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (OMA.sos_nonneg _ (hp i) x) (hx i))
    simp only [map_sub, map_sum, map_mul, MvPolynomial.eval_C] at h0
    linarith
