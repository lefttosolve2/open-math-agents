import OMAStatements.S_arxiv_1910_11723

open OMA.S_arxiv_1910_11723 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_11723.main := by
  intro n k A B α f
  have hpderiv_uSum : ∀ (S : Finset (Fin (n - 1))),
      pderiv α (uSum S) = C (delta α S) := by
    intro S
    rw [uSum, map_sum]
    simp only [pderiv_X, Pi.single_apply, delta]
    by_cases hα : α ∈ S
    · simp [hα]
    · simp [hα]
  have hcomm_uSum : ∀ (S : Finset (Fin (n - 1))) (g : MvPolynomial (Fin (n - 1)) ℝ),
      uSum S * pderiv α g - pderiv α (uSum S * g) = -(C (delta α S) * g) := by
    intro S g
    rw [pderiv_mul, hpderiv_uSum S]
    ring
  have hpderiv_comm : ∀ (i j : Fin (n - 1)) (g : MvPolynomial (Fin (n - 1)) ℝ),
      pderiv i (pderiv j g) = pderiv j (pderiv i g) := by
    intro i j g
    by_cases hij : i = j
    · subst hij; rfl
    · ext m
      simp only [coeff_pderiv, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
        hij, Ne.symm hij, if_false, add_zero,
        add_right_comm m (Finsupp.single j 1) (Finsupp.single i 1)]
      ring
  have hEop_comm : Eop k (pderiv α f) - pderiv α (Eop k f) = -pderiv α f := by
    simp only [Eop, map_sub, map_sum, pderiv_C_mul]
    have hsum : (∑ i : Fin (n - 1), pderiv α (X i * pderiv i f)) =
        pderiv α f + ∑ i : Fin (n - 1), X i * pderiv i (pderiv α f) := by
      simp only [pderiv_mul, pderiv_X, Pi.single_apply]
      rw [Finset.sum_add_distrib]
      have h1 : (∑ i : Fin (n - 1), (if i = α then (1 : MvPolynomial (Fin (n - 1)) ℝ) else 0) *
          pderiv i f) = pderiv α f := by
        simp
      have h2 : (∑ i : Fin (n - 1), X i * pderiv α (pderiv i f)) =
          ∑ i : Fin (n - 1), X i * pderiv i (pderiv α f) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hpderiv_comm α i f]
      rw [h1, h2]
    rw [hsum]
    ring
  refine ⟨?_, hcomm_uSum A f⟩
  have hB := hcomm_uSum B (Eop k f)
  calc uSum B * Eop k (pderiv α f) - pderiv α (uSum B * Eop k f)
      = uSum B * (Eop k (pderiv α f) - pderiv α (Eop k f)) +
          (uSum B * pderiv α (Eop k f) - pderiv α (uSum B * Eop k f)) := by ring
    _ = uSum B * (-pderiv α f) + -(C (delta α B) * Eop k f) := by rw [hEop_comm, hB]
    _ = -(uSum B * pderiv α f) - C (delta α B) * Eop k f := by ring
