import OMAStatements.S_arxiv_2406_18855
import Mathlib

/-!
A product of exponentials is the exponential of the sum, and summing `a (grid (σ i))` over `i`
is the same as summing `a (grid i)` because `σ` is a permutation. This gives the first equality
term by term. For the second, `exp (u - 2 S) = exp u * exp (-2 S)` and the common factor comes
out of the sum over permutations.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_18855.main := by
  intro n c a ρ
  have key : ∀ σ : Equiv.Perm (Fin n),
      ∏ i : Fin n, ρ (OMA.S_arxiv_2406_18855.grid i) (OMA.S_arxiv_2406_18855.grid (σ i))
        = Real.exp (-(∑ i : Fin n, c (OMA.S_arxiv_2406_18855.grid i)
            (OMA.S_arxiv_2406_18855.grid (σ i)))
          - 2 * ∑ i : Fin n, a (OMA.S_arxiv_2406_18855.grid i)) := by
    intro σ
    show ∏ i : Fin n, Real.exp (-c (OMA.S_arxiv_2406_18855.grid i)
        (OMA.S_arxiv_2406_18855.grid (σ i)) - a (OMA.S_arxiv_2406_18855.grid i)
        - a (OMA.S_arxiv_2406_18855.grid (σ i))) = _
    rw [← Real.exp_sum]
    congr 1
    have hσ : ∑ i : Fin n, a (OMA.S_arxiv_2406_18855.grid (σ i))
        = ∑ i : Fin n, a (OMA.S_arxiv_2406_18855.grid i) :=
      Equiv.sum_comp σ (fun i => a (OMA.S_arxiv_2406_18855.grid i))
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, hσ]
    ring
  refine ⟨?_, ?_⟩
  · congr 1
    exact Finset.sum_congr rfl fun σ _ => key σ
  · unfold OMA.S_arxiv_2406_18855.partition
    rw [div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Real.exp_add]
    congr 1
    ring
