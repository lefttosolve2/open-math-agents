import OMAStatements.S_arxiv_2406_18855

namespace OMA.P_arxiv_2406_18855

open OMA.S_arxiv_2406_18855
open scoped BigOperators

theorem solution : ∀ (n : ℕ) (c : ℝ → ℝ → ℝ) (a : ℝ → ℝ),
    let ρ := fun x y => Real.exp (-c x y - a x - a y)
    (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, ρ (grid i) (grid (σ i))) /
        (n.factorial : ℝ) =
      (∑ σ : Equiv.Perm (Fin n), Real.exp
        (-(∑ i : Fin n, c (grid i) (grid (σ i))) - 2 * ∑ i : Fin n, a (grid i))) /
        (n.factorial : ℝ) ∧
    (∑ σ : Equiv.Perm (Fin n), Real.exp
        (-(∑ i : Fin n, c (grid i) (grid (σ i))) - 2 * ∑ i : Fin n, a (grid i))) /
        (n.factorial : ℝ) =
      partition n c * Real.exp (-2 * ∑ i : Fin n, a (grid i)) := by
  intro n c a
  dsimp only
  constructor
  · congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Real.exp_sum]
    congr 1
    have hperm : ∑ i : Fin n, a (grid (σ i)) = ∑ i : Fin n, a (grid i) :=
      Equiv.sum_comp σ (fun i => a (grid i))
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, hperm]
    ring
  · unfold partition
    rw [div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Real.exp_add]
    congr 1
    ring

end OMA.P_arxiv_2406_18855

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_18855.main := OMA.P_arxiv_2406_18855.solution
