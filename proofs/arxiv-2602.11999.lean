import OMAStatements.S_arxiv_2602_11999
import Mathlib

/-!
Antisymmetry of the kernels together with the swap invariance of product integrals
gives ∫ k i j d(a × b) = -∫ k j i d(b × a). Applied to the four terms, the pairing
D i j is antisymmetric: D i j = -D j i. Exchanging the order of the double sum then
shows that the total S satisfies S = -S, so S = 0.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2602_11999.main := by
  intro I _ X _ μ μ' _ _ k hk _
  have hsw : ∀ (i j : I) (a : Measure (X i)) (b : Measure (X j)) [SFinite a] [SFinite b],
      ∫ z, k i j z ∂a.prod b = -∫ z, k j i z ∂b.prod a := by
    intro i j a b _ _
    rw [integral_congr_ae (ae_of_all _ (hk i j)), integral_neg, integral_prod_swap (k j i)]
  have hD : ∀ i j, OMA.S_arxiv_2602_11999.differencePairing (μ i) (μ' i) (μ j) (μ' j) (k i j) =
      -OMA.S_arxiv_2602_11999.differencePairing (μ j) (μ' j) (μ i) (μ' i) (k j i) := by
    intro i j
    unfold OMA.S_arxiv_2602_11999.differencePairing
    rw [hsw i j (μ i) (μ j), hsw i j (μ i) (μ' j), hsw i j (μ' i) (μ j), hsw i j (μ' i) (μ' j)]
    ring
  have h1 : ∑ i, ∑ j, OMA.S_arxiv_2602_11999.differencePairing (μ i) (μ' i) (μ j) (μ' j) (k i j) =
      -∑ i, ∑ j, OMA.S_arxiv_2602_11999.differencePairing (μ i) (μ' i) (μ j) (μ' j) (k i j) := by
    conv_lhs => rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hD i j,
      Finset.sum_comm]
    simp only [Finset.sum_neg_distrib]
  linarith
