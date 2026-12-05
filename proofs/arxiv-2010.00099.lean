import OMAStatements.S_arxiv_2010_00099
import Mathlib

open scoped BigOperators

 theorem OMA.solution : type_of% @OMA.S_arxiv_2010_00099.main := by
  intro n V D instV instD δ split iterate
  let graded : ℕ → Set (∀ i, V i) :=
    fun k => {a | ∀ i, k < i.val → a i = 0}
  let coradical : ℕ → Set (∀ i, V i) :=
    fun k => {a | ∀ i, δ k i (a i) = 0}
  have h_empty : ∀ k i (w : OMA.S_arxiv_2010_00099.Weights k i), k < i := by
    intro k i w
    rcases w.property with ⟨hp, hs⟩
    have hsum : k + 1 ≤ ∑ j, w.val j := by
      calc
        k + 1 = ∑ _ : Fin (k + 1), 1 := by simp
        _ ≤ ∑ j, w.val j := by
          apply Finset.sum_le_sum
          intro j hj
          by_contra h_c; push_neg at h_c
          linarith [hp j, iterate i, iterate k]
    omega
  have h_first : ∀ k, graded k ⊆ coradical k := by
    intro k a ha i
    by_cases hki : k < i.val
    · rw [ha i hki]
      exact (δ k i).map_zero
    · ext w
      have hw := h_empty k i.val w
      omega
  have propagate : ∀ k l i x, k ≤ l → δ k i x = 0 → δ l i x = 0 := by
    intro k l
    induction l with
    | zero =>
        intro i x hkl hx
        have : k = 0 := by omega
        subst k
        exact hx
    | succ l ih =>
        intro i x hkl hx
        by_cases hkl' : k ≤ l
        · have hz := ih i x hkl' hx
          rw [iterate l i]
          change (split l i) ((δ l i) x) = 0
          rw [hz]
          exact (split l i).map_zero
        · have : k = l + 1 := by omega
          subst k
          exact hx
  refine ⟨h_first, ?_⟩
  intro hinj k
  apply Set.Subset.antisymm (h_first k)
  intro a ha i hki
  have hi : 0 < i.val := by omega
  have hz0 : δ k i (a i) = 0 := ha i
  have hz : δ (i.val - 1) i (a i) = 0 := by
    apply propagate k (i.val - 1) i (a i) (by omega)
    exact hz0
  apply (hinj i hi)
  rw [hz]
  symm
  exact (δ (i.val - 1) i).map_zero
