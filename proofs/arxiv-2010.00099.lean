import OMAStatements.S_arxiv_2010_00099
import Mathlib

-- A sum of k + 1 positive naturals is at least k + 1, so there are no weights when i ≤ k.
lemma OMA.weights_isEmpty_aux {k i : ℕ} (h : i ≤ k) :
    IsEmpty (OMA.S_arxiv_2010_00099.Weights k i) := by
  constructor
  intro w
  have h1 : ∑ _j : Fin (k + 1), 1 ≤ ∑ j : Fin (k + 1), w.1 j :=
    Finset.sum_le_sum (fun j _ => Nat.succ_le_of_lt (w.2.1 j))
  have h2 := w.2.2
  simp at h1
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_00099.main := by
  intro n V D _ _ δ split iterate graded coradical
  have part1 : ∀ k, graded k ⊆ coradical k := by
    intro k a ha i
    by_cases hlt : k < i.val
    · have h0 : a i = 0 := ha i hlt
      rw [h0, map_zero]
    · have hempty : IsEmpty (OMA.S_arxiv_2010_00099.Weights k i.val) :=
        OMA.weights_isEmpty_aux (by omega)
      funext w
      exact (hempty.false w).elim
  refine ⟨part1, ?_⟩
  intro hinj k
  apply Set.Subset.antisymm (part1 k)
  intro a ha i hlt
  have hall : ∀ m, k ≤ m → δ m i (a i) = 0 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ha i
    | succ m hm ih =>
      rw [iterate m i, AddMonoidHom.comp_apply, ih, map_zero]
  have h1 := hall (i.val - 1) (by omega)
  apply hinj i (by omega)
  rw [h1, map_zero]
