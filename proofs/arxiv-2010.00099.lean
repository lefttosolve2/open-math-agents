import OMAStatements.S_arxiv_2010_00099
import Mathlib

open OMA.S_arxiv_2010_00099

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_00099.main := by
  intro n V D _ _ δ split iterate graded coradical
  -- no weights when i ≤ k
  have hempty : ∀ k (i : Fin (n + 1)), i.val ≤ k → IsEmpty (Weights k i.val) := by
    intro k i hi
    refine ⟨fun ⟨a, ha, hs⟩ => ?_⟩
    have : ∑ j : Fin (k + 1), 1 ≤ ∑ j, a j := Finset.sum_le_sum fun j _ => ha j
    simp at this
    omega
  have hzero : ∀ k (i : Fin (n + 1)), i.val ≤ k → ∀ x, δ k i x = 0 := by
    intro k i hi x
    haveI := hempty k i hi
    funext w
    exact isEmptyElim w
  have hsub : ∀ k, graded k ⊆ coradical k := by
    intro k a ha i
    by_cases hi : i.val ≤ k
    · exact hzero k i hi _
    · rw [ha i (by omega), map_zero]
  refine ⟨hsub, fun hinj k => Set.Subset.antisymm (hsub k) fun a ha i hki => ?_⟩
  have hδ : ∀ m, k ≤ m → δ m i (a i) = 0 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ha i
    | succ m _ ih => rw [iterate, AddMonoidHom.comp_apply, ih, map_zero]
  apply hinj i (by omega)
  rw [hδ _ (by omega), map_zero]
