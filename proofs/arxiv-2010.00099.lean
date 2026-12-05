import OMAStatements.S_arxiv_2010_00099
import Mathlib

/-!
(i) Below degree k + 1 there are no weights (k + 1 positive integers sum to at least k + 1), so
δ k vanishes there; above, the graded element is zero. (ii) δ k (a i) = 0 propagates to all
δ j with j ≥ k by the splitting relation; injectivity of δ (i - 1) then forces a i = 0.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_00099.main := by
  intro n V D _ _ δ split iterate graded coradical
  have hsub : ∀ k, graded k ⊆ coradical k := by
    intro k a ha
    have ha' : ∀ i, k < i.val → a i = 0 := ha
    show ∀ i, δ k i (a i) = 0
    intro i
    by_cases hk : k < i.val
    · rw [ha' i hk, map_zero]
    · funext w
      exfalso
      have h1 : ∑ _j : Fin (k + 1), (1 : ℕ) ≤ ∑ j, w.1 j :=
        Finset.sum_le_sum fun j _ => w.2.1 j
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
        w.2.2] at h1
      omega
  refine ⟨hsub, fun hinj k => Set.Subset.antisymm (hsub k) ?_⟩
  intro a ha
  have ha' : ∀ i, δ k i (a i) = 0 := ha
  show ∀ i, k < i.val → a i = 0
  intro i hk
  have key : ∀ j, k ≤ j → δ j i (a i) = 0 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact ha' i
    | succ j _ ih => rw [iterate, AddMonoidHom.comp_apply, ih, map_zero]
  apply hinj i (by omega)
  rw [key _ (by omega), map_zero]
