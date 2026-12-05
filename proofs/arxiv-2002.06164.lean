import OMAStatements.S_arxiv_2002_06164
import Mathlib

open OMA.S_arxiv_2002_06164

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_06164.main := by
  intro m
  have key : ∀ σ : Equiv.Perm (Fin (m + 1)), aeColoopless (hat σ) + 1 = aeLoopless σ := by
    intro σ
    unfold aeColoopless aeLoopless hat
    have hA : (Finset.univ.filter fun i => (σ * (finRotate (m + 1))⁻¹) i < i).card
        = (Finset.univ.filter fun j => σ j < finRotate (m + 1) j).card := by
      symm
      apply Finset.card_equiv (finRotate (m + 1))
      intro j
      simp
    have hB : (Finset.univ.filter fun j => σ j < finRotate (m + 1) j)
        = (Finset.univ.filter fun j => σ j ≤ j).erase (Fin.last m) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hj : j = Fin.last m
      · subst hj
        simp [finRotate_last]
      · have h1 := coe_finRotate_of_ne_last hj
        simp only [hj, ne_eq, not_false_eq_true, true_and]
        rw [Fin.lt_def, Fin.le_def, h1]
        omega
    rw [hA, hB]
    exact Finset.card_erase_add_one (by simp [Fin.le_last])
  refine ⟨key, fun k => ⟨?_, ?_, ?_⟩⟩
  · intro σ hσ
    have := key σ
    simp only [Set.mem_setOf_eq] at hσ ⊢
    omega
  · intro σ _ τ _ h
    exact mul_right_cancel h
  · intro τ hτ
    have h1 : hat (τ * finRotate (m + 1)) = τ := by unfold hat; rw [mul_inv_cancel_right]
    refine ⟨τ * finRotate (m + 1), ?_, h1⟩
    have := key (τ * finRotate (m + 1))
    rw [h1] at this
    simp only [Set.mem_setOf_eq] at hτ ⊢
    omega
