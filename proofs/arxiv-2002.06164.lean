import OMAStatements.S_arxiv_2002_06164
import Mathlib

-- Lemma lem:hat of arXiv:2002.06164. Reindex the count of hat σ by finRotate: position j + 1 of hat σ
-- holds σ j, and σ j < j + 1 iff σ j ≤ j for j ≠ last, while position 0 never counts and position last
-- of σ always does. So the count drops by one; hat has the inverse τ ↦ τ * finRotate.

namespace OMA.Proof_arxiv_2002_06164

open OMA.S_arxiv_2002_06164

lemma count (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) : aeColoopless (hat σ) + 1 = aeLoopless σ := by
  have h0 : ∀ j, (hat σ (finRotate (m + 1) j) < finRotate (m + 1) j) ↔
      σ j < finRotate (m + 1) j := by
    intro j
    rw [hat, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  have h1 : ∀ j : Fin m,
      (σ j.castSucc < finRotate (m + 1) j.castSucc) ↔ σ j.castSucc ≤ j.castSucc := by
    intro j
    rw [finRotate_apply, Fin.lt_def, Fin.le_def]
    have : ((j.castSucc + 1 : Fin (m + 1)) : ℕ) = j.val + 1 := by
      rw [Fin.val_add_one_of_lt (by simp [Fin.lt_last_iff_ne_last])]; simp
    rw [this]; simp only [Fin.val_castSucc]; omega
  simp only [aeColoopless, aeLoopless, Finset.card_filter]
  rw [← Equiv.sum_comp (finRotate (m + 1))]
  simp only [h0]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := fun i => if σ i ≤ i then 1 else 0)]
  simp only [h1, finRotate_last]
  have h2 : ¬ σ (Fin.last m) < 0 := Fin.not_lt_zero _
  have h3 : σ (Fin.last m) ≤ Fin.last m := Fin.le_last _
  simp only [h2, h3, if_false, if_true, add_zero]

theorem main_proof : ∀ m : ℕ,
    (∀ σ : Equiv.Perm (Fin (m + 1)), aeColoopless (hat σ) + 1 = aeLoopless σ) ∧
    ∀ k : ℕ, Set.BijOn hat {σ : Equiv.Perm (Fin (m + 1)) | aeLoopless σ = k + 1}
      {τ | aeColoopless τ = k} := by
  intro m
  refine ⟨count m, fun k => ⟨?_, ?_, ?_⟩⟩
  · intro σ hσ
    have := count m σ
    simp only [Set.mem_ofPred_eq] at hσ ⊢
    omega
  · intro σ _ τ _ h
    simpa [hat] using h
  · intro τ hτ
    refine ⟨τ * finRotate (m + 1), ?_, by simp [hat]⟩
    have := count m (τ * finRotate (m + 1))
    have e : hat (τ * finRotate (m + 1)) = τ := by simp [hat]
    rw [e] at this
    simp only [Set.mem_ofPred_eq] at hτ ⊢
    omega

end OMA.Proof_arxiv_2002_06164

open OMA.Proof_arxiv_2002_06164 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2002_06164.main := main_proof
