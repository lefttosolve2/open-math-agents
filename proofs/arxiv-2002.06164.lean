import OMAStatements.S_arxiv_2002_06164

namespace OMAAux2002

open OMA.S_arxiv_2002_06164

theorem part1 (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) :
    aeColoopless (hat σ) + 1 = aeLoopless σ := by
  unfold aeColoopless aeLoopless hat
  rw [Finset.card_filter, Finset.card_filter]
  rw [← Equiv.sum_comp (finRotate (m + 1))]
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, finRotate_last]
  have hlast : σ (Fin.last m) ≤ Fin.last m := Fin.le_last _
  have hz : ¬ σ (Fin.last m) < 0 := fun h => absurd h (Fin.not_lt_zero _)
  simp only [hz, hlast, if_false, if_true]
  have : ∀ i : Fin m, (if σ i.castSucc < finRotate (m + 1) i.castSucc then 1 else 0) =
      (if σ i.castSucc ≤ i.castSucc then 1 else 0) := by
    intro i
    have hne : i.castSucc ≠ Fin.last m := Fin.castSucc_ne_last i
    have hv := coe_finRotate_of_ne_last hne
    congr 1
    apply propext
    rw [Fin.lt_def, Fin.le_def, hv]
    omega
  simp only [this, add_zero]

end OMAAux2002

open OMA.S_arxiv_2002_06164 OMAAux2002 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2002_06164.main := by
  intro m
  refine ⟨part1 m, fun k => ⟨?_, ?_, ?_⟩⟩
  · intro σ hσ
    simp only [Set.mem_ofPred_eq] at hσ ⊢
    have := part1 m σ
    omega
  · intro σ _ τ _ h
    unfold hat at h
    exact mul_right_cancel h
  · intro τ hτ
    simp only [Set.mem_ofPred_eq] at hτ
    refine ⟨τ * finRotate (m + 1), ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq]
      have := part1 m (τ * finRotate (m + 1))
      have e : hat (τ * finRotate (m + 1)) = τ := by
        unfold hat; rw [mul_assoc, mul_inv_cancel, mul_one]
      rw [e] at this
      omega
    · unfold hat; rw [mul_assoc, mul_inv_cancel, mul_one]
