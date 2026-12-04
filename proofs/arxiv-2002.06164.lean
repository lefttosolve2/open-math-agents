import OMAStatements.S_arxiv_2002_06164
import Mathlib

theorem OMA.S_arxiv_2002_06164_key (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) :
    OMA.S_arxiv_2002_06164.aeColoopless (OMA.S_arxiv_2002_06164.hat σ) + 1 =
      OMA.S_arxiv_2002_06164.aeLoopless σ := by
  unfold OMA.S_arxiv_2002_06164.aeColoopless OMA.S_arxiv_2002_06164.aeLoopless
    OMA.S_arxiv_2002_06164.hat
  rw [Finset.card_filter, Finset.card_filter]
  rw [← Equiv.sum_comp (finRotate (m + 1))]
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hlast : ¬ σ (Fin.last m) < finRotate (m + 1) (Fin.last m) := by
    rw [finRotate_last]; exact Fin.not_lt_zero _
  rw [if_neg hlast, if_pos (Fin.le_last _), add_zero]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h1 : (finRotate (m + 1) i.castSucc : ℕ) = i + 1 :=
    coe_finRotate_of_ne_last (Fin.castSucc_ne_last i)
  have hiff : σ i.castSucc < finRotate (m + 1) i.castSucc ↔ σ i.castSucc ≤ i.castSucc := by
    rw [Fin.lt_def, Fin.le_def, h1, Fin.coe_castSucc]; omega
  simp only [hiff]

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_06164.main := by
  intro m
  refine ⟨OMA.S_arxiv_2002_06164_key m, fun k => ⟨?_, ?_, ?_⟩⟩
  · intro σ hσ
    simp only [Set.mem_setOf_eq] at hσ ⊢
    have := OMA.S_arxiv_2002_06164_key m σ
    omega
  · intro σ _ τ _ h
    unfold OMA.S_arxiv_2002_06164.hat at h
    exact mul_right_cancel h
  · intro τ hτ
    have e : OMA.S_arxiv_2002_06164.hat (τ * finRotate (m + 1)) = τ := by
      unfold OMA.S_arxiv_2002_06164.hat; rw [mul_inv_cancel_right]
    refine ⟨τ * finRotate (m + 1), ?_, e⟩
    simp only [Set.mem_setOf_eq] at hτ ⊢
    have := OMA.S_arxiv_2002_06164_key m (τ * finRotate (m + 1))
    rw [e] at this
    omega
