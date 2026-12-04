import OMAStatements.S_arxiv_2002_06164

open Finset OMA.S_arxiv_2002_06164

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_06164.main := by
  intro m
  have hcount (σ : Equiv.Perm (Fin (m+1))) :
      aeColoopless (hat σ) + 1 = aeLoopless σ := by
    unfold aeColoopless aeLoopless
    simp only [card_eq_sum_ones, sum_filter]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [not_lt_zero, if_false, zero_add, Fin.le_last, if_true]
    congr 1
    apply sum_congr rfl
    intro i _
    have hrot : finRotate (m+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
    have he : hat σ i.succ = σ i.castSucc := by
      rw [hat, Equiv.Perm.mul_apply, ← hrot]
      exact congrArg σ ((finRotate (m+1)).symm_apply_apply i.castSucc)
    rw [he]
    have hiff : σ i.castSucc < i.succ ↔ σ i.castSucc ≤ i.castSucc := by
      simp only [Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      omega
    simp only [hiff]
  refine ⟨hcount, fun k => ⟨?_,?_,?_⟩⟩
  · intro σ hσ
    change aeLoopless σ = k+1 at hσ
    change aeColoopless (hat σ) = k
    have h := hcount σ
    omega
  · intro σ _ τ _ h
    exact mul_right_cancel h
  · intro τ hτ
    let σ := τ * finRotate (m+1)
    have he : hat σ = τ := by simp [σ,hat,mul_assoc]
    refine ⟨σ,?_,he⟩
    change aeLoopless σ = k+1
    have h := hcount σ
    change aeColoopless τ = k at hτ
    rw [he,hτ] at h
    exact h.symm
