import OMAStatements.S_arxiv_2002_06164

open OMA.S_arxiv_2002_06164

private lemma finRotate_val_of_ne_last {m : ℕ} (j : Fin (m + 1)) (hj : j ≠ Fin.last m) :
    (finRotate (m + 1) j).val = j.val + 1 :=
  coe_finRotate_of_ne_last hj

private lemma aeColoopless_hat_add_one (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) :
    aeColoopless (hat σ) + 1 = aeLoopless σ := by
  dsimp only [aeColoopless, aeLoopless, hat]
  have hcard :
      (Finset.univ.filter fun i : Fin (m + 1) => (σ * (finRotate (m + 1))⁻¹) i < i).card =
      (Finset.univ.filter fun j : Fin (m + 1) => σ j < finRotate (m + 1) j).card := by
    refine Finset.card_bij (fun i _ => (finRotate (m + 1))⁻¹ i) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [Equiv.Perm.mul_apply] using hi.2
    · intro i1 _ i2 _ h
      exact (finRotate (m + 1))⁻¹.injective h
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨finRotate (m + 1) j, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [Equiv.Perm.mul_apply] using hj.2
  rw [hcard]
  have hset :
      (Finset.univ.filter fun j : Fin (m + 1) => σ j < finRotate (m + 1) j) =
      (Finset.univ.filter fun j : Fin (m + 1) => σ j ≤ j).erase (Fin.last m) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hj : j = Fin.last m
    · subst hj
      have hrot : (finRotate (m + 1) (Fin.last m)).val = 0 := by
        simpa using coe_finRotate (Fin.last m)
      simp only [not_true_eq_false, false_and, iff_false, Fin.lt_def, hrot]
      omega
    · have hval := finRotate_val_of_ne_last j hj
      simp only [hj, ne_eq, not_false_eq_true, true_and, Fin.lt_def, Fin.le_def, hval]
      omega
  rw [hset]
  have hlast : Fin.last m ∈ (Finset.univ.filter fun j : Fin (m + 1) => σ j ≤ j) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Fin.le_last _⟩
  exact Finset.card_erase_add_one hlast

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_06164.main := by
  intro m
  refine ⟨aeColoopless_hat_add_one m, fun k => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro σ hσ
    change aeColoopless (hat σ) = k
    have h := aeColoopless_hat_add_one m σ
    change aeLoopless σ = k + 1 at hσ
    omega
  · intro σ1 _ σ2 _ h
    dsimp only [hat] at h
    exact mul_right_cancel h
  · intro τ hτ
    change aeColoopless τ = k at hτ
    refine ⟨τ * finRotate (m + 1), ?_, ?_⟩
    · change aeLoopless (τ * finRotate (m + 1)) = k + 1
      have h := aeColoopless_hat_add_one m (τ * finRotate (m + 1))
      have hhat : hat (τ * finRotate (m + 1)) = τ := by
        dsimp only [hat]
        rw [mul_assoc, mul_inv_cancel, mul_one]
      rw [hhat, hτ] at h
      exact h.symm
    · dsimp only [hat]
      rw [mul_assoc, mul_inv_cancel, mul_one]
