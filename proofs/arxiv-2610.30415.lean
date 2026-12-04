import OMAStatements.S_arxiv_2610_30415

open Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_30415.main := by
  intro N n _ _ p s hp _ hsp
  let κ : Fin n → ℝ := fun i => (N-s i*p i)/(p i-1)
  let K := Finset.univ.sup' Finset.univ_nonempty κ
  let Q : Fin n → ℝ := fun i => p i-1+s i*p i/K
  have hk (i : Fin n) : 0 < κ i := div_pos (sub_pos.mpr (hsp i)) (sub_pos.mpr (hp i))
  have hle (i : Fin n) : κ i ≤ K := Finset.le_sup' κ (Finset.mem_univ i)
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty κ
  have hK : 0 < K := (hk j).trans_eq hj.symm
  have he (i : Fin n) : K*Q i-N=(p i-1)*(K-κ i) := by
    have hd : p i-1 ≠ 0 := sub_ne_zero.mpr (hp i).ne'
    dsimp [Q,κ]
    field_simp
    <;> ring
  have hnon (i : Fin n) : 0 ≤ K*Q i-N := by
    rw [he i]
    exact mul_nonneg (sub_nonneg.mpr (hp i).le) (sub_nonneg.mpr (hle i))
  have hz (i : Fin n) : K*Q i-N=0 ↔ κ i=K := by
    rw [he i,mul_eq_zero,sub_eq_zero,sub_eq_zero]
    exact ⟨fun h => (h.resolve_left (hp i).ne').symm,fun h => Or.inr h.symm⟩
  have hEq (i : Fin n) : Q i = (N:ℝ)/K ↔ κ i=K := by
    rw [← hz i, sub_eq_zero, eq_div_iff hK.ne',mul_comm (Q i) K]
  change (∀ i, K*Q i-N=(p i-1)*(K-κ i) ∧ 0 ≤ K*Q i-N ∧ (K*Q i-N=0 ↔ κ i=K)) ∧
    IsLeast (range Q) ((N:ℝ)/K) ∧ _
  refine ⟨fun i => ⟨he i,hnon i,hz i⟩,⟨⟨j,(hEq j).mpr hj.symm⟩,?_⟩,hEq⟩
  rintro _ ⟨i,rfl⟩
  apply (div_le_iff₀ hK).mpr
  linarith [hnon i]
