import OMAStatements.S_mo_332062

open OMA.S_mo_332062

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332062.main) := by
  rintro ⟨C, hC, h⟩
  set P : lp (fun _ : ℕ => ℝ) 1 := lp.single 1 0 (1 : ℝ) with hPdef
  have hPapp : ∀ i, P i = Pi.single (M := fun _ : ℕ => ℝ) 0 (1:ℝ) i := fun i => lp.single_apply _ _ _ _
  have hP0 : P 0 = 1 := by rw [hPapp]; simp
  have hPs : ∀ i, i ≠ 0 → P i = 0 := by intro i hi; rw [hPapp]; simp [hi]
  have hnn : ∀ i, 0 ≤ P i := by
    intro i; rcases eq_or_ne i 0 with rfl | hi
    · rw [hP0]; norm_num
    · rw [hPs i hi]
  have hanti : Antitone P := by
    intro i j hij
    rcases eq_or_ne j 0 with rfl | hj
    · have : i = 0 := by omega
      subst this; exact le_rfl
    · rw [hPs j hj]; exact hnn i
  have hnorm : ‖P‖ = 1 := by
    rw [hPdef, lp.norm_single (by norm_num)]; simp
  have key := h P (1/2) hnn hanti hnorm (by norm_num) (by norm_num)
  -- phi = 0
  have hcut : cutoff P (1/2) ≤ 1 := by
    apply Nat.sInf_le
    show (∑' j : ℕ, P (1 + j)) ≤ 1/2
    have : (fun j : ℕ => P (1 + j)) = fun _ => 0 := by
      funext j; exact hPs _ (by omega)
    rw [this, tsum_zero]; norm_num
  have hphi : phi P (1/2) = 0 := by
    unfold phi
    have : Finset.Ico 1 (cutoff P (1/2)) = ∅ := by
      ext x; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false, not_and, not_lt]; intro hx; omega
    rw [this, Finset.sum_empty, Real.zero_rpow (by norm_num)]
  -- K bounds
  have hKle : ∀ t, 0 ≤ t → kFunctional P t ≤ t := by
    intro t ht
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro v ⟨a, b, -, rfl⟩
      have := norm_nonneg a; have := norm_nonneg b; positivity
    · refine ⟨0, lp.single 2 0 (1:ℝ), ?_, ?_⟩
      · intro i; rw [lp.single_apply, hPapp]; simp
      · rw [lp.norm_single (by norm_num)]; simp
  have hK1 : 1/2 ≤ kFunctional P 1 := by
    apply le_csInf
    · exact ⟨_, P, 0, fun i => by simp, rfl⟩
    · rintro v ⟨a, b, hab, rfl⟩
      have h1 := lp.norm_apply_le_norm (by norm_num) a 0
      have h2 := lp.norm_apply_le_norm (by norm_num) b 0
      have h3 := hab 0
      rw [hP0] at h3
      simp only [Real.norm_eq_abs] at h1 h2
      have := abs_add_le (a 0) (b 0)
      rw [h3] at this
      norm_num at this
      linarith
  have hpsi : 1/2 ≤ psi P (1/2) := by
    apply le_csInf
    · exact ⟨1, by norm_num, by norm_num; linarith⟩
    · rintro t ⟨ht, hk⟩
      have := hKle t ht
      linarith
  rw [hphi, mul_zero] at key
  linarith
