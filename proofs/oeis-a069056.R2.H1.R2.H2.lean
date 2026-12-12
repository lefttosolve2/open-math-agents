import OMAReductions.R_oeis_a069056_R2_H1_R2

-- Credit: @billylubanski
open Matrix Finset

-- Generalized the following integer determinant estimate to real entries.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Green27.green_27.lower.lean#L7368-L7389 (via LTS Wiki)
private theorem abs_det_le_prod_col_l1 {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    |A.det| ≤ ∏ c, ∑ r, |A r c| := by
  classical
  rw [Matrix.det_apply]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have habs : ∀ σ : Equiv.Perm ι,
      |Equiv.Perm.sign σ • ∏ i, A (σ i) i| = ∏ i, |A (σ i) i| := by
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
      simp [h, Units.smul_def, Finset.abs_prod]
  have hinj : Function.Injective (fun σ : Equiv.Perm ι => (⇑σ : ι → ι)) :=
    fun σ τ h => Equiv.coe_fn_injective h
  calc ∑ σ : Equiv.Perm ι, |Equiv.Perm.sign σ • ∏ i, A (σ i) i|
      = ∑ σ : Equiv.Perm ι, ∏ i, |A (σ i) i| :=
        Finset.sum_congr rfl fun σ _ => habs σ
    _ = ∑ f ∈ Finset.univ.map ⟨_, hinj⟩, ∏ i, |A (f i) i| :=
        (Finset.sum_map Finset.univ ⟨_, hinj⟩ (fun g => ∏ i, |A (g i) i|)).symm
    _ ≤ ∑ f : ι → ι, ∏ i, |A (f i) i| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun f _ _ => Finset.prod_nonneg fun i _ => abs_nonneg _)
    _ = ∏ i, ∑ r, |A r i| := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem OMA.solution : OMA.R_oeis_a069056_R2_H1_R2.H2 := by
  classical
  intro P hP c hc A v hv hdiag hoff hpos hsmall
  let M := (Int.castRingHom ℝ).mapMatrix A * diagonal v
  have entry (i j : P) : M i j = (A i j : ℝ) * v j := by
    unfold M
    rw [Matrix.mul_diagonal]
    rfl
  have vd (i : P) : 0 < v i := by linarith [hv i]
  have diag (i : P) : M i i = (c : ℝ) * v i := by rw [entry, hdiag]; norm_cast
  have off (i j : P) (hne : i ≠ j) : M i j ≤ 0 := by
    rw [entry]
    exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hoff _ _ hne) (vd _).le
  let u := fun i : P => ∑ j, M i j
  have up (i : P) : 0 < u i := by simpa only [u,entry] using hpos i
  have sr (i : P) : ∑ j ∈ univ.erase i, |M i j| = M i i - u i := by
    calc
      _ = ∑ j ∈ univ.erase i, -M i j :=
        sum_congr rfl fun j hj => abs_of_nonpos (off i j (mem_erase.mp hj).1.symm)
      _ = _ := by
        rw [sum_neg_distrib]
        unfold u
        rw [← sum_erase_add _ _ (mem_univ i)]
        ring
  have hmd (i : P) : 0 < M i i := by rw [diag]; exact mul_pos (by positivity) (vd _)
  have md : M.det ≠ 0 := by
    apply det_ne_zero_of_sum_row_lt_diag
    intro i
    simp only [Real.norm_eq_abs, sr, abs_of_pos (hmd i)]
    linarith [up i]
  have dA : M.det = (A.det : ℝ) * ∏ i, v i := by
    unfold M
    rw [det_mul, det_diagonal, ← RingHom.map_det]
    rfl
  have ha : A.det ≠ 0 := by intro hz; apply md; rw [dA,hz]; simp
  have hlow : 1 ≤ |(A.det : ℝ)| := by exact_mod_cast Int.one_le_abs ha
  let D : ℝ := (c : ℝ) * ((2^c-1 : ℕ) : ℝ)
  have hD : 0 ≤ D := by unfold D; positivity
  let t : P := ⟨hP.choose, hP.choose_spec⟩
  let B := M.updateCol t (D • u)
  have hB : B.det = D * M.det := by
    have he : (M.updateCol t u).det = M.det := by
      simpa [u] using M.det_updateCol_sum t (fun _ => (1 : ℝ))
    exact (M.det_updateCol_smul t D u).trans (congrArg (D * ·) he)
  have col (i : P) : |B i t| ≤ 2 * M i i := by
    have hsm : ((2^c-1 : ℕ) : ℝ) * u i ≤ 1 := by simpa only [u,entry] using hsmall i
    have hdt : D * u i ≤ (c:ℝ) := by
      unfold D
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hsm (by positivity : 0 ≤ (c:ℝ))).trans (by simp)
    change |(M.updateCol t (D • u)) i t| ≤ _
    rw [Matrix.updateCol_self, Pi.smul_apply, smul_eq_mul, abs_of_nonneg (mul_nonneg hD (up i).le)]
    rw [diag]
    nlinarith [mul_le_mul_of_nonneg_left (hv i) (by positivity : 0 ≤ (c:ℝ))]
  have row (i : P) : ∑ j, |B i j| ≤ (4 * (c:ℝ)) * v i := by
    have herase : ∑ j ∈ univ.erase t, |B i j| = ∑ j ∈ univ.erase t, |M i j| := by
      refine sum_congr rfl fun j hj => ?_
      unfold B
      rw [Matrix.updateCol_ne (mem_erase.mp hj).1]
    have hrow : ∑ j, |M i j| ≤ 2 * M i i := by
      rw [← sum_erase_add _ _ (mem_univ i), sr, abs_of_pos (hmd i)]
      linarith [up i]
    rw [← sum_erase_add _ _ (mem_univ t), herase]
    have hsub : (∑ j ∈ univ.erase t, |M i j|) ≤ ∑ j, |M i j| :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => abs_nonneg _)
    linarith [col i, diag i]
  have hprod : 0 < ∏ i, v i := prod_pos fun i _ => vd i
  have upper := abs_det_le_prod_col_l1 Bᵀ
  rw [Matrix.det_transpose] at upper
  simp only [Matrix.transpose_apply] at upper
  have hbound : D * (∏ i, v i) ≤ (4*(c:ℝ))^P.card * (∏ i, v i) := by
    calc
      _ ≤ |B.det| := by
        rw [hB, dA, abs_mul, abs_of_nonneg hD, abs_mul, abs_of_pos hprod]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hprod.le hlow) hD
      _ ≤ ∏ i, ∑ j, |B i j| := upper
      _ ≤ ∏ i, (4*(c:ℝ)) * v i := prod_le_prod
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (fun i _ => row i)
      _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_coe]
  have hh := le_of_mul_le_mul_right hbound hprod
  unfold D at hh
  exact_mod_cast hh