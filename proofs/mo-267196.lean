import OMAStatements.S_mo_267196

open OMA.S_mo_267196 Polynomial

lemma fc_apply (c : ℚ) (a : A) :
    fc c a = TrivSqZeroExt.inl (a.fst.eval 0) + TrivSqZeroExt.inr (c * a.snd.eval 0) := rfl

lemma fc_graded (c : ℚ) (n : ℤ) (a : A) (ha : a ∈ gA n) : fc c a ∈ gB n := by
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨i, ⟨hn, rfl⟩ | ⟨hn, rfl⟩⟩ := h
    · by_cases hi : i = 0
      · subst hi
        apply Submodule.subset_span
        left
        refine ⟨by simpa using hn, ?_⟩
        rw [fc_apply]
        ext <;> simp
      · have : fc c (TrivSqZeroExt.inl (X ^ i : ℚ[X])) = 0 := by
          rw [fc_apply]
          ext <;> simp [hi]
        rw [this]
        exact zero_mem _
    · by_cases hi : i = 0
      · subst hi
        have : fc c (TrivSqZeroExt.inr (X ^ 0 : ℚ[X])) = c • (TrivSqZeroExt.inr 1 : B) := by
          rw [fc_apply]
          ext <;> simp
        rw [this]
        apply Submodule.smul_mem
        apply Submodule.subset_span
        right
        exact ⟨by simpa using hn, rfl⟩
      · have : fc c (TrivSqZeroExt.inr (X ^ i : ℚ[X])) = 0 := by
          rw [fc_apply]
          ext <;> simp [hi]
        rw [this]
        exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

lemma fc_dA (c : ℚ) (a : A) : fc c (dA a) = 0 := by
  have : dA a = TrivSqZeroExt.inl (a.snd * X ^ 2) := rfl
  rw [this, fc_apply]
  ext <;> simp

noncomputable def hMap (c c' : ℚ) : A →ₗ[ℚ] B where
  toFun a := TrivSqZeroExt.inr ((c - c') * a.fst.coeff 2)
  map_add' a b := by ext <;> simp [mul_add]
  map_smul' r a := by ext <;> simp [mul_left_comm]

lemma hMap_graded (c c' : ℚ) (n : ℤ) (a : A) (ha : a ∈ gA n) : hMap c c' a ∈ gB (n - 1) := by
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨i, ⟨hn, rfl⟩ | ⟨hn, rfl⟩⟩ := h
    · by_cases hi : i = 2
      · subst hi
        have : hMap c c' (TrivSqZeroExt.inl (X ^ 2 : ℚ[X])) = (c - c') • (TrivSqZeroExt.inr 1 : B) := by
          ext <;> simp [hMap]
        rw [this]
        apply Submodule.smul_mem
        apply Submodule.subset_span
        right
        exact ⟨by omega, rfl⟩
      · have : hMap c c' (TrivSqZeroExt.inl (X ^ i : ℚ[X])) = 0 := by
          ext <;> simp [hMap, coeff_X_pow, Ne.symm hi]
        rw [this]
        exact zero_mem _
    · have : hMap c c' (TrivSqZeroExt.inr (X ^ i : ℚ[X])) = 0 := by
        ext <;> simp [hMap]
      rw [this]
      exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

lemma hMap_dA (c c' : ℚ) (a : A) : hMap c c' (dA a) = fc c a - fc c' a := by
  have : dA a = TrivSqZeroExt.inl (a.snd * X ^ 2) := rfl
  rw [this, fc_apply, fc_apply]
  ext <;> simp [hMap, coeff_mul_X_pow', coeff_zero_eq_eval_zero]
  ring

noncomputable def My : Matrix (Fin 4) (Fin 4) ℚ := !![0,0,0,0; 1,0,0,0; 0,0,0,0; 0,0,1,0]
noncomputable def Ms : Matrix (Fin 4) (Fin 4) ℚ := !![0,0,0,0; 0,0,0,0; 1,0,0,0; 0,-1,0,0]

lemma psi_sq (m : Fin 2 → ℚ) :
    ((LinearMap.proj (0 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ).smulRight My +
      (LinearMap.proj (1 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ).smulRight Ms) m *
    ((LinearMap.proj (0 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ).smulRight My +
      (LinearMap.proj (1 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ).smulRight Ms) m = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [My, Ms, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals ring

lemma sy_ne : sE * yE ≠ 0 := by
  intro h
  have h1 := congrArg (ExteriorAlgebra.lift ℚ ⟨_, psi_sq⟩) h
  simp [yE, sE, ExteriorAlgebra.lift_ι_apply] at h1
  have h2 := congrFun (congrFun h1 3) 0
  simp [My, Ms, Matrix.mul_apply, Fin.sum_univ_four] at h2

lemma gR2_zero (r : PF) (hr : r ∈ gR 2) : r = 0 := by
  have : {r : PF | ∃ k : ℕ, ((2:ℤ) = 0 ∧ r = X ^ k) ∨ ((2:ℤ) = 1 ∧ r = X ^ k * C sE) ∨
      ((2:ℤ) = 3 ∧ r = X ^ k * C yE) ∨ ((2:ℤ) = 4 ∧ r = X ^ k * C (sE * yE))} = ∅ := by
    ext r
    simp
  unfold gR at hr
  rw [this, Submodule.span_empty] at hr
  simpa using hr

lemma gR3_form (r : PF) (hr : r ∈ gR 3) :
    ∃ p : ℚ[X], r = p.map (algebraMap ℚ E) * C yE := by
  unfold gR at hr
  induction hr using Submodule.span_induction with
  | mem r h =>
    obtain ⟨k, h | h | h | h⟩ := h
    · omega
    · omega
    · exact ⟨X ^ k, by simp [h.2]⟩
    · omega
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p + q, by rw [hp, hq, Polynomial.map_add, add_mul]⟩
  | smul ρ x _ hx =>
    obtain ⟨p, hp⟩ := hx
    refine ⟨ρ • p, ?_⟩
    rw [hp, Polynomial.map_smul, smul_mul_assoc, algebraMap_smul]

lemma phiE_yE : phiE yE = DualNumber.eps := by
  simp [phiE, yE, ExteriorAlgebra.lift_ι_apply]

lemma deriv_zero_of_dR (p : ℚ[X]) (h : dR (p.map (algebraMap ℚ E) * C yE) = 0) :
    derivative p = 0 := by
  have h' : C sE * derivative (p.map (algebraMap ℚ E) * C yE) = 0 := h
  rw [derivative_mul, derivative_C, mul_zero, add_zero, Polynomial.derivative_map] at h'
  ext n
  have h2 := congrArg (fun q => q.coeff n) h'
  simp only [coeff_C_mul, coeff_mul_C, coeff_map, coeff_zero] at h2
  have h3 : (derivative p).coeff n • (sE * yE) = 0 := by
    rw [← h2, Algebra.smul_def, ← mul_assoc, Algebra.commutes, mul_assoc]
  simpa [sy_ne] using h3

theorem OMA.solution : type_of% @OMA.S_mo_267196.main := by
  intro c c'
  refine ⟨⟨fc_graded c, fc_dA c⟩, ⟨hMap c c', hMap_graded c c', hMap_dA c c'⟩, ?_⟩
  rintro ⟨H, hgr, hd, h0, h1⟩
  have hv3 : (TrivSqZeroExt.inr 1 : A) ∈ gA 3 := by
    apply Submodule.subset_span
    exact ⟨0, Or.inr ⟨by norm_num, by simp⟩⟩
  have hu2 : (TrivSqZeroExt.inl X : A) ∈ gA 2 := by
    apply Submodule.subset_span
    exact ⟨1, Or.inl ⟨by norm_num, by simp⟩⟩
  have hu : H (TrivSqZeroExt.inl X) = 0 := gR2_zero _ (hgr 2 _ hu2)
  obtain ⟨p, hp⟩ := gR3_form _ (hgr 3 _ hv3)
  have hdv : dA (TrivSqZeroExt.inr 1 : A) = (TrivSqZeroExt.inl X : A) * TrivSqZeroExt.inl X := by
    ext <;> simp [dA, pow_two]
  have h4 : dR (H (TrivSqZeroExt.inr 1)) = 0 := by
    rw [← hd, hdv, map_mul, hu, mul_zero]
  rw [hp] at h4
  have h5 := deriv_zero_of_dR p h4
  have h6 : p = C (p.coeff 0) := eq_C_of_derivative_eq_zero h5
  have e0 := h0 (TrivSqZeroExt.inr 1)
  have e1 := h1 (TrivSqZeroExt.inr 1)
  have hp' : H (TrivSqZeroExt.inr 1) = C (algebraMap ℚ E (p.coeff 0)) * C yE := by
    rw [hp]
    nth_rewrite 1 [h6]
    rw [Polynomial.map_C]
  have ev : ∀ τ : ℚ, evR τ (H (TrivSqZeroExt.inr 1)) = TrivSqZeroExt.inr (p.coeff 0) := by
    intro τ
    rw [hp', ← C_mul, evR, eval₂_C]
    have : phiE yE = DualNumber.eps := phiE_yE
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, this, AlgHom.commutes]
    rw [← Algebra.smul_def, DualNumber.inr_eq_smul_eps]
  have a0 := (ev 0).symm.trans e0
  have a1 := (ev 1).symm.trans e1
  rw [fc_apply] at a0 a1
  have b0 := congrArg TrivSqZeroExt.snd a0
  have b1 := congrArg TrivSqZeroExt.snd a1
  simp at b0 b1
  linarith
