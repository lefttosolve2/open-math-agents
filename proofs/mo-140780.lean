import OMAStatements.S_mo_140780

open OMA.S_mo_140780

namespace OMA.H140780

lemma cat_apply0 (v : Fin 3 → ℝ) : cat v 0 = v 2 := by simp [cat]
lemma cat_apply1 (v : Fin 3 → ℝ) : cat v 1 = -2 * v 0 * (v 1 + v 2) := by simp [cat]
lemma cat_apply2 (v : Fin 3 → ℝ) : cat v 2 = -(v 0 ^ 2 + 3 * v 1 ^ 2 + 2 * v 1 * v 2) := by simp [cat]

lemma cat_diff (p : Fin 3 → ℝ) : DifferentiableAt ℝ cat p := by
  rw [differentiableAt_pi]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, cat_apply0]; fun_prop
  · simp only [Fin.mk_one, cat_apply1]; fun_prop
  · simp only [Fin.reduceFinMk, cat_apply2]; fun_prop

lemma fd0 (p v : Fin 3 → ℝ) : fderiv ℝ (fun v : Fin 3 → ℝ => v 2) p v = v 2 := by
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt (x := p)
  have h' : HasFDerivAt (fun v : Fin 3 → ℝ => v 2) _ p := h
  rw [h'.fderiv]
  simp

lemma fd1 (p v : Fin 3 → ℝ) :
    fderiv ℝ (fun v : Fin 3 → ℝ => -2 * v 0 * (v 1 + v 2)) p v =
      -2 * v 0 * (p 1 + p 2) + -2 * p 0 * (v 1 + v 2) := by
  have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt (x := p)
  have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt (x := p)
  have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt (x := p)
  have h := (((hasFDerivAt_const (-2 : ℝ) p).mul h0).mul (h1.add h2))
  have h' : HasFDerivAt (fun v : Fin 3 → ℝ => -2 * v 0 * (v 1 + v 2)) _ p := h
  rw [h'.fderiv]
  simp
  ring

lemma fd2 (p v : Fin 3 → ℝ) :
    fderiv ℝ (fun v : Fin 3 → ℝ => -(v 0 ^ 2 + 3 * v 1 ^ 2 + 2 * v 1 * v 2)) p v =
      -(2 * p 0 * v 0 + 6 * p 1 * v 1 + 2 * (v 1 * p 2 + p 1 * v 2)) := by
  have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt (x := p)
  have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt (x := p)
  have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt (x := p)
  have h := (((h0.pow 2).add ((h1.pow 2).const_mul 3)).add
    (((hasFDerivAt_const (2 : ℝ) p).mul h1).mul h2)).neg
  have h' : HasFDerivAt (fun v : Fin 3 → ℝ => -(v 0 ^ 2 + 3 * v 1 ^ 2 + 2 * v 1 * v 2)) _ p := h
  rw [h'.fderiv]
  simp
  ring

lemma fderiv_cat (p v : Fin 3 → ℝ) :
    fderiv ℝ cat p v = Matrix.mulVec !![0, 0, 1; -2 * (p 1 + p 2), -2 * p 0, -2 * p 0;
      -2 * p 0, -(6 * p 1 + 2 * p 2), -2 * p 1] v := by
  have e : cat = fun v i => (![fun v : Fin 3 → ℝ => v 2,
      fun v : Fin 3 → ℝ => -2 * v 0 * (v 1 + v 2),
      fun v : Fin 3 → ℝ => -(v 0 ^ 2 + 3 * v 1 ^ 2 + 2 * v 1 * v 2)] i) v := by
    funext v i; fin_cases i <;> simp [cat]
  have hd : ∀ i, DifferentiableAt ℝ (![fun v : Fin 3 → ℝ => v 2,
      fun v : Fin 3 → ℝ => -2 * v 0 * (v 1 + v 2),
      fun v : Fin 3 → ℝ => -(v 0 ^ 2 + 3 * v 1 ^ 2 + 2 * v 1 * v 2)] i) p := by
    intro i; fin_cases i <;> simp <;> fun_prop
  rw [e, fderiv_pi hd]
  ext i
  fin_cases i
  · simp only [ContinuousLinearMap.pi_apply]
    change fderiv ℝ (fun v : Fin 3 → ℝ => v 2) p v = _
    rw [fd0]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · simp only [ContinuousLinearMap.pi_apply]
    change fderiv ℝ (fun v : Fin 3 → ℝ => -2 * v 0 * (v 1 + v 2)) p v = _
    rw [fd1]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  · simp only [ContinuousLinearMap.pi_apply]
    change fderiv ℝ (fun v : Fin 3 → ℝ => -(v 0 ^ 2 + 3 * v 1 ^ 2 + 2 * v 1 * v 2)) p v = _
    rw [fd2]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring

noncomputable def M (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 1; -2 * (p 1 + p 2), -2 * p 0, -2 * p 0; -2 * p 0, -(6 * p 1 + 2 * p 2), -2 * p 1]

lemma ker_eq (p : Fin 3 → ℝ) :
    LinearMap.ker (fderiv ℝ cat p : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) =
      LinearMap.ker (Matrix.mulVecLin (M p)) := by
  ext v
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Matrix.mulVecLin_apply]
  rw [fderiv_cat]
  rfl

noncomputable def W : Submodule ℝ (Fin 3 → ℝ) :=
  LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)

lemma finrank_W : Module.finrank ℝ W = 2 := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)
  have hr : LinearMap.range (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro r
    exact ⟨Pi.single 2 r, by simp⟩
  rw [hr, finrank_top] at h
  simp at h
  unfold W
  omega

lemma ker_le_W (p : Fin 3 → ℝ) : LinearMap.ker (Matrix.mulVecLin (M p)) ≤ W := by
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
  have := congrFun hv 0
  simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at this
  simpa [W] using this

lemma ker_lt_top (p : Fin 3 → ℝ) : LinearMap.ker (Matrix.mulVecLin (M p)) ≠ ⊤ := by
  intro h
  have : Pi.single 2 (1 : ℝ) ∈ LinearMap.ker (Matrix.mulVecLin (M p)) := by rw [h]; trivial
  have h2 := ker_le_W p this
  simp [W] at h2

lemma det_M (p : Fin 3 → ℝ) :
    (M p).det = 4 * ((p 1 + p 2) * (3 * p 1 + p 2) - p 0 ^ 2) := by
  simp [M, Matrix.det_fin_three]
  ring

end OMA.H140780

open OMA.H140780 in
theorem OMA.solution : type_of% @OMA.S_mo_140780.main := by
  intro p
  unfold kerDim
  rw [ker_eq]
  have hle : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (M p))) ≤ 2 := by
    have := Submodule.finrank_lt (ker_lt_top p)
    simp at this
    omega
  refine ⟨hle, ⟨?_, ?_⟩, ?_⟩
  · intro h
    have hEq : LinearMap.ker (Matrix.mulVecLin (M p)) = W :=
      Submodule.eq_of_le_of_finrank_eq (ker_le_W p) (by rw [h, finrank_W])
    have h0 : Pi.single 0 (1 : ℝ) ∈ LinearMap.ker (Matrix.mulVecLin (M p)) := by
      rw [hEq]; simp [W]
    have h1 : Pi.single 1 (1 : ℝ) ∈ LinearMap.ker (Matrix.mulVecLin (M p)) := by
      rw [hEq]; simp [W]
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h0 h1
    have a1 := congrFun h0 1
    have a2 := congrFun h0 2
    have b1 := congrFun h1 1
    have b2 := congrFun h1 2
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at a1 a2 b1 b2
    ext i
    fin_cases i
    · simp; linarith
    · simp; linarith
    · simp; linarith
  · intro h
    subst h
    have hEq : LinearMap.ker (Matrix.mulVecLin (M 0)) = W := by
      apply le_antisymm (ker_le_W 0)
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      have : v 2 = 0 := by simpa [W] using hv
      ext i
      fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, this]
    rw [hEq, finrank_W]
  · rw [Submodule.one_le_finrank_iff, Submodule.ne_bot_iff]
    constructor
    · rintro ⟨v, hv, hne⟩
      have hdet : (M p).det = 0 := by
        rw [Matrix.exists_mulVec_eq_zero_iff.symm]
        exact ⟨v, hne, by simpa [LinearMap.mem_ker] using hv⟩
      rw [det_M] at hdet
      nlinarith
    · intro h
      have hdet : (M p).det = 0 := by rw [det_M]; nlinarith
      obtain ⟨v, hne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      exact ⟨v, by simpa [LinearMap.mem_ker] using hv, hne⟩
