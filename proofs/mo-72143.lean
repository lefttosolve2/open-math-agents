import OMAStatements.S_mo_72143

open Matrix in
lemma OMA.mo72143_easy {ι : Type} [Fintype ι] [DecidableEq ι] (α : ℂ) (v u : ι → ℂ)
    (hv : v ≠ 0) (t : ℂ) (hu : u = t • v) (A B : Matrix ι ι ℂ)
    (hA : A *ᵥ u = v) (hB : B *ᵥ u = v)
    (hA' : IsUnit (A + α • (1 : Matrix ι ι ℂ)).det)
    (hB' : IsUnit (B + α • (1 : Matrix ι ι ℂ)).det) :
    (A + α • (1 : Matrix ι ι ℂ))⁻¹ *ᵥ v = (B + α • (1 : Matrix ι ι ℂ))⁻¹ *ᵥ v := by
  have ht : t ≠ 0 := by
    rintro rfl
    apply hv
    rw [← hA, hu]; simp
  have key : ∀ C : Matrix ι ι ℂ, C *ᵥ u = v → IsUnit (C + α • (1 : Matrix ι ι ℂ)).det →
      (C + α • (1 : Matrix ι ι ℂ))⁻¹ *ᵥ v = (t⁻¹ + α)⁻¹ • v := by
    intro C hC hC'
    have h1 : C *ᵥ v = t⁻¹ • v := by
      have : C *ᵥ (t • v) = v := by rw [← hu]; exact hC
      rw [Matrix.mulVec_smul] at this
      calc C *ᵥ v = t⁻¹ • (t • C *ᵥ v) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
        _ = t⁻¹ • v := by rw [this]
    have h2 : (C + α • (1 : Matrix ι ι ℂ)) *ᵥ v = (t⁻¹ + α) • v := by
      rw [Matrix.add_mulVec, h1, Matrix.smul_mulVec, Matrix.one_mulVec, add_smul]
    have hne : t⁻¹ + α ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at h2
      have hinj := (Matrix.mulVec_injective_iff_isUnit (A := C + α • (1 : Matrix ι ι ℂ))).mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr hC')
      exact hv (hinj (by rw [h2, Matrix.mulVec_zero]))
    have h3 : (C + α • (1 : Matrix ι ι ℂ)) *ᵥ ((t⁻¹ + α)⁻¹ • v) = v := by
      rw [Matrix.mulVec_smul, h2, smul_smul, inv_mul_cancel₀ hne, one_smul]
    have hinv : (C + α • (1 : Matrix ι ι ℂ))⁻¹ * (C + α • (1 : Matrix ι ι ℂ)) = 1 :=
      Matrix.nonsing_inv_mul _ hC'
    conv_lhs => rw [← h3]
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  rw [key A hA hA', key B hB hB']

open Matrix in
lemma OMA.mo72143_ex {ι : Type} [Fintype ι] [DecidableEq ι] (L : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) :
    ∃ M : Matrix ι ι ℂ, ∀ y, M *ᵥ y = L y :=
  ⟨LinearMap.toMatrix' L, fun y => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']⟩

open Matrix in
lemma OMA.mo72143_unit {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (h : ∀ y, M *ᵥ y = 0 → y = 0) : IsUnit M.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro a b hab
  have : M *ᵥ (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
  exact sub_eq_zero.mp (h _ this)

open Matrix in
lemma OMA.mo72143_hard {ι : Type} [Fintype ι] [DecidableEq ι] (α : ℂ) (hα : α ≠ 0)
    (v u : ι → ℂ) (hu0 : u ≠ 0) (φ ψ : (ι → ℂ) →ₗ[ℂ] ℂ)
    (hφv : φ v = 1) (hφu : φ u = 0) (hψv : ψ v = 0) (hψu : ψ u = 1)
    (H : ∀ A B : Matrix ι ι ℂ, IsUnit A.det → IsUnit B.det → A *ᵥ u = v → B *ᵥ u = v →
      IsUnit (A + α • (1 : Matrix ι ι ℂ)).det → IsUnit (B + α • (1 : Matrix ι ι ℂ)).det →
      (A + α • (1 : Matrix ι ι ℂ))⁻¹ *ᵥ v = (B + α • (1 : Matrix ι ι ℂ))⁻¹ *ᵥ v) : False := by
  have hL : ∀ μ : ℂ, ∃ M : Matrix ι ι ℂ, ∀ y, M *ᵥ y =
      α • y + ψ y • (v - α • u) + (φ y * μ) • u := by
    intro μ
    refine OMA.mo72143_ex
      { toFun := fun y => α • y + ψ y • (v - α • u) + (φ y * μ) • u
        map_add' := ?_
        map_smul' := ?_ }
    · intro x y
      simp only [map_add]
      module
    · intro c x
      simp only [map_smul, smul_eq_mul, RingHom.id_apply]
      module
  have hgood : ∀ μ : ℂ, μ ≠ 0 → μ ≠ 2 * α ^ 2 → ∃ M : Matrix ι ι ℂ,
      (∀ y, M *ᵥ y = α • y + ψ y • (v - α • u) + (φ y * μ) • u) ∧ M *ᵥ u = v ∧
      IsUnit M.det ∧ IsUnit (M + α • (1 : Matrix ι ι ℂ)).det := by
    intro μ h0 h2
    obtain ⟨M, hM⟩ := hL μ
    refine ⟨M, hM, ?_, ?_, ?_⟩
    · rw [hM]; simp [hφu, hψu]
    · apply OMA.mo72143_unit
      intro y hy
      rw [hM] at hy
      have e1 := congrArg φ hy
      have e2 := congrArg ψ hy
      simp [hφu, hφv, hψu, hψv] at e1 e2
      have hφ0 : φ y = 0 := by
        have : μ * φ y = 0 := by linear_combination e2
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h h0
        · exact h
      have hψ0 : ψ y = 0 := by rw [hφ0] at e1; simpa using e1
      rw [hφ0, hψ0] at hy
      simp at hy
      rcases hy with h | h
      · exact absurd h hα
      · exact h
    · apply OMA.mo72143_unit
      intro y hy
      rw [Matrix.add_mulVec, hM, Matrix.smul_mulVec, Matrix.one_mulVec] at hy
      have e1 := congrArg φ hy
      have e2 := congrArg ψ hy
      simp [hφu, hφv, hψu, hψv] at e1 e2
      have hφ0 : φ y = 0 := by
        have : (μ - 2 * α ^ 2) * φ y = 0 := by linear_combination e2 - α * e1
        rcases mul_eq_zero.mp this with h | h
        · exact absurd (sub_eq_zero.mp h) h2
        · exact h
      have hψ0 : ψ y = 0 := by rw [hφ0] at e1; simpa using e1
      rw [hφ0, hψ0] at hy
      have h4 : (α + α) • y = 0 := by rw [add_smul]; simpa using hy
      rcases smul_eq_zero.mp h4 with h | h
      · exact absurd (by linear_combination h : 2 * α = 0) (mul_ne_zero two_ne_zero hα)
      · exact h
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
  obtain ⟨A1, hA1, hA1u, hA1d, hA1d'⟩ := hgood (α ^ 2) hα2 (by
    intro h; apply hα2; linear_combination (-1 : ℂ) * h)
  obtain ⟨A2, hA2, hA2u, hA2d, hA2d'⟩ := hgood (3 * α ^ 2) (mul_ne_zero three_ne_zero hα2) (by
    intro h; apply hα2; linear_combination h)
  have hEq := H A1 A2 hA1d hA2d hA1u hA2u hA1d' hA2d'
  set x := (A1 + α • (1 : Matrix ι ι ℂ))⁻¹ *ᵥ v with hx
  have hx1 : (A1 + α • (1 : Matrix ι ι ℂ)) *ᵥ x = v := by
    rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA1d', Matrix.one_mulVec]
  have hx2 : (A2 + α • (1 : Matrix ι ι ℂ)) *ᵥ x = v := by
    rw [hEq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA2d', Matrix.one_mulVec]
  have hdiff : A1 *ᵥ x = A2 *ᵥ x := by
    have := hx1.trans hx2.symm
    rw [Matrix.add_mulVec, Matrix.add_mulVec] at this
    exact add_right_cancel this
  rw [hA1, hA2] at hdiff
  have hφx : φ x = 0 := by
    have h3 : ((φ x * α ^ 2) - (φ x * (3 * α ^ 2))) • u = 0 := by
      rw [sub_smul]
      have := add_left_cancel hdiff
      rw [this, sub_self]
    rcases smul_eq_zero.mp h3 with h | h
    · have : φ x * (-2 * α ^ 2) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · exact h'
      · exfalso; apply hα2; linear_combination (-1/2 : ℂ) * h'
    · exact absurd h hu0
  rw [Matrix.add_mulVec, hA1, Matrix.smul_mulVec, Matrix.one_mulVec] at hx1
  have e1 := congrArg φ hx1
  have e2 := congrArg ψ hx1
  simp [hφu, hφv, hψu, hψv, hφx] at e1 e2
  have hψx : ψ x = 1 := by linear_combination e1
  rw [hψx] at e2
  apply hα
  linear_combination e2

theorem OMA.solution : type_of% @OMA.S_mo_72143.main := by
  intro ι _ _ α hα v u hv
  constructor
  · intro H
    by_contra hno
    push_neg at hno
    have hu0 : u ≠ 0 := fun h => hno 0 (by rw [h, zero_smul])
    let f : (Fin 2 → ℂ) →ₗ[ℂ] (ι → ℂ) :=
      (LinearMap.proj (0 : Fin 2)).smulRight v + (LinearMap.proj (1 : Fin 2)).smulRight u
    have hf : ∀ c, f c = c 0 • v + c 1 • u := fun c => rfl
    have hinj : LinearMap.ker f = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro c hc
      rw [hf] at hc
      have h1 : c 1 = 0 := by
        by_contra h1
        apply hno (-(c 0 / c 1))
        have : u = (c 1)⁻¹ • (c 1 • u) := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
        rw [this, eq_neg_of_add_eq_zero_right hc, smul_neg, smul_smul]
        congr 1
        rw [neg_smul, div_eq_mul_inv, mul_comm]
      have h0 : c 0 = 0 := by
        rw [h1, zero_smul, add_zero] at hc
        rcases smul_eq_zero.mp hc with h | h
        · exact h
        · exact absurd h hv
      ext i
      fin_cases i <;> simp [h0, h1]
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f hinj
    have hgf : ∀ c, g (f c) = c := fun c => by
      have := congrArg (fun T => T c) hg
      simpa using this
    let φ : (ι → ℂ) →ₗ[ℂ] ℂ := (LinearMap.proj (0 : Fin 2)) ∘ₗ g
    let ψ : (ι → ℂ) →ₗ[ℂ] ℂ := (LinearMap.proj (1 : Fin 2)) ∘ₗ g
    have hv' : v = f (Pi.single 0 1) := by simp [hf]
    have hu' : u = f (Pi.single 1 1) := by simp [hf]
    refine OMA.mo72143_hard α hα v u hu0 φ ψ ?_ ?_ ?_ ?_ H
    · show g v 0 = 1
      rw [hv', hgf]; simp
    · show g u 0 = 0
      rw [hu', hgf]; simp
    · show g v 1 = 0
      rw [hv', hgf]; simp
    · show g u 1 = 1
      rw [hu', hgf]; simp
  · rintro ⟨t, hu⟩ A B _ _ hA hB hA' hB'
    exact OMA.mo72143_easy α v u hv t hu A B hA hB hA' hB'
