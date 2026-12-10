import OMAStatements.S_mo_483720

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_483720.main := by
  intro E _ _ _ H _hdense hsym hnonneg _hrange B hB K _ u hu
  have hq : ∀ z : H.domain, ‖(z : E)‖ ^ 2 ≤ (inner ℂ (z : E) ((z : E) + H z)).re := by
    intro z
    have e : (inner ℂ (z : E) (z : E)).re = ‖(z : E)‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [inner_add_right, Complex.add_re, e]
    have := hnonneg z
    linarith
  let T : K →ₗ[ℂ] K := (K.orthogonalProjectionOnto : E →L[ℂ] K).toLinearMap ∘ₗ
    (B : E →ₗ[ℂ] E) ∘ₗ K.subtype
  have hT : ∀ y : K, ((T y : K) : E) = K.starProjection (B (y : E)) := by
    intro y
    rw [Submodule.starProjection_apply]
    rfl
  have hPK : ∀ y ∈ K, K.starProjection y = y := fun y hy => Submodule.starProjection_eq_self_iff.mpr hy
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    obtain ⟨hv, hvy⟩ := hB (y : E)
    have h0 : K.starProjection (B (y : E)) = 0 := by
      rw [← hT, hy]; rfl
    have h1 : inner ℂ (y : E) (B (y : E)) = 0 := by
      have := Submodule.inner_starProjection_left_eq_right K (y : E) (B (y : E))
      rw [hPK (y : E) y.2, h0] at this
      simpa using this
    have h2 : inner ℂ ((B (y : E)) + H ⟨B (y : E), hv⟩) (B (y : E)) = 0 := by
      rw [hvy]; exact h1
    have h4 : (inner ℂ ((B (y : E)) + H ⟨B (y : E), hv⟩) (B (y : E))).re =
        (inner ℂ (B (y : E)) ((B (y : E)) + H ⟨B (y : E), hv⟩)).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    have h5 : (inner ℂ (B (y : E)) ((B (y : E)) + H ⟨B (y : E), hv⟩)).re = 0 := by
      rw [← h4, h2]; rfl
    have h3 := hq ⟨B (y : E), hv⟩
    simp only at h3
    have h7 : B (y : E) = 0 := by
      have : ‖B (y : E)‖ = 0 := by nlinarith [norm_nonneg (B (y : E))]
      exact norm_eq_zero.mp this
    have h8 : (y : E) = 0 := by
      rw [← hvy]
      have hz : (⟨B (y : E), hv⟩ : H.domain) = 0 := Subtype.ext h7
      rw [hz, h7]
      simp
    exact Subtype.ext h8
  have hsurj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨y, hy⟩ := hsurj ⟨u, hu⟩
  have hyu : K.starProjection (B (y : E)) = u := by
    rw [← hT, hy]
  obtain ⟨hv, hvy⟩ := hB (y : E)
  have hyP : K.starProjection (y : E) = y := hPK (y : E) y.2
  have hr : inner ℂ u (y : E) = inner ℂ (B (y : E)) (y : E) := by
    have := Submodule.inner_starProjection_left_eq_right K (B (y : E)) (y : E)
    rw [hyu, hyP] at this
    exact this
  refine ⟨(y : E), y.2, ?_, hyu, ⟨⟨B (y : E), hv⟩, hyu, ?_⟩, ?_⟩
  · intro y' hy' h
    have : T ⟨y', hy'⟩ = T y := by
      apply Subtype.ext
      rw [hT, hT]
      exact h.trans hyu.symm
    have := hinj this
    exact congrArg Subtype.val this
  · show (inner ℂ (B (y : E)) ((B (y : E)) + H ⟨B (y : E), hv⟩)).re = _
    rw [hvy, hr]
  · intro x hx
    have hxy : inner ℂ (x : E) (y : E) = inner ℂ u (y : E) := by
      have := Submodule.inner_starProjection_left_eq_right K (x : E) (y : E)
      rw [hx, hyP] at this
      exact this.symm
    have e1 : inner ℂ (x : E) ((B (y : E)) + H ⟨B (y : E), hv⟩) = inner ℂ u (y : E) := by
      rw [hvy]; exact hxy
    have e2 : inner ℂ (B (y : E)) ((x : E) + H x) = inner ℂ (y : E) (x : E) := by
      have := hsym ⟨B (y : E), hv⟩ x
      simp only at this
      calc inner ℂ (B (y : E)) ((x : E) + H x)
          = inner ℂ (B (y : E) + H ⟨B (y : E), hv⟩) (x : E) := by
            rw [inner_add_left, inner_add_right, this]
        _ = inner ℂ (y : E) (x : E) := by rw [hvy]
    have e3 : (inner ℂ (y : E) (x : E)).re = (inner ℂ (x : E) (y : E)).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    have e4 : inner ℂ (B (y : E)) ((B (y : E)) + H ⟨B (y : E), hv⟩) = inner ℂ u (y : E) := by
      rw [hvy, hr]
    have hd2 : 0 ≤ (inner ℂ ((x : E) - B (y : E)) (((x : E) - B (y : E)) +
        (H x - H ⟨B (y : E), hv⟩))).re := by
      have hd := hq (x - ⟨B (y : E), hv⟩)
      have := sq_nonneg ‖(x : E) - B (y : E)‖
      have h5 : ((x - ⟨B (y : E), hv⟩ : H.domain) : E) = (x : E) - B (y : E) := rfl
      have h5' : (H (x - ⟨B (y : E), hv⟩) : E) = H x - H ⟨B (y : E), hv⟩ := H.toFun.map_sub _ _
      rw [h5, h5'] at hd
      linarith
    have h6 : ((x : E) - B (y : E)) + (H x - H ⟨B (y : E), hv⟩) =
        ((x : E) + H x) - ((B (y : E)) + H ⟨B (y : E), hv⟩) := by abel
    rw [h6, inner_sub_left, inner_sub_right, inner_sub_right, e1, e2, e4] at hd2
    simp only [Complex.sub_re] at hd2
    have e5 := congrArg Complex.re hxy
    linarith
