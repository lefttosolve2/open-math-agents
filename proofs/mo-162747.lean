import OMAStatements.S_mo_162747

lemma mo162747_span_two_ne_top :
    Ideal.span {(2 : (⊥ : Subring ℝ))} ≠ ⊤ := by
  rw [Ne, Ideal.span_singleton_eq_top]
  rintro ⟨u, hu⟩
  obtain ⟨n, hn⟩ := Subring.mem_bot.mp u.inv.2
  have h1 : ((u.val * u.inv : (⊥ : Subring ℝ)) : ℝ) = 1 := by
    rw [u.val_inv]; rfl
  rw [hu] at h1
  have e : ((2 : (⊥ : Subring ℝ)) : ℝ) = 2 := rfl
  rw [Subring.coe_mul, e] at h1
  have h2 : (2 : ℝ) * (n : ℝ) = 1 := by
    rw [hn]; exact h1
  have h3 : (2 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

theorem OMA.solution : type_of% @OMA.S_mo_162747.main := by
  obtain ⟨V, -, hV⟩ :=
    Ideal.image_subset_nonunits_valuationSubring _ mo162747_span_two_ne_top
  have h2 : (2 : ℝ) ∈ V.nonunits :=
    hV ⟨2, Ideal.subset_span rfl, rfl⟩
  rw [ValuationSubring.mem_nonunits_iff_or] at h2
  have h2' : (2 : ℝ)⁻¹ ∉ V := h2.resolve_left two_ne_zero
  refine ⟨V.toSubring, ?_, ?_⟩
  · intro htop
    apply h2'
    show (2 : ℝ)⁻¹ ∈ V.toSubring
    rw [htop]
    exact Subring.mem_top _
  · exact (inferInstance : IsFractionRing V ℝ)
