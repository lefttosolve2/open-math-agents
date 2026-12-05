import OMAStatements.S_mo_431846

theorem OMA.solution : type_of% @OMA.S_mo_431846.main := by
  intro G _ θ _
  have hmem : ∀ x : G, x ∈ OMA.S_mo_431846.fixedSubgroup θ ↔ θ x = x := fun x => Iff.rfl
  have key : ∀ g h k k' : G, θ k = k → θ k' = k' →
      g * k * θ ((g * k)⁻¹ * (h * k')) = g * θ (g⁻¹ * h) * k' := by
    intro g h k k' hk hk'
    simp only [mul_inv_rev, map_mul, map_inv, hk, hk', mul_assoc, mul_inv_cancel_left]
  let op : G ⧸ OMA.S_mo_431846.fixedSubgroup θ → G ⧸ OMA.S_mo_431846.fixedSubgroup θ →
      G ⧸ OMA.S_mo_431846.fixedSubgroup θ := fun x y =>
    Quotient.liftOn₂' x y
      (fun g h => ((g * θ (g⁻¹ * h) : G) : G ⧸ OMA.S_mo_431846.fixedSubgroup θ))
      (by
        intro a₁ b₁ a₂ b₂ h1 h2
        rw [QuotientGroup.leftRel_apply] at h1 h2
        rw [hmem] at h1 h2
        have ea : a₂ = a₁ * (a₁⁻¹ * a₂) := by group
        have eb : b₂ = b₁ * (b₁⁻¹ * b₂) := by group
        show ((a₁ * θ (a₁⁻¹ * b₁) : G) : G ⧸ OMA.S_mo_431846.fixedSubgroup θ) =
          ((a₂ * θ (a₂⁻¹ * b₂) : G) : G ⧸ OMA.S_mo_431846.fixedSubgroup θ)
        rw [ea, eb, key a₁ b₁ _ _ h1 h2, QuotientGroup.eq, hmem]
        have : (a₁ * θ (a₁⁻¹ * b₁))⁻¹ * (a₁ * θ (a₁⁻¹ * b₁) * (b₁⁻¹ * b₂)) = b₁⁻¹ * b₂ := by
          group
        rw [this, h2])
  have hop : ∀ g h : G, op (g : G ⧸ OMA.S_mo_431846.fixedSubgroup θ)
      (h : G ⧸ OMA.S_mo_431846.fixedSubgroup θ) =
      ((g * θ (g⁻¹ * h) : G) : G ⧸ OMA.S_mo_431846.fixedSubgroup θ) := fun g h => rfl
  refine ⟨op, hop, ?_, ?_, ?_, ?_⟩
  · intro x
    induction x using QuotientGroup.induction_on with
    | H g =>
      rw [hop]
      simp
  · intro x
    induction x using QuotientGroup.induction_on with
    | H g =>
      constructor
      · intro y y'
        induction y using QuotientGroup.induction_on with
        | H h =>
          induction y' using QuotientGroup.induction_on with
          | H h' =>
            rw [hop, hop, QuotientGroup.eq, QuotientGroup.eq, hmem, hmem]
            intro hh
            have e : (g * θ (g⁻¹ * h))⁻¹ * (g * θ (g⁻¹ * h')) = θ (h⁻¹ * h') := by
              simp only [map_mul, map_inv, mul_inv_rev, inv_inv]
              group
            rw [e] at hh
            exact θ.injective hh
      · intro w
        induction w using QuotientGroup.induction_on with
        | H w =>
          refine ⟨((g * θ.symm (g⁻¹ * w) : G) : G ⧸ OMA.S_mo_431846.fixedSubgroup θ), ?_⟩
          rw [hop]
          congr 1
          simp only [inv_mul_cancel_left, MulEquiv.apply_symm_apply, mul_inv_cancel_left]
  · intro x y z
    induction x using QuotientGroup.induction_on with
    | H g =>
      induction y using QuotientGroup.induction_on with
      | H h =>
        induction z using QuotientGroup.induction_on with
        | H k =>
          rw [hop, hop, hop, hop, hop]
          congr 1
          simp only [map_mul, map_inv, mul_inv_rev, inv_inv]
          group
  · intro hinv x y
    induction x using QuotientGroup.induction_on with
    | H g =>
      induction y using QuotientGroup.induction_on with
      | H h =>
        rw [hop, hop]
        congr 1
        simp only [map_mul, map_inv, hinv]
        group
