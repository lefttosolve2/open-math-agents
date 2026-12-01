import OMAStatements.S_mo_45772


theorem OMA.solution : type_of% @OMA.S_mo_45772.main := by
  intro G H instG instH fintG fintH simpleG simpleH hG hH
  have htrivGH : ∀ f : G →* H, f = 1 := by
    intro f
    have hK : f.ker = ⊥ ∨ f.ker = ⊤ :=
      IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker f.normal_ker
    rcases hK with hbot | htop
    · exfalso
      have hinj : Function.Injective f := by
        intro x y hxy
        have hmem : x * y⁻¹ ∈ f.ker := by
          rw [MonoidHom.mem_ker]
          simp [hxy]
        have hx : x * y⁻¹ = 1 := by
          have : x * y⁻¹ ∈ (⊥ : Subgroup G) := by simpa [hbot] using hmem
          simpa using this
        calc
          x = x * y⁻¹ * y := by simp [mul_assoc]
          _ = 1 * y := by rw [hx]
          _ = y := by simp
      have hinj_restrict : Function.Injective f.rangeRestrict := by
        intro x y hxy
        apply hinj
        exact congrArg Subtype.val hxy
      have hbij : Function.Bijective f.rangeRestrict :=
        ⟨hinj_restrict, f.rangeRestrict_surjective⟩
      let e : G ≃* f.range := MulEquiv.ofBijective f.rangeRestrict hbij
      exact hG ⟨f.range, ⟨e⟩⟩
    · ext x
      have hx : x ∈ f.ker := by
        rw [htop]
        exact Subgroup.mem_top x
      simpa [MonoidHom.mem_ker] using hx
  have htrivHG : ∀ f : H →* G, f = 1 := by
    intro f
    have hK : f.ker = ⊥ ∨ f.ker = ⊤ :=
      IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker f.normal_ker
    rcases hK with hbot | htop
    · exfalso
      have hinj : Function.Injective f := by
        intro x y hxy
        have hmem : x * y⁻¹ ∈ f.ker := by
          rw [MonoidHom.mem_ker]
          simp [hxy]
        have hx : x * y⁻¹ = 1 := by
          have : x * y⁻¹ ∈ (⊥ : Subgroup H) := by simpa [hbot] using hmem
          simpa using this
        calc
          x = x * y⁻¹ * y := by simp [mul_assoc]
          _ = 1 * y := by rw [hx]
          _ = y := by simp
      have hinj_restrict : Function.Injective f.rangeRestrict := by
        intro x y hxy
        apply hinj
        exact congrArg Subtype.val hxy
      have hbij : Function.Bijective f.rangeRestrict :=
        ⟨hinj_restrict, f.rangeRestrict_surjective⟩
      let e : H ≃* f.range := MulEquiv.ofBijective f.rangeRestrict hbij
      exact hH ⟨f.range, ⟨e⟩⟩
    · ext x
      have hx : x ∈ f.ker := by
        rw [htop]
        exact Subgroup.mem_top x
      simpa [MonoidHom.mem_ker] using hx
  have hGH : Nat.card (G →* H) = 1 :=
    Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun f g => by rw [htrivGH f, htrivGH g]⟩, ⟨1⟩⟩
  have hHG : Nat.card (H →* G) = 1 :=
    Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun f g => by rw [htrivHG f, htrivHG g]⟩, ⟨1⟩⟩
  calc
    Nat.card (G →* H) = 1 := hGH
    _ = Nat.card (H →* G) := hHG.symm
