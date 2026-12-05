import OMAStatements.S_arxiv_2301_08681

open CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_08681.main := by
  intro Λ _ S hS h1 h3 hz13 hz31 hns
  have : Mono S.f := hS.mono_f
  have : Epi S.g := hS.epi_g
  refine ⟨?_, ?_⟩
  · intro hZ
    apply h3.1
    rw [IsZero.iff_id_eq_zero]
    apply (cancel_epi S.g).1
    rw [comp_zero, Category.comp_id]
    exact hZ.eq_of_src _ _
  intro h
  have e1 : (S.f ≫ h) ≫ S.g = 0 := by
    have := hz13 (S.f ≫ h ≫ S.g); simpa using this
  set a := hS.exact.lift (S.f ≫ h) e1 with ha
  have haf : a ≫ S.f = S.f ≫ h := hS.exact.lift_f _ _
  have e2 : S.f ≫ (h ≫ S.g) = 0 := by
    have := hz13 (S.f ≫ h ≫ S.g); simpa using this
  set b := hS.exact.desc (h ≫ S.g) e2 with hb
  have hgb : S.g ≫ b = h ≫ S.g := hS.exact.g_desc _ _
  rcases h1.2 a with ha0 | hai <;> rcases h3.2 b with hb0 | hbi
  · -- both zero
    left
    have hf0 : S.f ≫ h = 0 := by rw [← haf, ha0, zero_comp]
    set s := hS.exact.desc h hf0
    have hs : S.g ≫ s = h := hS.exact.g_desc _ _
    have hsg : s ≫ S.g = 0 := by
      apply (cancel_epi S.g).1
      rw [← Category.assoc, hs, ← hgb, hb0]
    set t := hS.exact.lift s hsg
    have ht : t ≫ S.f = s := hS.exact.lift_f _ _
    rw [← hs, ← ht, hz31 t, zero_comp, comp_zero]
  · -- a zero, b iso
    exfalso
    have hf0 : S.f ≫ h = 0 := by rw [← haf, ha0, zero_comp]
    set s := hS.exact.desc h hf0
    have hs : S.g ≫ s = h := hS.exact.g_desc _ _
    have hsg : s ≫ S.g = b := by
      apply (cancel_epi S.g).1
      rw [← Category.assoc, hs, hgb]
    exact hns ⟨inv b ≫ s, by rw [Category.assoc, hsg, IsIso.inv_hom_id]⟩
  · -- a iso, b zero
    exfalso
    have hg0 : h ≫ S.g = 0 := by rw [← hgb, hb0, comp_zero]
    set r := hS.exact.lift h hg0
    have hr : r ≫ S.f = h := hS.exact.lift_f _ _
    have hfr : S.f ≫ r = a := by
      apply (cancel_mono S.f).1
      rw [Category.assoc, hr, haf]
    let sp := ShortComplex.Splitting.ofExactOfRetraction S hS.exact (r ≫ inv a)
      (by rw [← Category.assoc, hfr, IsIso.hom_inv_id]) inferInstance
    exact hns ⟨sp.s, sp.s_g⟩
  · right
    have : Mono h := by
      apply Preadditive.mono_of_cancel_zero
      intro Z x hx
      have hxg : x ≫ S.g = 0 := by
        apply (cancel_mono b).1
        rw [Category.assoc, hgb, ← Category.assoc, hx, zero_comp, zero_comp]
      set y := hS.exact.lift x hxg
      have hy : y ≫ S.f = x := hS.exact.lift_f _ _
      have hya : y ≫ a = 0 := by
        apply (cancel_mono S.f).1
        rw [Category.assoc, haf, ← Category.assoc, hy, hx, zero_comp]
      have : y = 0 := by
        apply (cancel_mono a).1
        rw [hya, zero_comp]
      rw [← hy, this, zero_comp]
    have : Epi h := by
      apply Preadditive.epi_of_cancel_zero
      intro Z x hx
      have hfx : S.f ≫ x = 0 := by
        apply (cancel_epi a).1
        rw [← Category.assoc, haf, Category.assoc, hx, comp_zero, comp_zero]
      set y := hS.exact.desc x hfx
      have hy : S.g ≫ y = x := hS.exact.g_desc _ _
      have hby : b ≫ y = 0 := by
        apply (cancel_epi S.g).1
        rw [← Category.assoc, hgb, Category.assoc, hy, hx, comp_zero]
      have : y = 0 := by
        apply (cancel_epi b).1
        rw [hby, comp_zero]
      rw [← hy, this, comp_zero]
    exact isIso_of_mono_of_epi h
