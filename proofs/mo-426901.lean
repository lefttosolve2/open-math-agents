import OMAStatements.S_mo_426901

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_426901.main := by
  intro C _ _ A B X i j _ _ _ _ hP
  haveI : HasBinaryBiproduct A B := HasBinaryBiproduct.of_hasBinaryCoproduct A B
  have hid : 𝟙 (pullback i j) = 0 := hP.hom_ext _ _
  have hz : ∀ {T : C} (g : T ⟶ pullback i j), g = 0 := fun g => by
    rw [← Category.comp_id g, hid, Limits.comp_zero]
  apply Preadditive.mono_of_cancel_zero
  intro T h hh
  set k := h ≫ (biprod.isoCoprod A B).inv with hk
  have hh' : h = k ≫ (biprod.isoCoprod A B).hom := by
    rw [hk, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hdesc : (biprod.isoCoprod A B).hom ≫ coprod.desc i j = biprod.desc i j := by
    apply biprod.hom_ext'
    · simp only [biprod_isoCoprod_hom, biprod.inl_desc_assoc, biprod.inl_desc]
      exact coprod.inl_desc i j
    · simp only [biprod_isoCoprod_hom, biprod.inr_desc_assoc, biprod.inr_desc]
      exact coprod.inr_desc i j
  have hsum : (k ≫ biprod.fst) ≫ i + (k ≫ biprod.snd) ≫ j = 0 := by
    rw [hh', Category.assoc, hdesc, biprod.desc_eq] at hh
    simpa [Preadditive.comp_add, Category.assoc] using hh
  have w : (k ≫ biprod.fst) ≫ i = (-(k ≫ biprod.snd)) ≫ j := by
    rw [Preadditive.neg_comp]; exact eq_neg_of_add_eq_zero_left hsum
  have l0 := hz (pullback.lift _ _ w)
  have h1 : k ≫ biprod.fst = 0 := by
    have := pullback.lift_fst _ _ w
    rw [l0, zero_comp] at this; exact this.symm
  have h2 : k ≫ biprod.snd = 0 := by
    have := pullback.lift_snd _ _ w
    rw [l0, zero_comp] at this; exact neg_eq_zero.mp this.symm
  have hk0 : k = 0 := biprod.hom_ext _ _ (by rw [h1, zero_comp]) (by rw [h2, zero_comp])
  rw [hh', hk0, zero_comp]
