import OMAStatements.S_mo_391557

open CategoryTheory CategoryTheory.Limits

/-- Proof of Evans' cancellation theorem in a preadditive category with binary biproducts:
if `End X` has stable range one, then `X ⊞ Y ≅ X ⊞ Z` implies `Y ≅ Z`. -/
theorem OMA.solution : type_of% @OMA.S_mo_391557.main := by
  rintro C _ _ _ X hsr Y Z ⟨e⟩
  let a : X ⟶ X := biprod.inl ≫ e.hom ≫ biprod.fst
  let p : X ⟶ X := biprod.inl ≫ e.inv ≫ biprod.fst
  let d : X ⟶ Z := biprod.inl ≫ e.hom ≫ biprod.snd
  let r : Z ⟶ X := biprod.inr ≫ e.inv ≫ biprod.fst
  have hap : a ≫ p + d ≫ r = 𝟙 X := by
    calc
      a ≫ p + d ≫ r
        = biprod.inl ≫ e.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫
            e.inv ≫ biprod.fst := by
          simp only [a, p, d, r, Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
      _ = biprod.inl ≫ e.hom ≫ 𝟙 (X ⊞ Z) ≫ e.inv ≫ biprod.fst := by
          rw [biprod.total]
      _ = 𝟙 X := by
          simp
  obtain ⟨q, hq_iso⟩ := hsr a p (d ≫ r) hap
  let s : X ⊞ Z ⟶ X ⊞ Z := biprod.snd ≫ r ≫ q ≫ biprod.inl
  have hss : s ≫ s = 0 := by
    simp only [s, Category.assoc]
    calc
      biprod.snd ≫ r ≫ q ≫ biprod.inl ≫ biprod.snd ≫ r ≫ q ≫ biprod.inl
        = biprod.snd ≫ r ≫ q ≫ (biprod.inl ≫ biprod.snd) ≫ r ≫ q ≫ biprod.inl := by
          simp only [Category.assoc]
      _ = 0 := by simp
  let α : X ⊞ Z ≅ X ⊞ Z :=
    { hom := 𝟙 (X ⊞ Z) + s
      inv := 𝟙 (X ⊞ Z) - s
      hom_inv_id := by
        simp only [Preadditive.comp_sub, Preadditive.add_comp, Category.id_comp, Category.comp_id,
          hss]
        abel
      inv_hom_id := by
        simp only [Preadditive.comp_add, Preadditive.sub_comp, Category.id_comp, Category.comp_id,
          hss]
        abel }
  let e' : X ⊞ Y ≅ X ⊞ Z := e.trans α
  let u : X ⟶ X := biprod.inl ≫ e'.hom ≫ biprod.fst
  have hu_eq : u = a + (d ≫ r) ≫ q := by
    simp only [u, e', Iso.trans_hom, α, s, a, d, Preadditive.comp_add, Preadditive.add_comp,
      Category.assoc, Category.comp_id, biprod.inl_fst]
  have hu_iso : IsIso u := hu_eq ▸ hq_iso
  let c' : Y ⟶ X := biprod.inr ≫ e'.hom ≫ biprod.fst
  let d' : X ⟶ Z := biprod.inl ≫ e'.hom ≫ biprod.snd
  let f' : Y ⟶ Z := biprod.inr ≫ e'.hom ≫ biprod.snd
  let r' : Z ⟶ X := biprod.inr ≫ e'.inv ≫ biprod.fst
  let s' : X ⟶ Y := biprod.inl ≫ e'.inv ≫ biprod.snd
  let g' : Z ⟶ Y := biprod.inr ≫ e'.inv ≫ biprod.snd
  have h12 : u ≫ s' + d' ≫ g' = 0 := by
    calc
      u ≫ s' + d' ≫ g'
        = biprod.inl ≫ e'.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫
            e'.inv ≫ biprod.snd := by
          simp only [u, s', d', g', Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
      _ = biprod.inl ≫ e'.hom ≫ 𝟙 (X ⊞ Z) ≫ e'.inv ≫ biprod.snd := by
          rw [biprod.total]
      _ = 0 := by simp
  have h22L : c' ≫ s' + f' ≫ g' = 𝟙 Y := by
    calc
      c' ≫ s' + f' ≫ g'
        = biprod.inr ≫ e'.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫
            e'.inv ≫ biprod.snd := by
          simp only [c', s', f', g', Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
      _ = biprod.inr ≫ e'.hom ≫ 𝟙 (X ⊞ Z) ≫ e'.inv ≫ biprod.snd := by
          rw [biprod.total]
      _ = 𝟙 Y := by simp
  have h21 : r' ≫ u + g' ≫ c' = 0 := by
    calc
      r' ≫ u + g' ≫ c'
        = biprod.inr ≫ e'.inv ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫
            e'.hom ≫ biprod.fst := by
          simp only [r', u, g', c', Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
      _ = biprod.inr ≫ e'.inv ≫ 𝟙 (X ⊞ Y) ≫ e'.hom ≫ biprod.fst := by
          rw [biprod.total]
      _ = 0 := by simp
  have h22R : r' ≫ d' + g' ≫ f' = 𝟙 Z := by
    calc
      r' ≫ d' + g' ≫ f'
        = biprod.inr ≫ e'.inv ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫
            e'.hom ≫ biprod.snd := by
          simp only [r', d', g', f', Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
      _ = biprod.inr ≫ e'.inv ≫ 𝟙 (X ⊞ Y) ≫ e'.hom ≫ biprod.snd := by
          rw [biprod.total]
      _ = 𝟙 Z := by simp
  have hs' : s' = -(inv u ≫ d' ≫ g') := by
    have hmul : inv u ≫ (u ≫ s' + d' ≫ g') = 0 := by simp [h12]
    rw [Preadditive.comp_add, ← Category.assoc (inv u) u s', IsIso.inv_hom_id,
      Category.id_comp] at hmul
    exact eq_neg_of_add_eq_zero_left hmul
  have hr' : r' = -(g' ≫ c' ≫ inv u) := by
    have hmul : (r' ≫ u + g' ≫ c') ≫ inv u = 0 := by simp [h21]
    rw [Preadditive.add_comp, Category.assoc r' u (inv u), IsIso.hom_inv_id,
      Category.comp_id, Category.assoc g' c' (inv u)] at hmul
    exact eq_neg_of_add_eq_zero_left hmul
  refine ⟨{ hom := f' - c' ≫ inv u ≫ d', inv := g', hom_inv_id := ?_, inv_hom_id := ?_ }⟩
  · calc
      (f' - c' ≫ inv u ≫ d') ≫ g'
        = f' ≫ g' + c' ≫ (-(inv u ≫ d' ≫ g')) := by
          rw [Preadditive.sub_comp, sub_eq_add_neg, Category.assoc c' (inv u ≫ d') g',
            Category.assoc (inv u) d' g', ← Preadditive.comp_neg c' (inv u ≫ d' ≫ g')]
      _ = c' ≫ s' + f' ≫ g' := by rw [← hs', add_comm]
      _ = 𝟙 Y := h22L
  · calc
      g' ≫ (f' - c' ≫ inv u ≫ d')
        = g' ≫ f' + (-(g' ≫ c' ≫ inv u)) ≫ d' := by
          rw [Preadditive.comp_sub, sub_eq_add_neg, ← Category.assoc g' c' (inv u ≫ d'),
            ← Category.assoc (g' ≫ c') (inv u) d', Category.assoc g' c' (inv u),
            ← Preadditive.neg_comp (g' ≫ c' ≫ inv u) d']
      _ = r' ≫ d' + g' ≫ f' := by rw [← hr', add_comm]
      _ = 𝟙 Z := h22R
