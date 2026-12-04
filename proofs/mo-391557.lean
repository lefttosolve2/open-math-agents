import OMAStatements.S_mo_391557

namespace OMA.P_mo_391557

open OMA.S_mo_391557 CategoryTheory CategoryTheory.Limits

theorem solution : type_of% @OMA.S_mo_391557.main := by
  intro C _ _ _ X hsr Y Z ⟨e⟩
  -- Matrix entries of e.hom : X ⊞ Y ⟶ X ⊞ Z and e.inv : X ⊞ Z ⟶ X ⊞ Y
  let a : X ⟶ X := biprod.inl ≫ e.hom ≫ biprod.fst
  let b₁ : X ⟶ Z := biprod.inl ≫ e.hom ≫ biprod.snd
  let p : X ⟶ X := biprod.inl ≫ e.inv ≫ biprod.fst
  let r : Z ⟶ X := biprod.inr ≫ e.inv ≫ biprod.fst
  have hident : a ≫ p + b₁ ≫ r = 𝟙 X := by
    have h1 : biprod.inl ≫ (e.hom ≫ e.inv) ≫ biprod.fst = 𝟙 X := by
      rw [e.hom_inv_id, Category.id_comp, biprod.inl_fst]
    calc a ≫ p + b₁ ≫ r
        = biprod.inl ≫ e.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ e.inv ≫ biprod.fst := by
          simp only [a, b₁, p, r, Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
      _ = biprod.inl ≫ (e.hom ≫ e.inv) ≫ biprod.fst := by
          rw [biprod.total, Category.id_comp, Category.assoc]
      _ = 𝟙 X := h1
  obtain ⟨q, hu⟩ := hsr a p (b₁ ≫ r) hident
  -- Elementary automorphism E : X ⊞ Z ≅ X ⊞ Z given by [[1, 0], [r ≫ q, 1]]
  let E_hom : X ⊞ Z ⟶ X ⊞ Z :=
    biprod.desc biprod.inl ((r ≫ q) ≫ biprod.inl + biprod.inr)
  let E_inv : X ⊞ Z ⟶ X ⊞ Z :=
    biprod.desc biprod.inl ((-(r ≫ q)) ≫ biprod.inl + biprod.inr)
  have hE1 : E_hom ≫ E_inv = 𝟙 (X ⊞ Z) := by
    apply biprod.hom_ext'
    · simp [E_hom, E_inv]
    · simp [E_hom, E_inv]
  have hE2 : E_inv ≫ E_hom = 𝟙 (X ⊞ Z) := by
    apply biprod.hom_ext'
    · simp [E_hom, E_inv]
    · simp [E_hom, E_inv]
  let E : X ⊞ Z ≅ X ⊞ Z := ⟨E_hom, E_inv, hE1, hE2⟩
  let f : X ⊞ Y ≅ X ⊞ Z := e ≪≫ E
  -- The (X, X)-entry of f.hom is a + b₁ ≫ r ≫ q, which is an isomorphism!
  let u : X ⟶ X := biprod.inl ≫ f.hom ≫ biprod.fst
  let b' : X ⟶ Z := biprod.inl ≫ f.hom ≫ biprod.snd
  let c' : Y ⟶ X := biprod.inr ≫ f.hom ≫ biprod.fst
  let d' : Y ⟶ Z := biprod.inr ≫ f.hom ≫ biprod.snd
  let r' : Z ⟶ X := biprod.inr ≫ f.inv ≫ biprod.fst
  let s' : X ⟶ Y := biprod.inl ≫ f.inv ≫ biprod.snd
  let t' : Z ⟶ Y := biprod.inr ≫ f.inv ≫ biprod.snd
  have hu_eq : u = a + (b₁ ≫ r) ≫ q := by
    have hE_fst : E_hom ≫ biprod.fst = biprod.fst + biprod.snd ≫ r ≫ q := by
      apply biprod.hom_ext' <;> simp [E_hom]
    calc u = biprod.inl ≫ e.hom ≫ (E_hom ≫ biprod.fst) := by simp [u, f, E, Category.assoc]
      _ = biprod.inl ≫ e.hom ≫ (biprod.fst + biprod.snd ≫ r ≫ q) := by rw [hE_fst]
      _ = a + (b₁ ≫ r) ≫ q := by simp [a, b₁, Category.assoc]
  let _ : IsIso u := hu_eq ▸ hu
  -- Schur complement: φ = d' - c' ≫ inv u ≫ b' and ψ = t' are mutual inverses!
  have h_us : u ≫ s' + b' ≫ t' = 0 := by
    have h1 : biprod.inl ≫ (f.hom ≫ f.inv) ≫ biprod.snd = 0 := by
      rw [f.hom_inv_id, Category.id_comp, biprod.inl_snd]
    calc u ≫ s' + b' ≫ t'
        = biprod.inl ≫ f.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ f.inv ≫ biprod.snd := by
          simp only [u, b', s', t', Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
      _ = biprod.inl ≫ (f.hom ≫ f.inv) ≫ biprod.snd := by
          rw [biprod.total, Category.id_comp, Category.assoc]
      _ = 0 := h1
  have h_cd : c' ≫ s' + d' ≫ t' = 𝟙 Y := by
    have h1 : biprod.inr ≫ (f.hom ≫ f.inv) ≫ biprod.snd = 𝟙 Y := by
      rw [f.hom_inv_id, Category.id_comp, biprod.inr_snd]
    calc c' ≫ s' + d' ≫ t'
        = biprod.inr ≫ f.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ f.inv ≫ biprod.snd := by
          simp only [c', d', s', t', Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
      _ = biprod.inr ≫ (f.hom ≫ f.inv) ≫ biprod.snd := by
          rw [biprod.total, Category.id_comp, Category.assoc]
      _ = 𝟙 Y := h1
  have h_ru : r' ≫ u + t' ≫ c' = 0 := by
    have h1 : biprod.inr ≫ (f.inv ≫ f.hom) ≫ biprod.fst = 0 := by
      rw [f.inv_hom_id, Category.id_comp, biprod.inr_fst]
    calc r' ≫ u + t' ≫ c'
        = biprod.inr ≫ f.inv ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ f.hom ≫ biprod.fst := by
          simp only [r', t', u, c', Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
      _ = biprod.inr ≫ (f.inv ≫ f.hom) ≫ biprod.fst := by
          rw [biprod.total, Category.id_comp, Category.assoc]
      _ = 0 := h1
  have h_rb : r' ≫ b' + t' ≫ d' = 𝟙 Z := by
    have h1 : biprod.inr ≫ (f.inv ≫ f.hom) ≫ biprod.snd = 𝟙 Z := by
      rw [f.inv_hom_id, Category.id_comp, biprod.inr_snd]
    calc r' ≫ b' + t' ≫ d'
        = biprod.inr ≫ f.inv ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ f.hom ≫ biprod.snd := by
          simp only [r', t', b', d', Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
      _ = biprod.inr ≫ (f.inv ≫ f.hom) ≫ biprod.snd := by
          rw [biprod.total, Category.id_comp, Category.assoc]
      _ = 𝟙 Z := h1
  have hs'_eq : s' = -(inv u ≫ b' ≫ t') := by
    have h1 : inv u ≫ (u ≫ s' + b' ≫ t') = 0 := by rw [h_us, Limits.comp_zero]
    rw [Preadditive.comp_add, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hr'_eq : r' = -(t' ≫ c' ≫ inv u) := by
    have h1 : (r' ≫ u + t' ≫ c') ≫ inv u = 0 := by rw [h_ru, Limits.zero_comp]
    rw [Preadditive.add_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.assoc] at h1
    exact eq_neg_of_add_eq_zero_left h1
  let φ : Y ⟶ Z := d' - c' ≫ inv u ≫ b'
  refine ⟨⟨φ, t', ?_, ?_⟩⟩
  · dsimp only [φ]
    rw [Preadditive.sub_comp, sub_eq_add_neg]
    have hsub : -((c' ≫ inv u ≫ b') ≫ t') = c' ≫ s' := by
      rw [hs'_eq, Preadditive.comp_neg]
      simp only [Category.assoc]
    rw [hsub, add_comm, h_cd]
  · dsimp only [φ]
    rw [Preadditive.comp_sub, sub_eq_add_neg]
    have hsub : -(t' ≫ c' ≫ inv u ≫ b') = r' ≫ b' := by
      rw [hr'_eq, Preadditive.neg_comp]
      simp only [Category.assoc]
    rw [hsub, add_comm, h_rb]

end OMA.P_mo_391557

theorem OMA.solution : type_of% @OMA.S_mo_391557.main :=
  OMA.P_mo_391557.solution
