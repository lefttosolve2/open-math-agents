import OMAStatements.S_mo_452511

open CategoryTheory MonoidalCategory OMA.S_mo_452511

theorem OMA.solution : type_of% @OMA.S_mo_452511.main := by
  intro V M _ _ _ _ _ A H D
  let E : Ops H :=
    { i := fun x => (D.un (𝟙_ V) x x).symm (D.l x).hom
      c := fun x y z =>
        (D.un (h H y z ⊗ h H x y) x z).symm
          ((D.a (h H y z) (h H x y) x).inv ≫ (L A (h H y z)).map (ev D x y) ≫ ev D y z) }
  have hNice : Nice D E := by
    refine ⟨fun x => (D.un (𝟙_ V) x x).apply_symm_apply _, fun x y z => ?_⟩
    dsimp [E]
    rw [(D.un (h H y z ⊗ h H x y) x z).apply_symm_apply, Iso.hom_inv_id_assoc]
  have hmate : ∀ {u v : V} {x y z : M} (p : u ⟶ h H y z) (q : v ⟶ h H x y),
      (D.a u v x).hom ≫ D.un _ _ _ ((p ⊗ₘ q) ≫ E.c x y z) =
        (L A u).map (D.un _ _ _ q) ≫ D.un _ _ _ p := by
    intro u v x y z p q
    have hpar_p : D.un u y z p = T A p y ≫ ev D y z := by
      simpa [ev] using D.par p (𝟙 (h H y z))
    have hpar_q : D.un v x y q = T A q x ≫ ev D x y := by
      simpa [ev] using D.par q (𝟙 (h H x y))
    have hTcomp : T A (p ⊗ₘ q) x = T A (p ▷ v) x ≫ T A (h H y z ◁ q) x := by
      rw [MonoidalCategory.tensorHom_def]
      simp [T]
    rw [D.par, hTcomp, ← Category.assoc, ← Category.assoc (D.a u v x).hom, D.a_nat_u,
      Category.assoc, Category.assoc, ← Category.assoc (D.a (h H y z) v x).hom, D.a_nat_v,
      Category.assoc, hNice.2, ← Category.assoc ((L A (h H y z)).map (T A q x)),
      ← Functor.map_comp, ← hpar_q]
    have hnat := (A.map p).naturality (D.un v x y q)
    dsimp [L, T] at hnat ⊢
    rw [← Category.assoc, ← hnat, Category.assoc, ← hpar_p]
  have hLaws : Laws E := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      apply (D.un (𝟙_ V ⊗ h H x y) x y).injective
      rw [← cancel_epi (D.a (𝟙_ V) (h H x y) x).hom]
      have h1 : E.i y ▷ h H x y = E.i y ⊗ₘ 𝟙 (h H x y) := (tensorHom_id (E.i y) (h H x y)).symm
      rw [h1, hmate, hNice.1, D.l_nat]
      have hpar : D.un (𝟙_ V ⊗ h H x y) x y (λ_ (h H x y)).hom =
          T A (λ_ (h H x y)).hom x ≫ ev D x y := by
        simpa [ev] using D.par (λ_ (h H x y)).hom (𝟙 (h H x y))
      rw [hpar, ← Category.assoc, D.tl]
    · intro x y
      apply (D.un (h H x y ⊗ 𝟙_ V) x y).injective
      rw [← cancel_epi (D.a (h H x y) (𝟙_ V) x).hom]
      have h1 : h H x y ◁ E.i x = 𝟙 (h H x y) ⊗ₘ E.i x := (id_tensorHom (h H x y) (E.i x)).symm
      rw [h1, hmate, hNice.1]
      have hpar : D.un (h H x y ⊗ 𝟙_ V) x y (ρ_ (h H x y)).hom =
          T A (ρ_ (h H x y)).hom x ≫ ev D x y := by
        simpa [ev] using D.par (ρ_ (h H x y)).hom (𝟙 (h H x y))
      rw [hpar, ← Category.assoc, D.tr]
    · intro x y z t
      apply (D.un ((h H z t ⊗ h H y z) ⊗ h H x y) x t).injective
      rw [← cancel_epi (D.a (h H z t ⊗ h H y z) (h H x y) x).hom]
      rw [← cancel_epi (D.a (h H z t) (h H y z) ((L A (h H x y)).obj x)).hom]
      have hL : E.c y z t ▷ h H x y = E.c y z t ⊗ₘ 𝟙 (h H x y) :=
        (tensorHom_id (E.c y z t) (h H x y)).symm
      have hR : h H z t ◁ E.c x y z = 𝟙 (h H z t) ⊗ₘ E.c x y z :=
        (id_tensorHom (h H z t) (E.c x y z)).symm
      rw [hL, hmate, ← Category.assoc, D.a_nat_x, Category.assoc, hNice.2]
      rw [hR, D.par]
      have hpent := congrArg
        (· ≫ D.un (h H z t ⊗ h H y z ⊗ h H x y) x t ((𝟙 (h H z t) ⊗ₘ E.c x y z) ≫ E.c x z t))
        (D.pent (h H z t) (h H y z) (h H x y) x)
      simp only [Category.assoc] at hpent ⊢
      rw [hpent, hmate, ← Category.assoc ((L A (h H z t)).map (D.a (h H y z) (h H x y) x).hom),
        ← Functor.map_comp, hNice.2, Functor.map_comp, Category.assoc]
  refine ⟨E, ⟨hNice, hLaws, hmate⟩, ?_⟩
  rintro E' ⟨hNice', _, _⟩
  cases E'
  dsimp [E]
  congr 1
  · funext x
    apply (D.un (𝟙_ V) x x).injective
    rw [hNice'.1, (D.un (𝟙_ V) x x).apply_symm_apply]
  · funext x y z
    apply (D.un (h H y z ⊗ h H x y) x z).injective
    rw [← cancel_epi (D.a (h H y z) (h H x y) x).hom, hNice'.2,
      (D.un (h H y z ⊗ h H x y) x z).apply_symm_apply, Iso.hom_inv_id_assoc]
