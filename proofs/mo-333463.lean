import OMAStatements.S_mo_333463

open scoped BigOperators
open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace OMA.S_mo_333463

private lemma end_unit_comm {C : Type*} [Category C] [MonoidalCategory C]
    (f g : End (𝟙_ C)) : f * g = g * f := by
  have h1 : (λ_ (𝟙_ C)).hom ≫ f ≫ g = (f ▷ 𝟙_ C) ≫ (𝟙_ C ◁ g) ≫ (λ_ (𝟙_ C)).hom := by
    calc (λ_ (𝟙_ C)).hom ≫ f ≫ g
        = ((ρ_ (𝟙_ C)).hom ≫ f) ≫ g := by rw [← unitors_equal, Category.assoc]
      _ = ((f ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom) ≫ g := by rw [rightUnitor_naturality]
      _ = (f ▷ 𝟙_ C) ≫ ((λ_ (𝟙_ C)).hom ≫ g) := by rw [Category.assoc, ← unitors_equal]
      _ = (f ▷ 𝟙_ C) ≫ ((𝟙_ C ◁ g) ≫ (λ_ (𝟙_ C)).hom) := by rw [leftUnitor_naturality]
  have h2 : (λ_ (𝟙_ C)).hom ≫ g ≫ f = (f ▷ 𝟙_ C) ≫ (𝟙_ C ◁ g) ≫ (λ_ (𝟙_ C)).hom := by
    calc (λ_ (𝟙_ C)).hom ≫ g ≫ f
        = ((λ_ (𝟙_ C)).hom ≫ g) ≫ f := by rw [Category.assoc]
      _ = ((𝟙_ C ◁ g) ≫ (λ_ (𝟙_ C)).hom) ≫ f := by rw [leftUnitor_naturality]
      _ = (𝟙_ C ◁ g) ≫ ((ρ_ (𝟙_ C)).hom ≫ f) := by rw [Category.assoc, unitors_equal]
      _ = (𝟙_ C ◁ g) ≫ ((f ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom) := by rw [rightUnitor_naturality]
      _ = ((𝟙_ C ◁ g) ≫ (f ▷ 𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom := by rw [Category.assoc, ← unitors_equal]
      _ = ((f ▷ 𝟙_ C) ≫ (𝟙_ C ◁ g)) ≫ (λ_ (𝟙_ C)).hom := by rw [whisker_exchange]
      _ = (f ▷ 𝟙_ C) ≫ (𝟙_ C ◁ g) ≫ (λ_ (𝟙_ C)).hom := by rw [Category.assoc]
  exact (cancel_epi (λ_ (𝟙_ C)).hom).mp (h2.trans h1.symm)

private noncomputable def divisionRingEndSimple {C : Type*} [Category C] [Abelian C]
    (X : C) [Simple X] : DivisionRing (End X) := by
  classical
  have h10 : (1 : End X) ≠ 0 := by
    intro h
    have hz : IsZero X := (Limits.IsZero.iff_id_eq_zero X).mpr h
    exact Simple.not_isZero X hz
  have hinv : ∀ f : End X, f ≠ 0 → ∃ g : End X, g * f = 1 ∧ f * g = 1 := by
    intro f hf
    haveI : IsIso f := isIso_of_hom_simple hf
    exact ⟨inv f, IsIso.hom_inv_id f, IsIso.inv_hom_id f⟩
  exact
    { (inferInstance : Ring (End X)) with
      exists_pair_ne := ⟨1, 0, h10⟩
      inv := fun f => if h : f = 0 then 0 else Classical.choose (hinv f h)
      mul_inv_cancel := fun f hf => by
        change f * (if h : f = 0 then 0 else Classical.choose (hinv f h)) = 1
        rw [dif_neg hf]
        exact (Classical.choose_spec (hinv f hf)).2
      inv_zero := by
        change (if h : (0 : End X) = 0 then (0 : End X) else _) = 0
        rw [dif_pos rfl]
      nnqsmul := _
      nnqsmul_def := fun _ _ => rfl
      qsmul := _
      qsmul_def := fun _ _ => rfl }

private lemma isSemisimpleRing_of_ringEquiv {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) [IsSemisimpleRing S] : IsSemisimpleRing R := by
  have hcomp : ComplementedLattice (Submodule S S) := inferInstance
  have hcompR : ComplementedLattice (Submodule R R) := ⟨fun I => by
    let I' : Submodule S S :=
      { carrier := e '' (I : Set R)
        add_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨a + b, I.add_mem ha hb, map_add e a b⟩
        zero_mem' := ⟨0, I.zero_mem, map_zero e⟩
        smul_mem' := by
          rintro s _ ⟨a, ha, rfl⟩
          exact ⟨e.symm s * a, I.smul_mem (e.symm s) ha, by simp [map_mul]⟩ }
    obtain ⟨J', hJ'⟩ := hcomp.exists_isCompl I'
    let J : Submodule R R :=
      { carrier := e.symm '' (J' : Set S)
        add_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨a + b, J'.add_mem ha hb, map_add e.symm a b⟩
        zero_mem' := ⟨0, J'.zero_mem, map_zero e.symm⟩
        smul_mem' := by
          rintro r _ ⟨a, ha, rfl⟩
          exact ⟨e r * a, J'.smul_mem (e r) ha, by simp [map_mul]⟩ }
    refine ⟨J, ?_, ?_⟩
    · rw [Submodule.disjoint_def]
      rintro x hxI ⟨y, hyJ', rfl⟩
      have hyI' : y ∈ I' := ⟨e.symm y, hxI, e.apply_symm_apply y⟩
      have hy0 : y = 0 := Submodule.disjoint_def.mp hJ'.1 y hyI' hyJ'
      rw [hy0, map_zero]
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro x
      have hex : e x ∈ I' ⊔ J' := by
        have htop := codisjoint_iff.mp hJ'.2
        rw [htop]
        trivial
      rw [Submodule.mem_sup] at hex
      rcases hex with ⟨u, ⟨a, haI, rfl⟩, v, hvJ', huv⟩
      rw [Submodule.mem_sup]
      refine ⟨a, haI, e.symm v, ⟨v, hvJ', rfl⟩, ?_⟩
      apply e.injective
      rw [map_add, e.apply_symm_apply, huv]⟩
  exact ⟨⟩

private lemma solution_proof :
    ∀ (K : Type*) [Field K] (C : Type*) [Category C] [Abelian C]
      [Linear K C] [MonoidalCategory C] [Module.Finite K (End (𝟙_ C))]
      (n : ℕ) (S : Fin n → C) [HasBiproduct S] [∀ i, Simple (S i)],
      (𝟙_ C ≅ ⨁ S) →
      (∀ f g : End (𝟙_ C), f * g = g * f) ∧ IsSemisimpleRing (End (𝟙_ C)) := by
  intro K _ C _ _ _ _ _ n S _ _ e
  have hcomm : ∀ f g : End (𝟙_ C), f * g = g * f := end_unit_comm
  refine ⟨hcomm, ?_⟩
  -- Ring isomorphism `End (𝟙_ C) ≃+* End (⨁ S)`
  let eEnd : End (𝟙_ C) ≃+* End (⨁ S) :=
    { toFun := fun f => e.inv ≫ f ≫ e.hom
      invFun := fun g => e.hom ≫ g ≫ e.inv
      left_inv := fun f => by simp
      right_inv := fun g => by simp
      map_mul' := fun f g => by
        change e.inv ≫ (g ≫ f) ≫ e.hom = (e.inv ≫ g ≫ e.hom) ≫ (e.inv ≫ f ≫ e.hom)
        simp
      map_add' := fun f g => by
        change e.inv ≫ (f + g) ≫ e.hom = e.inv ≫ f ≫ e.hom + e.inv ≫ g ≫ e.hom
        rw [Preadditive.add_comp, Preadditive.comp_add] }
  have hcommB : ∀ a b : End (⨁ S), a ≫ b = b ≫ a := by
    intro a b
    have h := congrArg eEnd (hcomm (eEnd.symm b) (eEnd.symm a))
    simpa [eEnd] using h
  -- Cross morphisms `S i ⟶ S j` vanish for `i ≠ j`
  have hcross : ∀ (i j : Fin n), i ≠ j → ∀ h : S i ⟶ S j, h = 0 := by
    intro i j hij h
    let a : End (⨁ S) := biproduct.π S i ≫ h ≫ biproduct.ι S j
    let b : End (⨁ S) := biproduct.π S i ≫ biproduct.ι S i
    have hba : b ≫ a = a := by
      dsimp only [a, b]
      rw [Category.assoc, ← Category.assoc (biproduct.ι S i), biproduct.ι_π_self, Category.id_comp]
    have hab : a ≫ b = 0 := by
      dsimp only [a, b]
      rw [Category.assoc, Category.assoc, ← Category.assoc (biproduct.ι S j),
        biproduct.ι_π_ne S hij.symm, Limits.zero_comp, Limits.comp_zero, Limits.comp_zero]
    have ha0 : a = 0 := by rw [← hba, hcommB b a, hab]
    calc h = 𝟙 (S i) ≫ h ≫ 𝟙 (S j) := by simp
      _ = (biproduct.ι S i ≫ biproduct.π S i) ≫ h ≫ (biproduct.ι S j ≫ biproduct.π S j) := by
            rw [biproduct.ι_π_self, biproduct.ι_π_self]
      _ = biproduct.ι S i ≫ a ≫ biproduct.π S j := by simp only [a, Category.assoc]
      _ = 0 := by rw [ha0, Limits.zero_comp, Limits.comp_zero]
  -- Ring isomorphism `End (⨁ S) ≃+* Π i : Fin n, End (S i)`
  let eProd : End (⨁ S) ≃+* (∀ i : Fin n, End (S i)) :=
    { toFun := fun f i => biproduct.ι S i ≫ f ≫ biproduct.π S i
      invFun := fun g => biproduct.map g
      left_inv := fun f => by
        apply biproduct.hom_ext'
        intro i
        apply biproduct.hom_ext
        intro j
        by_cases hij : i = j
        · subst hij
          simp
        · have hR : biproduct.ι S i ≫ f ≫ biproduct.π S j = 0 := hcross i j hij _
          have hL : biproduct.ι S i ≫ biproduct.map (fun k => biproduct.ι S k ≫ f ≫ biproduct.π S k) ≫
              biproduct.π S j = 0 := by
            rw [← Category.assoc, biproduct.ι_map, Category.assoc, biproduct.ι_π_ne S hij,
              Limits.comp_zero]
          dsimp only
          rw [Category.assoc, Category.assoc, hL, hR]
      right_inv := fun g => by
        funext i
        simp
      map_mul' := fun f g => by
        funext i
        change biproduct.ι S i ≫ (g ≫ f) ≫ biproduct.π S i =
          (biproduct.ι S i ≫ g ≫ biproduct.π S i) ≫ (biproduct.ι S i ≫ f ≫ biproduct.π S i)
        have htot : (∑ j : Fin n, biproduct.π S j ≫ biproduct.ι S j) = 𝟙 (⨁ S) :=
          biproduct.total
        calc biproduct.ι S i ≫ (g ≫ f) ≫ biproduct.π S i
            = biproduct.ι S i ≫ g ≫ 𝟙 (⨁ S) ≫ f ≫ biproduct.π S i := by simp
          _ = biproduct.ι S i ≫ g ≫ (∑ j : Fin n, biproduct.π S j ≫ biproduct.ι S j) ≫
                f ≫ biproduct.π S i := by rw [htot]
          _ = ∑ j : Fin n, (biproduct.ι S i ≫ g ≫ biproduct.π S j) ≫
                (biproduct.ι S j ≫ f ≫ biproduct.π S i) := by
                simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
          _ = (biproduct.ι S i ≫ g ≫ biproduct.π S i) ≫
                (biproduct.ι S i ≫ f ≫ biproduct.π S i) := by
                rw [Finset.sum_eq_single i]
                · intro j _ hji
                  rw [hcross i j hji.symm (biproduct.ι S i ≫ g ≫ biproduct.π S j), Limits.zero_comp]
                · intro h; exact absurd (Finset.mem_univ i) h
      map_add' := fun f g => by
        funext i
        change biproduct.ι S i ≫ (f + g) ≫ biproduct.π S i =
          biproduct.ι S i ≫ f ≫ biproduct.π S i + biproduct.ι S i ≫ g ≫ biproduct.π S i
        rw [Preadditive.add_comp, Preadditive.comp_add] }
  letI : ∀ i : Fin n, DivisionRing (End (S i)) := fun i => divisionRingEndSimple (S i)
  have hPiSS : IsSemisimpleRing (∀ i : Fin n, End (S i)) := by
    classical
    have hcompPi : ComplementedLattice (Submodule (∀ i : Fin n, End (S i)) (∀ i : Fin n, End (S i))) :=
      ⟨fun I => by
        let P : Fin n → Prop := fun i => ∃ f ∈ I, f i ≠ 0
        let J : Submodule (∀ i : Fin n, End (S i)) (∀ i : Fin n, End (S i)) :=
          { carrier := {x | ∀ i, P i → x i = 0}
            add_mem' := fun {x y} hx hy i hi => by simp [hx i hi, hy i hi]
            zero_mem' := fun i _ => rfl
            smul_mem' := fun r {x} hx i hi => by
              change r i * x i = 0
              rw [hx i hi, mul_zero] }
        refine ⟨J, ?_, ?_⟩
        · rw [Submodule.disjoint_def]
          intro x hxI hxJ
          funext i
          by_contra hne
          exact hne (hxJ i ⟨x, hxI, hne⟩)
        · rw [codisjoint_iff, Submodule.eq_top_iff']
          intro x
          let xI : ∀ i : Fin n, End (S i) := fun i => if P i then x i else 0
          let xJ : ∀ i : Fin n, End (S i) := fun i => if P i then 0 else x i
          have hxI_mem : xI ∈ I := by
            have hsum : xI = ∑ i : Fin n, Pi.single i (xI i) := by
              funext j
              simp [Finset.sum_apply, Pi.single_apply]
            rw [hsum]
            refine Submodule.sum_mem I fun i _ => ?_
            by_cases hPi : P i
            · rcases hPi with ⟨f, hfI, hfi⟩
              haveI : IsIso (f i) := isIso_of_hom_simple hfi
              let finv : End (S i) := inv (f i)
              have hmul : (Pi.single (M := fun k : Fin n => End (S k)) i (x i * finv)) • f =
                  Pi.single (M := fun k : Fin n => End (S k)) i (xI i) := by
                funext j
                by_cases hji : j = i
                · subst hji
                  change (Pi.single (M := fun k : Fin n => End (S k)) j (x j * finv)) j * f j =
                    (Pi.single (M := fun k : Fin n => End (S k)) j (xI j)) j
                  rw [Pi.single_eq_same, Pi.single_eq_same, mul_assoc]
                  have hff : finv * f j = 1 := IsIso.hom_inv_id (f j)
                  rw [hff, mul_one]
                  have hPj : P j := ⟨f, hfI, hfi⟩
                  simp [xI, hPj]
                · change (Pi.single (M := fun k : Fin n => End (S k)) i (x i * finv)) j * f j =
                    (Pi.single (M := fun k : Fin n => End (S k)) i (xI i)) j
                  simp [Pi.single_eq_of_ne hji]
              rw [← hmul]
              exact I.smul_mem _ hfI
            · have h0 : xI i = 0 := if_neg hPi
              rw [h0, Pi.single_zero]
              exact I.zero_mem
          have hxJ_mem : xJ ∈ J := fun i hi => if_pos hi
          have hdecomp : xI + xJ = x := by
            funext i
            by_cases hPi : P i <;> simp [xI, xJ, hPi]
          rw [Submodule.mem_sup]
          exact ⟨xI, hxI_mem, xJ, hxJ_mem, hdecomp⟩⟩
    exact ⟨⟩
  haveI : IsSemisimpleRing (∀ i : Fin n, End (S i)) := hPiSS
  exact isSemisimpleRing_of_ringEquiv (eEnd.trans eProd)

end OMA.S_mo_333463

theorem OMA.solution : type_of% @OMA.S_mo_333463.main :=
  OMA.S_mo_333463.solution_proof
