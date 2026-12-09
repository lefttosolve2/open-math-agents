import OMAStatements.S_mo_401903

/-
Crux. For every algebraically closed field k : Type w and every C : Type u
with Category.{v} C, MonoidalCategory C, RigidCategory C, Abelian C,
Linear k C, MonoidalPreadditive C and MonoidalLinear k C, assume
IsFusion (k := k) (C := C).
For every X : C with Simple X and every a b : X ≅ (doubleDual C).obj X,
if traceToDoubleDual a.hom = traceFromDoubleDual a.inv and
traceToDoubleDual b.hom = traceFromDoubleDual b.inv, then
a.hom ≫ (doubleDual C).map a.hom = b.hom ≫ (doubleDual C).map b.hom.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open OMA.S_mo_401903

universe u v w

section

variable {k : Type w} [Field k]
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C] [Linear k C]

private theorem section_to_simple (hF : IsFusion (k := k) (C := C))
    {T U : C} [Simple U] (q : T ⟶ U) (hq : q ≠ 0) :
    ∃ s : U ⟶ T, s ≫ q = 𝟙 U := by
  classical
  let : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  obtain ⟨_, _, _, n, S, hS, hdecomp⟩ := hF
  obtain ⟨m, σ, ⟨e⟩⟩ := hdecomp T
  -- Some restriction to a simple summand is nonzero and hence an isomorphism.
  have hn : ∃ i : Fin m, biproduct.ι (S ∘ σ) i ≫ e.inv ≫ q ≠ 0 := by
    by_contra! h
    have hz : e.inv ≫ q = 0 := by
      apply biproduct.hom_ext'
      intro i
      simpa only [comp_zero] using h i
    exact hq (by simpa using congrArg (e.hom ≫ ·) hz)
  obtain ⟨i, hi⟩ := hn
  let : Simple ((S ∘ σ) i) := (hS (σ i)).1
  let f := biproduct.ι (S ∘ σ) i ≫ e.inv ≫ q
  let : IsIso f := isIso_of_hom_simple hi
  refine ⟨inv f ≫ biproduct.ι (S ∘ σ) i ≫ e.inv, ?_⟩
  simpa only [Category.assoc] using IsIso.inv_hom_id f

variable [IsAlgClosed k] [RigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

private theorem coevaluation_spans {X : C} [Simple X] [FiniteDimensional k (X ⟶ X)]
    (s : 𝟙_ C ⟶ X ⊗ dual X) :
    ∃ c : k, s = c • (@ExactPairing.coevaluation C _ _ X (dual X) (dualPair X)) := by
  let : ExactPairing X (dual X) := dualPair X
  -- The tensor adjunction identifies these maps with endomorphisms of X.
  let e := tensorRightHomEquiv (𝟙_ C) X (dual X) X
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k ((λ_ X).inv ≫ e.symm s)
  refine ⟨c, e.symm.injective ?_⟩
  have hs : e.symm s = c • (λ_ X).hom := by
    simpa using (congrArg ((λ_ X).hom ≫ ·) hc).symm
  have he : e.symm (ExactPairing.coevaluation X (dual X)) = (λ_ X).hom := by
    simpa only [id_whiskerRight, Category.comp_id] using
      tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight (Y' := dual X) (𝟙 X)
  have hm : e.symm (c • ExactPairing.coevaluation X (dual X)) =
      c • e.symm (ExactPairing.coevaluation X (dual X)) := by
    simp [e, tensorRightHomEquiv]
  rw [hm, he, hs]

private theorem trace_iso_ne_zero (hF : IsFusion (k := k) (C := C)) {X : C} [Simple X]
    (b : X ≅ (doubleDual C).obj X) : traceToDoubleDual b.hom ≠ 0 := by
  let : Simple (𝟙_ C) := hF.1
  let : FiniteDimensional k (X ⟶ X) := hF.2.2.1 X X
  let f : X ⟶ dual (dual X) := b.hom
  let ev : X ⊗ dual X ⟶ 𝟙_ C :=
    (f ▷ dual X) ≫ @ExactPairing.evaluation C _ _ (dual X) (dual (dual X)) (dualPair (dual X))
  have hev : ev ≠ 0 := by
    let : HasRightDual (dual X) := RightRigidCategory.rightDual (dual X)
    let : ExactPairing (dual X) (dual (dual X)) := dualPair (dual X)
    let e := tensorRightHomEquiv X (dual X) (dual (dual X)) (𝟙_ C)
    have he : e ev = f ≫ (λ_ (dual (dual X))).inv :=
      tensorRightHomEquiv_whiskerRight_comp_evaluation (X := dual X) f
    intro hz
    have hn : f ≫ (λ_ (dual (dual X))).inv = 0 := by
      rw [← he, hz]
      simp [e, tensorRightHomEquiv]
    have hf : f = 0 := (cancel_mono (λ_ (dual (dual X))).inv).mp
      (hn.trans zero_comp.symm)
    have hzero : b.hom = 0 := hf
    exact id_nonzero X (by simpa [hzero] using b.hom_inv_id.symm)
  obtain ⟨s, hs⟩ := section_to_simple hF ev hev
  obtain ⟨c, hc⟩ := coevaluation_spans (k := k) s
  rw [hc, Linear.smul_comp] at hs
  intro ht
  change (@ExactPairing.coevaluation C _ _ X (dual X) (dualPair X)) ≫ ev = 0 at ht
  rw [ht, smul_zero] at hs
  exact hF.2.1 hs.symm

private theorem square_of_balanced (hF : IsFusion (k := k) (C := C))
    (X : C) (hX : Simple X) (a b : X ≅ (doubleDual C).obj X)
    (ha : traceToDoubleDual a.hom = traceFromDoubleDual a.inv)
    (hb : traceToDoubleDual b.hom = traceFromDoubleDual b.inv) :
    a.hom ≫ (doubleDual C).map a.hom = b.hom ≫ (doubleDual C).map b.hom := by
  let : Simple X := hX
  let : FiniteDimensional k (X ⟶ X) := hF.2.2.1 X X
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (a.hom ≫ b.inv)
  have hh : a.hom = c • b.hom := by
    simpa using (congrArg (· ≫ b.hom) hc).symm
  have hcn : c ≠ 0 := by
    intro hz
    have he : a.hom = 0 := by simp [hh, hz]
    apply id_nonzero X
    simpa [he] using a.hom_inv_id.symm
  have hi : a.inv = c⁻¹ • b.inv := by
    apply (cancel_epi a.hom).mp
    conv_rhs => rw [hh]
    simp [← mul_smul, inv_mul_cancel₀ hcn]
  have traceTo_smul (r : k) (f : X ⟶ dual (dual X)) :
      traceToDoubleDual (r • f) = r • traceToDoubleDual f := by
    let η := @ExactPairing.coevaluation C _ _ X (dual X) (dualPair X)
    let ε := @ExactPairing.evaluation C _ _ (dual X) (dual (dual X)) (dualPair (dual X))
    change η ≫ ((r • f) ▷ dual X) ≫ ε = r • (η ≫ (f ▷ dual X) ≫ ε)
    rw [MonoidalLinear.smul_whiskerRight r f (dual X), Linear.smul_comp, Linear.comp_smul]
  have traceFrom_smul (r : k) (f : dual (dual X) ⟶ X) :
      traceFromDoubleDual (r • f) = r • traceFromDoubleDual f := by
    let η := @ExactPairing.coevaluation C _ _ (dual X) (dual (dual X)) (dualPair (dual X))
    let ε := @ExactPairing.evaluation C _ _ X (dual X) (dualPair X)
    change η ≫ (dual X ◁ (r • f)) ≫ ε = r • (η ≫ (dual X ◁ f) ≫ ε)
    rw [MonoidalLinear.whiskerLeft_smul (dual X) r f, Linear.smul_comp, Linear.comp_smul]
  have ht : c • traceToDoubleDual b.hom = c⁻¹ • traceToDoubleDual b.hom := by
    calc
      _ = traceToDoubleDual a.hom := by
        rw [hh]
        exact (traceTo_smul c b.hom).symm
      _ = traceFromDoubleDual a.inv := ha
      _ = _ := by
        rw [hi, hb]
        exact traceFrom_smul c⁻¹ b.inv
  have hcc : c = c⁻¹ := smul_left_injective k (trace_iso_ne_zero hF b) ht
  have hc2 : c * c = 1 := calc
    c * c = c * c⁻¹ := congrArg (c * ·) hcc
    _ = 1 := mul_inv_cancel₀ hcn
  have hdual {Y Z : C} (f : Y ⟶ Z) :
      dualMap (c • f) = c • dualMap f := by
    simp [dualMap, rightAdjointMate]
  have hm {Y Z : C} (f : Y ⟶ Z) :
      (doubleDual C).map (c • f) = c • (doubleDual C).map f := by
    change dualMap (dualMap (c • f)) = c • dualMap (dualMap f)
    rw [hdual f, hdual (dualMap f)]
  rw [hh, hm b.hom, Linear.smul_comp, Linear.comp_smul, ← mul_smul, hc2, one_smul]

private theorem pivotal_square (γ : CanonicalFourthDual C) (hF : IsFusion (k := k) (C := C))
    (j : 𝟭 C ≅ doubleDual C) (hS : IsSpherical j) (X : C) :
    j.hom.app X ≫ (doubleDual C).map (j.hom.app X) = γ.iso.hom.app X := by
  classical
  have hs (Y : C) (hY : Simple Y) :
      j.hom.app Y ≫ (doubleDual C).map (j.hom.app Y) = γ.iso.hom.app Y := by
    obtain ⟨a, ha, hb⟩ := γ.balanced Y hY
    rw [← ha]
    exact square_of_balanced hF Y hY (j.app Y) a (by simpa using hS.2.2 Y (𝟙 Y)) hb
  let : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  obtain ⟨_, _, _, n, S, hSim, hdecomp⟩ := hF
  obtain ⟨m, σ, ⟨e⟩⟩ := hdecomp X
  let q : 𝟭 C ⟶ doubleDual C ⋙ doubleDual C :=
    j.hom ≫ Functor.whiskerRight j.hom (doubleDual C)
  -- Naturality reduces equality to the simple summand inclusions.
  have hq : e.inv ≫ q.app X = e.inv ≫ γ.iso.hom.app X := by
    apply biproduct.hom_ext'
    intro i
    let f := biproduct.ι (S ∘ σ) i ≫ e.inv
    simp only [← Category.assoc]
    change f ≫ q.app X = f ≫ γ.iso.hom.app X
    calc
      f ≫ q.app X = q.app _ ≫ (doubleDual C ⋙ doubleDual C).map f := q.naturality f
      _ = γ.iso.hom.app _ ≫ (doubleDual C ⋙ doubleDual C).map f :=
        congrArg (· ≫ (doubleDual C ⋙ doubleDual C).map f) (hs _ (hSim (σ i)).1)
      _ = f ≫ γ.iso.hom.app X := (γ.iso.hom.naturality f).symm
  simpa [q] using congrArg (e.hom ≫ ·) hq

end

theorem OMA.solution : type_of% @OMA.S_mo_401903.main := by
  intro k _ _ _ C _ _ _ _ _ _ _ γ hF hj
  obtain ⟨j, hS⟩ := hj
  refine ⟨𝟭 C, inferInstance, fun X => ⟨j.app X, pivotal_square γ hF j hS X⟩,
    inferInstance, inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro X Y f
    exact (j.hom.naturality f).symm
  · intro X Y g _
    exact ⟨g, rfl⟩
  · change Intertwines (doubleDualUnit (C := C)).hom (j.hom.app (𝟙_ C)) (𝟙 (𝟙_ C))
    simpa [Intertwines] using hS.1.symm
  · intro X Y
    change Intertwines ((j.hom.app X ⊗ₘ j.hom.app Y) ≫ (doubleDualTensor X Y).hom)
      (j.hom.app (X ⊗ Y)) (𝟙 (X ⊗ Y))
    simpa [Intertwines] using (hS.2.1 X Y).symm
