import OMAStatements.S_mo_217681

/-!
# Proof of MO 217681

Every dominant pivotal `ℂ`-linear monoidal functor `F : C ⥤ D` between spherical fusion categories
over `ℂ` satisfies `dim(D) ≠ 0` and maps the categorical regular object `Ω_C` to
`(dim(C) / dim(D)) • Ω_D`.

Proof outline:
1. Schur's lemma over `ℂ` (`End(S) = ℂ · 𝟙 S` for simple `S`) via `Module.End.exists_eigenvalue`,
   giving additivity of `catDim` and Hom-symmetry `finrank(T ⟶ X) = finrank(X ⟶ T)`.
2. Cyclicity and partial-trace compatibility of `pivotalLeftTrace`, yielding multiplicativity of
   `catDim` on tensor products, `catDim P (𝟙_ C) = 1`, and `(P.j (Zᘁ)).hom ≫ ((P.j Z).hom)ᘁ = 𝟙`.
3. Sphericity implies `catDim P (Zᘁ) = catDim P Z`, while transpose duality of the fusion matrices
   forces `conj (catDim P Z) = catDim P (Zᘁ) ∈ ℝ`, so `(globalDim P).re ≥ 1 > 0` and `dim ≠ 0`.
4. Pivotal functors transport exact pairings and satisfy a categorical trace formula
   `pivotalLeftTrace P_D e` for arbitrary `e : F X ⟶ F X`, hence `catDim P_D (F X) = catDim P_C X`.
5. Explicit construction of a `ℂ`-linear right adjoint `I : D ⥤ C` via finite biproducts over
   `Irr C`, together with the coherent left projection isomorphism `Z ⊗ I(W) ≅ I(F(Z) ⊗ W)`.
6. For each `T : Irr D`, dominance embeds `T` into some `F X` as a direct summand with idempotent
   `e = p ≫ ι`; conjugating `I.map (pivotalLeftTrace P_D e)` by `projIso` yields
   `catDim P_C (I T) = catDim P_C (I (𝟙_ D)) * catDim P_D T`, and summing against `catDim P_D T`
   identifies `catDim P_C (I (𝟙_ D)) = globalDim P_C / globalDim P_D`.
-/

namespace OMA.P_mo_217681

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open ExactPairing HasRightDual OMA.S_mo_217681

universe u v

/-! #### Section 1: Schur's lemma, `unitScalar`, and semisimple biproduct calculus -/

section SchurBasic

variable {C : Type u} [Category.{v} C] [Abelian C]

private lemma simple_id_ne_zero {X : C} [Simple X] : (𝟙 X : X ⟶ X) ≠ 0 :=
  (Simple.mono_isIso_iff_nonzero (𝟙 X)).mp inferInstance

private lemma isIso_of_nonzero_hom_simple {X Y : C} [Simple X] [Simple Y] {f : X ⟶ Y}
    (hf : f ≠ 0) : IsIso f := by
  have hk : kernel.ι f = 0 := kernel_zero_of_nonzero_from_simple hf
  have hmono : Mono f := Abelian.mono_of_kernel_ι_eq_zero f hk
  exact isIso_of_mono_of_nonzero hf

private lemma hom_simple_eq_zero_of_not_iso {X Y : C} [Simple X] [Simple Y]
    (h : ¬ Nonempty (X ≅ Y)) (f : X ⟶ Y) : f = 0 := by
  by_contra hf
  have _ : IsIso f := isIso_of_nonzero_hom_simple hf
  exact h ⟨asIso f⟩

private lemma exists_retract_of_mono_simple {Y X : C} [Simple Y] (f : Y ⟶ X) [Mono f]
    {n : ℕ} {S : Fin n → C} (ι : ∀ i, S i ⟶ X) (π : ∀ i, X ⟶ S i)
    (hS : ∀ i, Simple (S i))
    (hsum : ∑ i : Fin n, π i ≫ ι i = 𝟙 X) :
    ∃ p : X ⟶ Y, f ≫ p = 𝟙 Y := by
  have hne : ∃ i : Fin n, f ≫ π i ≠ 0 := by
    by_contra hall
    push Not at hall
    have hf0 : f = 0 := by
      calc
        f = f ≫ 𝟙 X := (Category.comp_id f).symm
        _ = f ≫ ∑ i : Fin n, π i ≫ ι i := by rw [hsum]
        _ = ∑ i : Fin n, (f ≫ π i) ≫ ι i := by simp [Preadditive.comp_sum, Category.assoc]
        _ = 0 := by simp [hall]
    have h1 : (𝟙 Y : Y ⟶ Y) ≫ f = (0 : Y ⟶ Y) ≫ f := by simp [hf0]
    exact simple_id_ne_zero ((cancel_mono f).mp h1)
  obtain ⟨i, hi⟩ := hne
  have _ : Simple (S i) := hS i
  have _ : IsIso (f ≫ π i) := isIso_of_nonzero_hom_simple hi
  refine ⟨π i ≫ inv (f ≫ π i), ?_⟩
  rw [← Category.assoc, IsIso.hom_inv_id]

end SchurBasic

section SchurLinear

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]

private lemma simple_end_eq_smul_id {X : C} [Simple X] [FiniteDimensional ℂ (X ⟶ X)]
    (f : X ⟶ X) : ∃! c : ℂ, f = c • 𝟙 X := by
  let L : Module.End ℂ (X ⟶ X) :=
    { toFun := fun g => f ≫ g
      map_add' := fun g₁ g₂ => Preadditive.comp_add _ _ _ f g₁ g₂
      map_smul' := fun r g => Linear.comp_smul _ _ _ f r g }
  have hnt : Nontrivial (X ⟶ X) := ⟨⟨𝟙 X, 0, simple_id_ne_zero⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue L
  obtain ⟨g, hmem, hg0⟩ := hc.exists_hasEigenvector
  have hfg : f ≫ g = c • g := Module.End.mem_eigenspace_iff.mp hmem
  have hsub : (f - c • 𝟙 X) ≫ g = 0 := by
    rw [Preadditive.sub_comp, Linear.smul_comp, Category.id_comp, hfg, sub_self]
  have _ : IsIso g := isIso_of_nonzero_hom_simple hg0
  have hfc : f = c • 𝟙 X := by
    have h0 : f - c • 𝟙 X = 0 := by
      simpa using congrArg (· ≫ inv g) hsub
    exact sub_eq_zero.mp h0
  refine ⟨c, hfc, fun c' hc' => ?_⟩
  have hdiff : (c' - c) • 𝟙 X = 0 := by
    rw [sub_smul, ← hc', ← hfc, sub_self]
  by_contra hne
  have h0 : (𝟙 X : X ⟶ X) = 0 := by
    have := congrArg ((c' - c)⁻¹ • ·) hdiff
    simp [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne)] at this
    exact this
  exact simple_id_ne_zero h0

private lemma finrank_hom_simple_self {X : C} [Simple X] [FiniteDimensional ℂ (X ⟶ X)] :
    Module.finrank ℂ (X ⟶ X) = 1 := by
  let e : ℂ ≃ₗ[ℂ] (X ⟶ X) :=
    LinearEquiv.ofBijective
      { toFun := fun c => c • 𝟙 X
        map_add' := fun a b => add_smul a b (𝟙 X)
        map_smul' := fun a b => by simp [smul_smul] }
      ⟨fun a b hab => (simple_end_eq_smul_id (a • 𝟙 X)).unique rfl hab,
       fun f => by
        obtain ⟨c, hc, _⟩ := simple_end_eq_smul_id f
        exact ⟨c, hc.symm⟩⟩
  rw [← e.finrank_eq, Module.finrank_self]

private lemma finrank_hom_simple_of_iso {X Y : C} [Simple X] [Simple Y]
    [FiniteDimensional ℂ (X ⟶ X)] (e : X ≅ Y) :
    Module.finrank ℂ (X ⟶ Y) = 1 := by
  let le : (X ⟶ X) ≃ₗ[ℂ] (X ⟶ Y) :=
    { toFun := fun f => f ≫ e.hom
      invFun := fun g => g ≫ e.inv
      left_inv := fun f => by simp
      right_inv := fun g => by simp
      map_add' := fun f g => Preadditive.add_comp _ _ _ f g e.hom
      map_smul' := fun r f => Linear.smul_comp _ _ _ r f e.hom }
  rw [← le.finrank_eq, finrank_hom_simple_self]

private lemma finrank_hom_simple_of_not_iso {X Y : C} [Simple X] [Simple Y]
    (h : ¬ Nonempty (X ≅ Y)) :
    Module.finrank ℂ (X ⟶ Y) = 0 := by
  have _ : Subsingleton (X ⟶ Y) :=
    ⟨fun f g => by rw [hom_simple_eq_zero_of_not_iso h f, hom_simple_eq_zero_of_not_iso h g]⟩
  exact Module.finrank_zero_of_subsingleton

private lemma finrank_hom_simple_eq_symm {X Y : C} [Simple X] [Simple Y]
    [FiniteDimensional ℂ (X ⟶ X)] [FiniteDimensional ℂ (Y ⟶ Y)] :
    Module.finrank ℂ (X ⟶ Y) = Module.finrank ℂ (Y ⟶ X) := by
  by_cases h : Nonempty (X ≅ Y)
  · obtain ⟨e⟩ := h
    rw [finrank_hom_simple_of_iso e, finrank_hom_simple_of_iso e.symm]
  · have h' : ¬ Nonempty (Y ≅ X) := fun ⟨e⟩ => h ⟨e.symm⟩
    rw [finrank_hom_simple_of_not_iso h, finrank_hom_simple_of_not_iso h']

private lemma finrank_hom_decomp_right {Y X : C} {n : ℕ} {S : Fin n → C}
    (ι : ∀ i, S i ⟶ X) (π : ∀ i, X ⟶ S i)
    (hιπ : ∀ i, ι i ≫ π i = 𝟙 (S i))
    (hιπ0 : ∀ i j, i ≠ j → ι i ≫ π j = 0)
    (hsum : ∑ i : Fin n, π i ≫ ι i = 𝟙 X)
    [∀ i, FiniteDimensional ℂ (Y ⟶ S i)] :
    Module.finrank ℂ (Y ⟶ X) = ∑ i : Fin n, Module.finrank ℂ (Y ⟶ S i) := by
  let e : (Y ⟶ X) ≃ₗ[ℂ] (∀ i : Fin n, Y ⟶ S i) :=
    { toFun := fun f i => f ≫ π i
      invFun := fun g => ∑ i : Fin n, g i ≫ ι i
      left_inv := fun f => by
        calc
          ∑ i : Fin n, (f ≫ π i) ≫ ι i = f ≫ ∑ i : Fin n, π i ≫ ι i := by
            simp [Preadditive.comp_sum, Category.assoc]
          _ = f := by rw [hsum, Category.comp_id]
      right_inv := fun g => by
        funext j
        simp only [Preadditive.sum_comp, Category.assoc]
        rw [Finset.sum_eq_single j]
        · rw [hιπ j, Category.comp_id]
        · intro i _ hij
          simp [hιπ0 i j hij]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      map_add' := fun f₁ f₂ => by funext i; exact Preadditive.add_comp _ _ _ f₁ f₂ (π i)
      map_smul' := fun r f => by funext i; exact Linear.smul_comp _ _ _ r f (π i) }
  rw [e.finrank_eq, Module.finrank_pi_fintype]

private lemma finrank_hom_decomp_left {Y X : C} {n : ℕ} {S : Fin n → C}
    (ι : ∀ i, S i ⟶ X) (π : ∀ i, X ⟶ S i)
    (hιπ : ∀ i, ι i ≫ π i = 𝟙 (S i))
    (hιπ0 : ∀ i j, i ≠ j → ι i ≫ π j = 0)
    (hsum : ∑ i : Fin n, π i ≫ ι i = 𝟙 X)
    [∀ i, FiniteDimensional ℂ (S i ⟶ Y)] :
    Module.finrank ℂ (X ⟶ Y) = ∑ i : Fin n, Module.finrank ℂ (S i ⟶ Y) := by
  let e : (X ⟶ Y) ≃ₗ[ℂ] (∀ i : Fin n, S i ⟶ Y) :=
    { toFun := fun f i => ι i ≫ f
      invFun := fun g => ∑ i : Fin n, π i ≫ g i
      left_inv := fun f => by
        calc
          ∑ i : Fin n, π i ≫ ι i ≫ f = (∑ i : Fin n, π i ≫ ι i) ≫ f := by
            simp [Preadditive.sum_comp, Category.assoc]
          _ = f := by rw [hsum, Category.id_comp]
      right_inv := fun g => by
        funext j
        simp only [Preadditive.comp_sum, ← Category.assoc]
        rw [Finset.sum_eq_single j]
        · rw [hιπ j, Category.id_comp]
        · intro i _ hij
          simp [hιπ0 j i hij.symm]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      map_add' := fun f₁ f₂ => by funext i; exact Preadditive.comp_add _ _ _ (ι i) f₁ f₂
      map_smul' := fun r f => by funext i; exact Linear.comp_smul _ _ _ (ι i) r f }
  rw [e.finrank_eq, Module.finrank_pi_fintype]

private lemma finrank_hom_symm_of_simple {Y X : C} [Simple Y]
    (hfin : ∀ A B : C, FiniteDimensional ℂ (A ⟶ B))
    {n : ℕ} {S : Fin n → C} (ι : ∀ i, S i ⟶ X) (π : ∀ i, X ⟶ S i)
    (hS : ∀ i, Simple (S i))
    (hιπ : ∀ i, ι i ≫ π i = 𝟙 (S i))
    (hιπ0 : ∀ i j, i ≠ j → ι i ≫ π j = 0)
    (hsum : ∑ i : Fin n, π i ≫ ι i = 𝟙 X) :
    Module.finrank ℂ (Y ⟶ X) = Module.finrank ℂ (X ⟶ Y) := by
  have _ : ∀ i, FiniteDimensional ℂ (Y ⟶ S i) := fun i => hfin Y (S i)
  have _ : ∀ i, FiniteDimensional ℂ (S i ⟶ Y) := fun i => hfin (S i) Y
  rw [finrank_hom_decomp_right ι π hιπ hιπ0 hsum,
      finrank_hom_decomp_left ι π hιπ hιπ0 hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have _ : Simple (S i) := hS i
  have _ : FiniteDimensional ℂ (Y ⟶ Y) := hfin Y Y
  have _ : FiniteDimensional ℂ (S i ⟶ S i) := hfin (S i) (S i)
  exact finrank_hom_simple_eq_symm

end SchurLinear

section UnitScalar

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [hC : IsFusionCategory C]

private lemma unitScalar_spec (f : 𝟙_ C ⟶ 𝟙_ C) : f = unitScalar f • 𝟙 (𝟙_ C) := by
  have _ : Simple (𝟙_ C) := hC.simple_unit
  have _ : FiniteDimensional ℂ (𝟙_ C ⟶ 𝟙_ C) := hC.hom_finite (𝟙_ C) (𝟙_ C)
  obtain ⟨c, hc, _⟩ := simple_end_eq_smul_id f
  exact Classical.epsilon_spec (p := fun c : ℂ => f = c • 𝟙 (𝟙_ C)) ⟨c, hc⟩

private lemma unitScalar_smul_id (c : ℂ) : unitScalar (c • 𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) = c := by
  have _ : Simple (𝟙_ C) := hC.simple_unit
  have _ : FiniteDimensional ℂ (𝟙_ C ⟶ 𝟙_ C) := hC.hom_finite (𝟙_ C) (𝟙_ C)
  have h1 := unitScalar_spec (c • 𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C)
  exact (simple_end_eq_smul_id (c • 𝟙 (𝟙_ C))).unique h1 rfl

private lemma unitScalar_zero : unitScalar (0 : 𝟙_ C ⟶ 𝟙_ C) = 0 := by
  simpa using unitScalar_smul_id (C := C) 0

private lemma unitScalar_add (f g : 𝟙_ C ⟶ 𝟙_ C) :
    unitScalar (f + g) = unitScalar f + unitScalar g := by
  conv_lhs => rw [unitScalar_spec f, unitScalar_spec g, ← add_smul]
  exact unitScalar_smul_id _

private lemma unitScalar_smul (r : ℂ) (f : 𝟙_ C ⟶ 𝟙_ C) :
    unitScalar (r • f) = r * unitScalar f := by
  conv_lhs => rw [unitScalar_spec f, smul_smul]
  exact unitScalar_smul_id _

private lemma unitScalar_sum {ι : Type*} (s : Finset ι) (f : ι → (𝟙_ C ⟶ 𝟙_ C)) :
    unitScalar (∑ i ∈ s, f i) = ∑ i ∈ s, unitScalar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [unitScalar_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, unitScalar_add, ih]

end UnitScalar

/-! #### Section 2: Pivotal trace calculus -/

section PivotalCalc

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

private lemma pivotalLeftTrace_cyclic (P : PivotalStructure C) {X Y : C}
    (f : X ⟶ Y) (g : Y ⟶ X) :
    pivotalLeftTrace P (f ≫ g) = pivotalLeftTrace P (g ≫ f) := by
  dsimp only [pivotalLeftTrace]
  have hnat : (P.j Y).inv ≫ g = ((gᘁ)ᘁ) ≫ (P.j X).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← P.j_natural g, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  calc
    η_ (Xᘁ) ((Xᘁ)ᘁ) ≫ (Xᘁ) ◁ (P.j X).inv ≫ (Xᘁ) ◁ (f ≫ g) ≫ ε_ X (Xᘁ)
      = η_ (Xᘁ) ((Xᘁ)ᘁ) ≫ (Xᘁ) ◁ (P.j X).inv ≫ (Xᘁ) ◁ f ≫ (Xᘁ) ◁ g ≫ ε_ X (Xᘁ) := by
        simp [MonoidalCategory.whiskerLeft_comp]
    _ = η_ (Xᘁ) ((Xᘁ)ᘁ) ≫ (Xᘁ) ◁ (P.j X).inv ≫ (Xᘁ) ◁ f ≫ (gᘁ ▷ Y) ≫ ε_ Y (Yᘁ) := by
        rw [← rightAdjointMate_comp_evaluation g]
    _ = η_ (Xᘁ) ((Xᘁ)ᘁ) ≫ (gᘁ ▷ ((Xᘁ)ᘁ)) ≫ (Yᘁ) ◁ (P.j X).inv ≫ (Yᘁ) ◁ f ≫ ε_ Y (Yᘁ) := by
        have h1 : (Xᘁ) ◁ ((P.j X).inv ≫ f) ≫ gᘁ ▷ Y =
            gᘁ ▷ ((Xᘁ)ᘁ) ≫ (Yᘁ) ◁ ((P.j X).inv ≫ f) := by
          rw [whisker_exchange]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at h1
        calc
          η_ (Xᘁ) ((Xᘁ)ᘁ) ≫ (Xᘁ) ◁ (P.j X).inv ≫ (Xᘁ) ◁ f ≫ gᘁ ▷ Y ≫ ε_ Y (Yᘁ)
            = η_ (Xᘁ) ((Xᘁ)ᘁ) ≫ ((Xᘁ) ◁ (P.j X).inv ≫ (Xᘁ) ◁ f ≫ gᘁ ▷ Y) ≫ ε_ Y (Yᘁ) := by
              simp only [Category.assoc]
          _ = η_ (Xᘁ) ((Xᘁ)ᘁ) ≫ (gᘁ ▷ ((Xᘁ)ᘁ) ≫ (Yᘁ) ◁ (P.j X).inv ≫ (Yᘁ) ◁ f) ≫
                ε_ Y (Yᘁ) := by
              rw [h1]
          _ = _ := by simp only [Category.assoc]
    _ = η_ (Yᘁ) ((Yᘁ)ᘁ) ≫ (Yᘁ) ◁ ((gᘁ)ᘁ) ≫ (Yᘁ) ◁ (P.j X).inv ≫ (Yᘁ) ◁ f ≫ ε_ Y (Yᘁ) := by
        rw [← coevaluation_comp_rightAdjointMate_assoc (gᘁ)]
    _ = η_ (Yᘁ) ((Yᘁ)ᘁ) ≫ (Yᘁ) ◁ (P.j Y).inv ≫ (Yᘁ) ◁ g ≫ (Yᘁ) ◁ f ≫ ε_ Y (Yᘁ) := by
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← hnat,
            MonoidalCategory.whiskerLeft_comp_assoc]
    _ = η_ (Yᘁ) ((Yᘁ)ᘁ) ≫ (Yᘁ) ◁ (P.j Y).inv ≫ (Yᘁ) ◁ (g ≫ f) ≫ ε_ Y (Yᘁ) := by
        simp [MonoidalCategory.whiskerLeft_comp]

private lemma pivotalLeftTrace_iso_conj (P : PivotalStructure C) {X Y : C}
    (e : X ≅ Y) (f : Y ⟶ Y) :
    pivotalLeftTrace P (e.hom ≫ f ≫ e.inv) = pivotalLeftTrace P f := by
  rw [pivotalLeftTrace_cyclic P e.hom (f ≫ e.inv), Category.assoc, e.inv_hom_id, Category.comp_id]

private lemma pivotalLeftTrace_iso (P : PivotalStructure C) {X Y : C} (e : X ≅ Y) :
    pivotalLeftTrace P (𝟙 X) = pivotalLeftTrace P (𝟙 Y) := by
  have := pivotalLeftTrace_iso_conj P e (𝟙 Y)
  simpa using this

/-- The left partial trace over `X` of an endomorphism `f : X ⊗ A ⟶ X ⊗ A`. -/
noncomputable def partialLeftTrace (P : PivotalStructure C) (X A : C) (f : X ⊗ A ⟶ X ⊗ A) :
    A ⟶ A :=
  (λ_ A).inv ≫
    (η_ (Xᘁ) ((Xᘁ)ᘁ) ≫ (Xᘁ) ◁ (P.j X).inv) ▷ A ≫
    (α_ (Xᘁ) X A).hom ≫
    (Xᘁ) ◁ f ≫
    (α_ (Xᘁ) X A).inv ≫
    ε_ X (Xᘁ) ▷ A ≫
    (λ_ A).hom

private lemma rightDualTensorIso_inv_evaluation (X A : C) :
    (rightDualTensorIso X A).inv ▷ (X ⊗ A) ≫ ε_ (X ⊗ A) ((X ⊗ A)ᘁ) =
      𝟙 _ ⊗≫ (Aᘁ : C) ◁ (ε_ X (Xᘁ) ▷ A) ⊗≫ ε_ A (Aᘁ) := by
  have h := @rightAdjointMate_comp_evaluation C _ _ (X ⊗ A) (X ⊗ A)
    ⟨(X ⊗ A)ᘁ⟩ ⟨(Aᘁ : C) ⊗ Xᘁ⟩ (𝟙 (X ⊗ A))
  simpa [rightDualTensorIso, rightDualIso, ExactPairing.tensor_evaluation] using h

private lemma rightDualTensorIso_coevaluation (X A : C) :
    η_ ((X ⊗ A)ᘁ) (((X ⊗ A)ᘁ)ᘁ) ≫ (rightDualTensorIso X A).hom ▷ (((X ⊗ A)ᘁ)ᘁ) ≫
      ((Aᘁ : C) ⊗ Xᘁ) ◁ doubleRightDualTensorHom X A =
    η_ (Aᘁ) ((Aᘁ)ᘁ) ⊗≫ ((Aᘁ : C) ◁ η_ (Xᘁ) ((Xᘁ)ᘁ)) ▷ ((Aᘁ)ᘁ) ⊗≫ 𝟙 _ := by
  have h1 : η_ ((X ⊗ A)ᘁ) (((X ⊗ A)ᘁ)ᘁ) ≫ (rightDualTensorIso X A).hom ▷ (((X ⊗ A)ᘁ)ᘁ) ≫
      ((Aᘁ : C) ⊗ Xᘁ) ◁ ((rightDualTensorIso X A).inv)ᘁ =
      η_ ((Aᘁ : C) ⊗ Xᘁ) (((Aᘁ : C) ⊗ Xᘁ)ᘁ) := by
    rw [← whisker_exchange,
        coevaluation_comp_rightAdjointMate_assoc ((rightDualTensorIso X A).inv),
        ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.comp_id]
  have h2 : η_ ((Aᘁ : C) ⊗ Xᘁ) (((Aᘁ : C) ⊗ Xᘁ)ᘁ) ≫
      ((Aᘁ : C) ⊗ Xᘁ) ◁ (rightDualTensorIso (Aᘁ) (Xᘁ)).hom =
      η_ (Aᘁ) ((Aᘁ)ᘁ) ⊗≫ ((Aᘁ : C) ◁ η_ (Xᘁ) ((Xᘁ)ᘁ)) ▷ ((Aᘁ)ᘁ) ⊗≫ 𝟙 _ := by
    have := @coevaluation_comp_rightAdjointMate C _ _ ((Aᘁ : C) ⊗ Xᘁ) ((Aᘁ : C) ⊗ Xᘁ)
      ⟨((Xᘁ)ᘁ : C) ⊗ (Aᘁ)ᘁ⟩ ⟨((Aᘁ : C) ⊗ Xᘁ)ᘁ⟩ (𝟙 ((Aᘁ : C) ⊗ Xᘁ))
    simpa [rightDualTensorIso, rightDualIso, ExactPairing.tensor_coevaluation] using this
  dsimp only [doubleRightDualTensorHom]
  have h1' := congrArg (· ≫ ((Aᘁ : C) ⊗ Xᘁ) ◁ (rightDualTensorIso (Aᘁ) (Xᘁ)).hom) h1
  simp only [Category.assoc] at h1'
  rw [MonoidalCategory.whiskerLeft_comp, h1', h2]

private lemma pivotalLeftTrace_partialLeftTrace (P : PivotalStructure C) (X A : C)
    (f : X ⊗ A ⟶ X ⊗ A) :
    pivotalLeftTrace P (partialLeftTrace P X A f) = pivotalLeftTrace P f := by
  have hj_inv : (P.j (X ⊗ A)).inv =
      doubleRightDualTensorHom X A ≫ ((P.j X).inv ⊗ₘ (P.j A).inv) := by
    have h := congrArg (fun k => (P.j (X ⊗ A)).inv ≫ k ≫ ((P.j X).inv ⊗ₘ (P.j A).inv))
      (P.j_tensor X A)
    simpa [Category.assoc, tensorHom_comp_tensorHom] using h.symm
  have hR : pivotalLeftTrace P f =
      (η_ (Aᘁ) ((Aᘁ)ᘁ) ⊗≫ ((Aᘁ : C) ◁ η_ (Xᘁ) ((Xᘁ)ᘁ)) ▷ ((Aᘁ)ᘁ) ⊗≫ 𝟙 _) ≫
        ((Aᘁ : C) ⊗ Xᘁ) ◁ ((P.j X).inv ⊗ₘ (P.j A).inv) ≫
        ((Aᘁ : C) ⊗ Xᘁ) ◁ f ≫
        (𝟙 _ ⊗≫ (Aᘁ : C) ◁ (ε_ X (Xᘁ) ▷ A) ⊗≫ ε_ A (Aᘁ)) := by
    dsimp only [pivotalLeftTrace]
    rw [hj_inv, MonoidalCategory.whiskerLeft_comp_assoc]
    rw [← rightDualTensorIso_inv_evaluation X A]
    rw [← rightDualTensorIso_coevaluation X A]
    have hslide :
        (rightDualTensorIso X A).hom ▷ (((X ⊗ A)ᘁ)ᘁ) ≫
          ((Aᘁ : C) ⊗ Xᘁ) ◁ (doubleRightDualTensorHom X A ≫ ((P.j X).inv ⊗ₘ (P.j A).inv) ≫ f) ≫
          (rightDualTensorIso X A).inv ▷ (X ⊗ A) =
        ((X ⊗ A)ᘁ) ◁ (doubleRightDualTensorHom X A ≫ ((P.j X).inv ⊗ₘ (P.j A).inv) ≫ f) := by
      rw [whisker_exchange, ← comp_whiskerRight_assoc, Iso.hom_inv_id,
        id_whiskerRight, Category.id_comp]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at hslide
    have := congrArg (fun k => η_ ((X ⊗ A)ᘁ) (((X ⊗ A)ᘁ)ᘁ) ≫ k ≫ ε_ (X ⊗ A) ((X ⊗ A)ᘁ)) hslide
    simpa [Category.assoc] using this.symm
  rw [hR]
  dsimp only [pivotalLeftTrace, partialLeftTrace]
  rw [MonoidalCategory.tensorHom_def]
  have hx1 : (𝟙_ C) ◁ (P.j A).inv ≫ η_ (Xᘁ) ((Xᘁ)ᘁ) ▷ A =
      η_ (Xᘁ) ((Xᘁ)ᘁ) ▷ ((Aᘁ)ᘁ) ≫ ((Xᘁ : C) ⊗ ((Xᘁ)ᘁ)) ◁ (P.j A).inv := by
    rw [whisker_exchange]
  have hx2 : ((Xᘁ : C) ⊗ ((Xᘁ)ᘁ)) ◁ (P.j A).inv ≫ ((Xᘁ) ◁ (P.j X).inv) ▷ A =
      ((Xᘁ) ◁ (P.j X).inv) ▷ ((Aᘁ)ᘁ) ≫ ((Xᘁ : C) ⊗ X) ◁ (P.j A).inv := by
    rw [whisker_exchange]
  calc
    η_ (Aᘁ) ((Aᘁ)ᘁ) ≫ (Aᘁ : C) ◁ (P.j A).inv ≫
        (Aᘁ : C) ◁ ((λ_ A).inv ≫ (η_ (Xᘁ) ((Xᘁ)ᘁ) ≫ (Xᘁ) ◁ (P.j X).inv) ▷ A ≫
          (α_ (Xᘁ) X A).hom ≫ (Xᘁ) ◁ f ≫ (α_ (Xᘁ) X A).inv ≫ ε_ X (Xᘁ) ▷ A ≫ (λ_ A).hom) ≫
        ε_ A (Aᘁ)
      = η_ (Aᘁ) ((Aᘁ)ᘁ) ⊗≫ (Aᘁ : C) ◁ ((𝟙_ C) ◁ (P.j A).inv ≫ η_ (Xᘁ) ((Xᘁ)ᘁ) ▷ A) ⊗≫
          (Aᘁ : C) ◁ (((Xᘁ) ◁ (P.j X).inv) ▷ A) ⊗≫
          (Aᘁ : C) ◁ ((Xᘁ) ◁ f) ⊗≫ (Aᘁ : C) ◁ (ε_ X (Xᘁ) ▷ A) ⊗≫ ε_ A (Aᘁ) := by
        monoidal
    _ = η_ (Aᘁ) ((Aᘁ)ᘁ) ⊗≫ (Aᘁ : C) ◁ (η_ (Xᘁ) ((Xᘁ)ᘁ) ▷ ((Aᘁ)ᘁ)) ⊗≫
          (Aᘁ : C) ◁ (((Xᘁ : C) ⊗ ((Xᘁ)ᘁ)) ◁ (P.j A).inv ≫ ((Xᘁ) ◁ (P.j X).inv) ▷ A) ⊗≫
          (Aᘁ : C) ◁ ((Xᘁ) ◁ f) ⊗≫ (Aᘁ : C) ◁ (ε_ X (Xᘁ) ▷ A) ⊗≫ ε_ A (Aᘁ) := by
        rw [hx1]; monoidal
    _ = _ := by
        rw [hx2]; monoidal

private lemma rightDualUnitIso'_spec :
    let d1 : C := @rightDual C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C))
    let e₁ : d1 ≅ 𝟙_ C := rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
    (e₁.hom ▷ (𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom =
      @evaluation C _ _ (𝟙_ C) d1 (RightRigidCategory.rightDual (𝟙_ C)).exact) ∧
    (@coevaluation C _ _ (𝟙_ C) d1 (RightRigidCategory.rightDual (𝟙_ C)).exact ≫
      (𝟙_ C) ◁ e₁.hom = (ρ_ (𝟙_ C)).inv) := by
  intro d1 e₁
  constructor
  · have h : e₁.hom ▷ (𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom =
        d1 ◁ 𝟙 (𝟙_ C) ≫
          @evaluation C _ _ (𝟙_ C) d1 (RightRigidCategory.rightDual (𝟙_ C)).exact :=
      @rightAdjointMate_comp_evaluation C _ _ (𝟙_ C) (𝟙_ C)
        (@HasRightDual.mk C _ _ (𝟙_ C) (𝟙_ C) exactPairingUnit)
        (RightRigidCategory.rightDual (𝟙_ C)) (𝟙 (𝟙_ C))
    simpa only [MonoidalCategory.whiskerLeft_id, Category.id_comp] using h
  · have h : @coevaluation C _ _ (𝟙_ C) d1 (RightRigidCategory.rightDual (𝟙_ C)).exact ≫
        (𝟙_ C) ◁ e₁.hom = (ρ_ (𝟙_ C)).inv ≫ 𝟙 (𝟙_ C) ▷ (𝟙_ C) :=
      @coevaluation_comp_rightAdjointMate C _ _ (𝟙_ C) (𝟙_ C)
        (@HasRightDual.mk C _ _ (𝟙_ C) (𝟙_ C) exactPairingUnit)
        (RightRigidCategory.rightDual (𝟙_ C)) (𝟙 (𝟙_ C))
    simpa only [id_whiskerRight, Category.comp_id] using h

end PivotalCalc

section TraceLinear

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RigidCategory C]

private lemma pivotalLeftTrace_add (P : PivotalStructure C) {X : C} (f g : X ⟶ X) :
    pivotalLeftTrace P (f + g) = pivotalLeftTrace P f + pivotalLeftTrace P g := by
  simp [pivotalLeftTrace, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
    Preadditive.comp_add]

private lemma pivotalLeftTrace_zero (P : PivotalStructure C) (X : C) :
    pivotalLeftTrace P (0 : X ⟶ X) = 0 := by
  simp [pivotalLeftTrace]

private lemma pivotalLeftTrace_sum (P : PivotalStructure C) {X : C} {ι : Type*}
    (s : Finset ι) (f : ι → (X ⟶ X)) :
    pivotalLeftTrace P (∑ i ∈ s, f i) = ∑ i ∈ s, pivotalLeftTrace P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pivotalLeftTrace_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, pivotalLeftTrace_add, ih]

private lemma pivotalLeftTrace_smul [Linear ℂ C] [MonoidalLinear ℂ C]
    (P : PivotalStructure C) {X : C} (r : ℂ) (f : X ⟶ X) :
    pivotalLeftTrace P (r • f) = r • pivotalLeftTrace P f := by
  simp [pivotalLeftTrace, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

omit [MonoidalPreadditive C] in
private lemma catDim_iso [Linear ℂ C] (P : PivotalStructure C) {X Y : C} (e : X ≅ Y) :
    catDim P X = catDim P Y := by
  dsimp only [catDim]
  rw [pivotalLeftTrace_iso P e]

end TraceLinear

section FusionPivotal

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [hC : IsFusionCategory C]

private lemma catDim_tensor (P : PivotalStructure C) (X A : C) :
    catDim P (X ⊗ A) = catDim P X * catDim P A := by
  have hpt : partialLeftTrace P X A (𝟙 (X ⊗ A)) = catDim P X • 𝟙 A := by
    dsimp only [partialLeftTrace]
    have htr : pivotalLeftTrace P (𝟙 X) = catDim P X • 𝟙 (𝟙_ C) := unitScalar_spec _
    dsimp only [pivotalLeftTrace] at htr
    calc
      (λ_ A).inv ≫ (η_ (Xᘁ) ((Xᘁ)ᘁ) ≫ (Xᘁ) ◁ (P.j X).inv) ▷ A ≫
          (α_ (Xᘁ) X A).hom ≫ (Xᘁ) ◁ 𝟙 (X ⊗ A) ≫ (α_ (Xᘁ) X A).inv ≫
          ε_ X (Xᘁ) ▷ A ≫ (λ_ A).hom
        = (λ_ A).inv ≫ (η_ (Xᘁ) ((Xᘁ)ᘁ) ≫ (Xᘁ) ◁ (P.j X).inv ≫
            (Xᘁ) ◁ 𝟙 X ≫ ε_ X (Xᘁ)) ▷ A ≫ (λ_ A).hom := by
          simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc,
            comp_whiskerRight, Category.assoc]
      _ = (λ_ A).inv ≫ (catDim P X • 𝟙 (𝟙_ C)) ▷ A ≫ (λ_ A).hom := by rw [htr]
      _ = catDim P X • 𝟙 A := by simp [MonoidalLinear.smul_whiskerRight]
  calc
    catDim P (X ⊗ A) = unitScalar (pivotalLeftTrace P (𝟙 (X ⊗ A))) := rfl
    _ = unitScalar (pivotalLeftTrace P (partialLeftTrace P X A (𝟙 (X ⊗ A)))) := by
        rw [pivotalLeftTrace_partialLeftTrace]
    _ = unitScalar (pivotalLeftTrace P (catDim P X • 𝟙 A)) := by rw [hpt]
    _ = catDim P X * catDim P A := by
        rw [pivotalLeftTrace_smul, unitScalar_smul]; rfl

private lemma catDim_unit (P : PivotalStructure C) : catDim P (𝟙_ C) = 1 := by
  have hidem : catDim P (𝟙_ C) = catDim P (𝟙_ C) * catDim P (𝟙_ C) := by
    calc
      catDim P (𝟙_ C) = catDim P (𝟙_ C ⊗ 𝟙_ C) := catDim_iso P (λ_ (𝟙_ C)).symm
      _ = catDim P (𝟙_ C) * catDim P (𝟙_ C) := catDim_tensor P (𝟙_ C) (𝟙_ C)
  let d1 : C := @rightDual C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C))
  let d2 : C := @rightDual C _ _ d1 (RightRigidCategory.rightDual d1)
  let e₁ : d1 ≅ 𝟙_ C := rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
  have ⟨hε, hη⟩ := rightDualUnitIso'_spec (C := C)
  have hIsoε : IsIso (@evaluation C _ _ (𝟙_ C) d1 (RightRigidCategory.rightDual (𝟙_ C)).exact) := by
    rw [← hε]; infer_instance
  let e₂Hom : d2 ⟶ 𝟙_ C :=
    (@rightAdjointMate C _ _ (𝟙_ C) d1 (RightRigidCategory.rightDual (𝟙_ C))
      (RightRigidCategory.rightDual d1) e₁.inv) ≫ e₁.hom
  have hIso_mate : IsIso (@rightAdjointMate C _ _ (𝟙_ C) d1 (RightRigidCategory.rightDual (𝟙_ C))
      (RightRigidCategory.rightDual d1) e₁.inv) := by
    refine ⟨@rightAdjointMate C _ _ d1 (𝟙_ C) (RightRigidCategory.rightDual d1)
      (RightRigidCategory.rightDual (𝟙_ C)) e₁.hom, ?_, ?_⟩
    · rw [← @comp_rightAdjointMate C _ _ d1 (𝟙_ C) d1 (RightRigidCategory.rightDual d1)
        (RightRigidCategory.rightDual (𝟙_ C)) (RightRigidCategory.rightDual d1),
        Iso.hom_inv_id, @rightAdjointMate_id]
    · rw [← @comp_rightAdjointMate C _ _ (𝟙_ C) d1 (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C))
        (RightRigidCategory.rightDual d1) (RightRigidCategory.rightDual (𝟙_ C)),
        Iso.inv_hom_id, @rightAdjointMate_id]
  have hIsoe₂ : IsIso e₂Hom := IsIso.comp_isIso
  have hη₂ : @coevaluation C _ _ d1 d2 (RightRigidCategory.rightDual d1).exact ≫ d1 ◁ e₂Hom =
      (ρ_ (𝟙_ C)).inv ≫ e₁.inv ▷ (𝟙_ C) := by
    dsimp only [e₂Hom]
    rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc]
    rw [@coevaluation_comp_rightAdjointMate C _ _ (𝟙_ C) d1
      (RightRigidCategory.rightDual (𝟙_ C)) (RightRigidCategory.rightDual d1) e₁.inv]
    rw [Category.assoc, ← whisker_exchange, ← Category.assoc, hη]
  have hIsoη₂ : IsIso (@coevaluation C _ _ d1 d2 (RightRigidCategory.rightDual d1).exact) := by
    have hcomp : IsIso (@coevaluation C _ _ d1 d2 (RightRigidCategory.rightDual d1).exact ≫
        d1 ◁ e₂Hom) := by
      rw [hη₂]; infer_instance
    have h1 : @coevaluation C _ _ d1 d2 (RightRigidCategory.rightDual d1).exact =
        (@coevaluation C _ _ d1 d2 (RightRigidCategory.rightDual d1).exact ≫ d1 ◁ e₂Hom) ≫
        inv (d1 ◁ e₂Hom) := by simp
    rw [h1]; infer_instance
  have hIsotr : IsIso (pivotalLeftTrace P (𝟙 (𝟙_ C))) := by
    dsimp only [pivotalLeftTrace]
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
    exact IsIso.comp_isIso
  have hne0 : catDim P (𝟙_ C) ≠ 0 := by
    intro h0
    have htr0 : pivotalLeftTrace P (𝟙 (𝟙_ C)) = 0 := by
      rw [unitScalar_spec (pivotalLeftTrace P (𝟙 (𝟙_ C)))]
      dsimp only [catDim] at h0
      rw [h0, zero_smul]
    have h1 : (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) = 0 := by
      have h2 := congrArg (· ≫ inv (pivotalLeftTrace P (𝟙 (𝟙_ C)))) htr0
      simpa only [IsIso.hom_inv_id, Limits.zero_comp] using h2
    have _ : Simple (𝟙_ C) := hC.simple_unit
    exact simple_id_ne_zero h1
  exact mul_right_cancel₀ hne0 (by simpa using hidem.symm)

private lemma catDim_decomp (P : PivotalStructure C) (X : C) :
    catDim P X =
      @Finset.sum (Irr C) ℂ _ (@Fintype.elems (Irr C) (@Fintype.ofFinite (Irr C) hC.finite_irr))
        (fun S => (Module.finrank ℂ (S.out.1 ⟶ X) : ℂ) * catDim P S.out.1) := by
  let _ : Fintype (Irr C) := @Fintype.ofFinite (Irr C) hC.finite_irr
  obtain ⟨n, S, ι, π, hS, hιπ, hιπ0, hsum⟩ := hC.semisimple X
  have h1 : catDim P X = ∑ i : Fin n, catDim P (S i) := by
    dsimp only [catDim]
    rw [← hsum, pivotalLeftTrace_sum, unitScalar_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pivotalLeftTrace_cyclic P (π i) (ι i), hιπ i]
  rw [h1]
  have h2 : ∀ i : Fin n,
      catDim P (S i) = ∑ U : Irr C, (Module.finrank ℂ (U.out.1 ⟶ S i) : ℂ) * catDim P U.out.1 := by
    intro i
    have _ : Simple (S i) := hS i
    let U₀ : Irr C := Quotient.mk (simpleIsoSetoid C) ⟨S i, hS i⟩
    have hU₀ : Nonempty (U₀.out.1 ≅ S i) := Quotient.exact (Quotient.out_eq U₀)
    obtain ⟨e₀⟩ := hU₀
    rw [Finset.sum_eq_single U₀]
    · have _ : Simple U₀.out.1 := U₀.out.2
      have _ : FiniteDimensional ℂ (U₀.out.1 ⟶ U₀.out.1) := hC.hom_finite _ _
      rw [finrank_hom_simple_of_iso e₀, Nat.cast_one, one_mul, catDim_iso P e₀]
    · intro U _ hUne
      have _ : Simple U.out.1 := U.out.2
      have hnot : ¬ Nonempty (U.out.1 ≅ S i) := by
        intro hU
        apply hUne
        have hq : Quotient.mk (simpleIsoSetoid C) U.out = U₀ :=
          Quotient.sound hU
        rw [← Quotient.out_eq U, hq]
      rw [finrank_hom_simple_of_not_iso hnot, Nat.cast_zero, zero_mul]
    · intro h; exact (h (Finset.mem_univ U₀)).elim
  calc
    ∑ i : Fin n, catDim P (S i)
      = ∑ i : Fin n, ∑ U : Irr C, (Module.finrank ℂ (U.out.1 ⟶ S i) : ℂ) * catDim P U.out.1 :=
        Finset.sum_congr rfl fun i _ => h2 i
    _ = ∑ U : Irr C, (∑ i : Fin n, (Module.finrank ℂ (U.out.1 ⟶ S i) : ℂ)) * catDim P U.out.1 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [Finset.sum_mul]
    _ = ∑ U : Irr C, (Module.finrank ℂ (U.out.1 ⟶ X) : ℂ) * catDim P U.out.1 := by
        refine Finset.sum_congr rfl fun U _ => ?_
        have _ : ∀ i, FiniteDimensional ℂ (U.out.1 ⟶ S i) := fun i => hC.hom_finite _ _
        rw [finrank_hom_decomp_right ι π hιπ hιπ0 hsum, Nat.cast_sum]

private lemma j_unit_eq (P : PivotalStructure C) :
    let d1 : C := @rightDual C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C))
    let e₁ : d1 ≅ 𝟙_ C := rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
    (P.j (𝟙_ C)).hom ≫
      (@rightAdjointMate C _ _ (𝟙_ C) d1 (RightRigidCategory.rightDual (𝟙_ C))
        (RightRigidCategory.rightDual d1) e₁.inv) ≫ e₁.hom = 𝟙 (𝟙_ C) := by
  intro d1 e₁
  let d2 : C := @rightDual C _ _ d1 (RightRigidCategory.rightDual d1)
  have ⟨hε, hη⟩ := rightDualUnitIso'_spec (C := C)
  let e₂ : d2 ⟶ 𝟙_ C :=
    (@rightAdjointMate C _ _ (𝟙_ C) d1 (RightRigidCategory.rightDual (𝟙_ C))
      (RightRigidCategory.rightDual d1) e₁.inv) ≫ e₁.hom
  have hη₂ : @coevaluation C _ _ d1 d2 (RightRigidCategory.rightDual d1).exact ≫ d1 ◁ e₂ =
      (ρ_ (𝟙_ C)).inv ≫ e₁.inv ▷ (𝟙_ C) := by
    dsimp only [e₂]
    rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc]
    rw [@coevaluation_comp_rightAdjointMate C _ _ (𝟙_ C) d1
      (RightRigidCategory.rightDual (𝟙_ C)) (RightRigidCategory.rightDual d1) e₁.inv]
    rw [Category.assoc, ← whisker_exchange, ← Category.assoc, hη]
  have htr1 : pivotalLeftTrace P (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C) := by
    rw [unitScalar_spec (pivotalLeftTrace P (𝟙 (𝟙_ C)))]
    change catDim P (𝟙_ C) • 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C)
    rw [catDim_unit P, one_smul]
  let u : 𝟙_ C ⟶ 𝟙_ C := (P.j (𝟙_ C)).hom ≫ e₂
  have hIso_mate : IsIso (@rightAdjointMate C _ _ (𝟙_ C) d1 (RightRigidCategory.rightDual (𝟙_ C))
      (RightRigidCategory.rightDual d1) e₁.inv) := by
    refine ⟨@rightAdjointMate C _ _ d1 (𝟙_ C) (RightRigidCategory.rightDual d1)
      (RightRigidCategory.rightDual (𝟙_ C)) e₁.hom, ?_, ?_⟩
    · rw [← @comp_rightAdjointMate C _ _ d1 (𝟙_ C) d1 (RightRigidCategory.rightDual d1)
        (RightRigidCategory.rightDual (𝟙_ C)) (RightRigidCategory.rightDual d1),
        Iso.hom_inv_id, @rightAdjointMate_id]
    · rw [← @comp_rightAdjointMate C _ _ (𝟙_ C) d1 (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C))
        (RightRigidCategory.rightDual d1) (RightRigidCategory.rightDual (𝟙_ C)),
        Iso.inv_hom_id, @rightAdjointMate_id]
  have hIsoe₂ : IsIso e₂ := IsIso.comp_isIso
  have hIsou : IsIso u := IsIso.comp_isIso
  have hpinv : (P.j (𝟙_ C)).inv = e₂ ≫ inv u := by
    calc
      (P.j (𝟙_ C)).inv = (P.j (𝟙_ C)).inv ≫ (u ≫ inv u) := by
        rw [IsIso.hom_inv_id, Category.comp_id]
      _ = ((P.j (𝟙_ C)).inv ≫ (P.j (𝟙_ C)).hom) ≫ e₂ ≫ inv u := by
        dsimp only [u]; simp only [Category.assoc]
      _ = e₂ ≫ inv u := by simp
  have hcalc : pivotalLeftTrace P (𝟙 (𝟙_ C)) = inv u := by
    change @coevaluation C _ _ d1 d2 (RightRigidCategory.rightDual d1).exact ≫
      d1 ◁ (P.j (𝟙_ C)).inv ≫ d1 ◁ 𝟙 (𝟙_ C) ≫
      @evaluation C _ _ (𝟙_ C) d1 (RightRigidCategory.rightDual (𝟙_ C)).exact = inv u
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, hpinv,
        MonoidalCategory.whiskerLeft_comp, ← Category.assoc, ← Category.assoc, hη₂, ← hε]
    simp only [Category.assoc]
    rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
        id_whiskerRight, Category.id_comp]
    rw [← MonoidalCategory.unitors_inv_equal, ← MonoidalCategory.unitors_equal,
        ← MonoidalCategory.leftUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [htr1] at hcalc
  have := congrArg (u ≫ ·) hcalc
  simpa only [Category.comp_id, IsIso.hom_inv_id, u, e₂, Category.assoc] using this

omit [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] hC in
private lemma mate_eval_eq (Z : C) :
    let d1 : C := @rightDual C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C))
    let e₁ : d1 ≅ 𝟙_ C := rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
    e₁.inv ≫ (@rightAdjointMate C _ _ ((Zᘁ : C) ⊗ Z) (𝟙_ C)
      (RightRigidCategory.rightDual ((Zᘁ : C) ⊗ Z))
      (RightRigidCategory.rightDual (𝟙_ C)) (ε_ Z (Zᘁ))) =
      η_ (Zᘁ : C) ((Zᘁ : C)ᘁ) ≫ (rightDualTensorIso (Zᘁ : C) Z).inv := by
  intro d1 e₁
  have ⟨hε, _⟩ := rightDualUnitIso'_spec (C := C)
  have heq :
      (e₁.inv ≫ (@rightAdjointMate C _ _ ((Zᘁ : C) ⊗ Z) (𝟙_ C)
        (RightRigidCategory.rightDual ((Zᘁ : C) ⊗ Z))
        (RightRigidCategory.rightDual (𝟙_ C)) (ε_ Z (Zᘁ)))) ▷ ((Zᘁ : C) ⊗ Z) ≫
          ε_ ((Zᘁ : C) ⊗ Z) (((Zᘁ : C) ⊗ Z)ᘁ) =
      (η_ (Zᘁ : C) ((Zᘁ : C)ᘁ) ≫ (rightDualTensorIso (Zᘁ : C) Z).inv) ▷ ((Zᘁ : C) ⊗ Z) ≫
          ε_ ((Zᘁ : C) ⊗ Z) (((Zᘁ : C) ⊗ Z)ᘁ) := by
    calc
      (e₁.inv ≫ (@rightAdjointMate C _ _ ((Zᘁ : C) ⊗ Z) (𝟙_ C)
          (RightRigidCategory.rightDual ((Zᘁ : C) ⊗ Z))
          (RightRigidCategory.rightDual (𝟙_ C)) (ε_ Z (Zᘁ)))) ▷ ((Zᘁ : C) ⊗ Z) ≫
            ε_ ((Zᘁ : C) ⊗ Z) (((Zᘁ : C) ⊗ Z)ᘁ)
        = e₁.inv ▷ ((Zᘁ : C) ⊗ Z) ≫ d1 ◁ ε_ Z (Zᘁ) ≫
            @evaluation C _ _ (𝟙_ C) d1 (RightRigidCategory.rightDual (𝟙_ C)).exact := by
          rw [comp_whiskerRight, Category.assoc]
          rw [@rightAdjointMate_comp_evaluation C _ _ ((Zᘁ : C) ⊗ Z) (𝟙_ C)
            (RightRigidCategory.rightDual ((Zᘁ : C) ⊗ Z))
            (RightRigidCategory.rightDual (𝟙_ C)) (ε_ Z (Zᘁ))]
      _ = (𝟙_ C) ◁ ε_ Z (Zᘁ) ≫ (ρ_ (𝟙_ C)).hom := by
          rw [← whisker_exchange_assoc, ← hε, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
            id_whiskerRight, Category.id_comp]
      _ = (λ_ ((Zᘁ : C) ⊗ Z)).hom ≫ ε_ Z (Zᘁ) := by monoidal
      _ = 𝟙 _ ⊗≫ (η_ (Zᘁ : C) ((Zᘁ : C)ᘁ) ▷ (Zᘁ : C) ⊗≫ (Zᘁ : C) ◁ ε_ (Zᘁ : C) ((Zᘁ : C)ᘁ)) ▷ Z ⊗≫
            ε_ Z (Zᘁ) := by
          rw [evaluation_coevaluation'']; monoidal
      _ = η_ (Zᘁ : C) ((Zᘁ : C)ᘁ) ▷ ((Zᘁ : C) ⊗ Z) ≫
            (𝟙 _ ⊗≫ (Zᘁ : C) ◁ (ε_ (Zᘁ : C) ((Zᘁ : C)ᘁ) ▷ Z) ⊗≫ ε_ Z (Zᘁ)) := by
          monoidal
      _ = (η_ (Zᘁ : C) ((Zᘁ : C)ᘁ) ≫ (rightDualTensorIso (Zᘁ : C) Z).inv) ▷ ((Zᘁ : C) ⊗ Z) ≫
            ε_ ((Zᘁ : C) ⊗ Z) (((Zᘁ : C) ⊗ Z)ᘁ) := by
          rw [← rightDualTensorIso_inv_evaluation (Zᘁ : C) Z, comp_whiskerRight, Category.assoc]
  have htr := congrArg (tensorRightHomEquiv (𝟙_ C) ((Zᘁ : C) ⊗ Z) (((Zᘁ : C) ⊗ Z)ᘁ) (𝟙_ C)) heq
  simp only [tensorRightHomEquiv_whiskerRight_comp_evaluation] at htr
  exact (cancel_mono (λ_ (((Zᘁ : C) ⊗ Z)ᘁ)).inv).mp htr

omit [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] hC in
private lemma mate_coeval_eq (A : C) :
    let d1 : C := @rightDual C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C))
    let e₁ : d1 ≅ 𝟙_ C := rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
    (@rightAdjointMate C _ _ (𝟙_ C) (A ⊗ Aᘁ)
      (RightRigidCategory.rightDual (𝟙_ C))
      (RightRigidCategory.rightDual (A ⊗ Aᘁ)) (η_ A (Aᘁ))) ≫ e₁.hom =
      (rightDualTensorIso A (Aᘁ : C)).hom ≫ ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ) := by
  intro d1 e₁
  have ⟨_, hη⟩ := rightDualUnitIso'_spec (C := C)
  rw [← Iso.inv_comp_eq]
  dsimp only [rightAdjointMate]
  have hx_a : (rightDualTensorIso A (Aᘁ : C)).inv ▷ (𝟙_ C) ≫
      ((A ⊗ Aᘁ)ᘁ) ◁
        (@coevaluation C _ _ (𝟙_ C) d1 (RightRigidCategory.rightDual (𝟙_ C)).exact ≫
          η_ A (Aᘁ) ▷ d1) =
      (((Aᘁ : C)ᘁ) ⊗ (Aᘁ : C)) ◁
        (@coevaluation C _ _ (𝟙_ C) d1 (RightRigidCategory.rightDual (𝟙_ C)).exact ≫
          η_ A (Aᘁ) ▷ d1) ≫
        (rightDualTensorIso A (Aᘁ : C)).inv ▷ ((A ⊗ Aᘁ) ⊗ d1) := by
    rw [← whisker_exchange]
  have hx_b : ((((Aᘁ : C)ᘁ) ⊗ (Aᘁ : C)) ⊗ (A ⊗ Aᘁ)) ◁ e₁.hom ≫
      ((rightDualTensorIso A (Aᘁ : C)).inv ▷ (A ⊗ Aᘁ) ≫
        ε_ (A ⊗ Aᘁ) ((A ⊗ Aᘁ)ᘁ)) ▷ (𝟙_ C) =
      ((rightDualTensorIso A (Aᘁ : C)).inv ▷ (A ⊗ Aᘁ) ≫
        ε_ (A ⊗ Aᘁ) ((A ⊗ Aᘁ)ᘁ)) ▷ d1 ≫ (𝟙_ C) ◁ e₁.hom := by
    rw [whisker_exchange]
  have hx_c : (𝟙_ C) ◁ e₁.hom ≫ η_ A (Aᘁ) ▷ (𝟙_ C) =
      η_ A (Aᘁ) ▷ d1 ≫ (A ⊗ Aᘁ) ◁ e₁.hom := by
    rw [whisker_exchange]
  calc
    (rightDualTensorIso A (Aᘁ : C)).inv ≫
        ((ρ_ ((A ⊗ Aᘁ)ᘁ)).inv ≫
          ((A ⊗ Aᘁ)ᘁ) ◁
            @coevaluation C _ _ (𝟙_ C) d1 (RightRigidCategory.rightDual (𝟙_ C)).exact ≫
          ((A ⊗ Aᘁ)ᘁ) ◁ η_ A (Aᘁ) ▷ d1 ≫
          (α_ ((A ⊗ Aᘁ)ᘁ) (A ⊗ Aᘁ) d1).inv ≫
          ε_ (A ⊗ Aᘁ) ((A ⊗ Aᘁ)ᘁ) ▷ d1 ≫
          (λ_ d1).hom) ≫ e₁.hom
      = 𝟙 _ ⊗≫ ((rightDualTensorIso A (Aᘁ : C)).inv ▷ (𝟙_ C) ≫
          ((A ⊗ Aᘁ)ᘁ) ◁
            (@coevaluation C _ _ (𝟙_ C) d1 (RightRigidCategory.rightDual (𝟙_ C)).exact ≫
              η_ A (Aᘁ) ▷ d1)) ⊗≫
          ε_ (A ⊗ Aᘁ) ((A ⊗ Aᘁ)ᘁ) ▷ d1 ⊗≫ (𝟙_ C) ◁ e₁.hom ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (((Aᘁ : C)ᘁ : C) ⊗ (Aᘁ : C)) ◁
          (@coevaluation C _ _ (𝟙_ C) d1 (RightRigidCategory.rightDual (𝟙_ C)).exact ≫
            η_ A (Aᘁ) ▷ d1) ⊗≫
          (((rightDualTensorIso A (Aᘁ : C)).inv ▷ (A ⊗ Aᘁ) ≫
            ε_ (A ⊗ Aᘁ) ((A ⊗ Aᘁ)ᘁ)) ▷ d1 ≫ (𝟙_ C) ◁ e₁.hom) ⊗≫ 𝟙 _ := by
        rw [hx_a]; monoidal
    _ = 𝟙 _ ⊗≫ (((Aᘁ : C)ᘁ : C) ⊗ (Aᘁ : C)) ◁
          @coevaluation C _ _ (𝟙_ C) d1 (RightRigidCategory.rightDual (𝟙_ C)).exact ⊗≫
          (((Aᘁ : C)ᘁ : C) ⊗ (Aᘁ : C)) ◁
            (η_ A (Aᘁ) ▷ d1 ≫ (A ⊗ Aᘁ) ◁ e₁.hom) ⊗≫
          ((rightDualTensorIso A (Aᘁ : C)).inv ▷ (A ⊗ Aᘁ) ≫
            ε_ (A ⊗ Aᘁ) ((A ⊗ Aᘁ)ᘁ)) ▷ (𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [← hx_b]; monoidal
    _ = 𝟙 _ ⊗≫ (((Aᘁ : C)ᘁ : C) ⊗ (Aᘁ : C)) ◁
          (@coevaluation C _ _ (𝟙_ C) d1 (RightRigidCategory.rightDual (𝟙_ C)).exact ≫
            (𝟙_ C) ◁ e₁.hom) ⊗≫
          (((Aᘁ : C)ᘁ : C) ⊗ (Aᘁ : C)) ◁ η_ A (Aᘁ) ▷ (𝟙_ C) ⊗≫
          ((rightDualTensorIso A (Aᘁ : C)).inv ▷ (A ⊗ Aᘁ) ≫
            ε_ (A ⊗ Aᘁ) ((A ⊗ Aᘁ)ᘁ)) ▷ (𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [← hx_c]; monoidal
    _ = 𝟙 _ ⊗≫ ((Aᘁ : C)ᘁ : C) ◁ ((Aᘁ : C) ◁ η_ A (Aᘁ) ⊗≫
          ε_ A (Aᘁ) ▷ (Aᘁ : C)) ⊗≫ ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ) := by
        rw [hη, rightDualTensorIso_inv_evaluation A (Aᘁ : C)]; monoidal
    _ = ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ) := by
        rw [coevaluation_evaluation'']; monoidal

private lemma j_dual_inv (P : PivotalStructure C) (Z : C) :
    (P.j (Zᘁ)).hom ≫ ((P.j Z).hom)ᘁ = 𝟙 (Zᘁ) := by
  let d1 : C := @rightDual C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C))
  let d2 : C := @rightDual C _ _ d1 (RightRigidCategory.rightDual d1)
  let e₁ : d1 ≅ 𝟙_ C := rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
  let e₂ : d2 ⟶ 𝟙_ C :=
    (@rightAdjointMate C _ _ (𝟙_ C) d1 (RightRigidCategory.rightDual (𝟙_ C))
      (RightRigidCategory.rightDual d1) e₁.inv) ≫ e₁.hom
  have hju : (P.j (𝟙_ C)).hom ≫ e₂ = 𝟙 (𝟙_ C) := j_unit_eq P
  have hmate1 := mate_eval_eq Z
  have hmate2 := mate_coeval_eq (Zᘁ : C)
  have hev_eq :
      ((P.j (Zᘁ)).hom ⊗ₘ (P.j Z).hom) ≫ ε_ ((Zᘁ)ᘁ) (((Zᘁ)ᘁ)ᘁ) = ε_ Z (Zᘁ) := by
    have hnat := congrArg (· ≫ e₂) (P.j_natural (ε_ Z (Zᘁ)))
    simp only [Category.assoc, hju, Category.comp_id] at hnat
    have hdbl :
        (@rightAdjointMate C _ _ d1 (((Zᘁ : C) ⊗ Z)ᘁ) (RightRigidCategory.rightDual d1)
          (RightRigidCategory.rightDual (((Zᘁ : C) ⊗ Z)ᘁ))
          (@rightAdjointMate C _ _ ((Zᘁ : C) ⊗ Z) (𝟙_ C)
            (RightRigidCategory.rightDual ((Zᘁ : C) ⊗ Z))
            (RightRigidCategory.rightDual (𝟙_ C)) (ε_ Z (Zᘁ)))) ≫ e₂ =
        doubleRightDualTensorHom (Zᘁ) Z ≫ ε_ ((Zᘁ)ᘁ) (((Zᘁ)ᘁ)ᘁ) := by
      dsimp only [e₂, doubleRightDualTensorHom]
      rw [← Category.assoc, ← @comp_rightAdjointMate C _ _ (𝟙_ C) d1 (((Zᘁ : C) ⊗ Z)ᘁ)
          (RightRigidCategory.rightDual (𝟙_ C)) (RightRigidCategory.rightDual d1)
          (RightRigidCategory.rightDual (((Zᘁ : C) ⊗ Z)ᘁ))]
      rw [hmate1]
      rw [@comp_rightAdjointMate C _ _ (𝟙_ C) ((Zᘁ : C) ⊗ (Zᘁ)ᘁ) (((Zᘁ : C) ⊗ Z)ᘁ)
          (RightRigidCategory.rightDual (𝟙_ C))
          (RightRigidCategory.rightDual ((Zᘁ : C) ⊗ (Zᘁ)ᘁ))
          (RightRigidCategory.rightDual (((Zᘁ : C) ⊗ Z)ᘁ))]
      rw [Category.assoc, hmate2, Category.assoc]
    rw [hdbl, ← Category.assoc, P.j_tensor (Zᘁ) Z] at hnat
    exact hnat.symm
  have hcancel :
      ((P.j (Zᘁ)).hom ≫ ((P.j Z).hom)ᘁ) ▷ Z ≫ ε_ Z (Zᘁ) = (𝟙 (Zᘁ)) ▷ Z ≫ ε_ Z (Zᘁ) := by
    rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation (P.j Z).hom,
        ← Category.assoc, ← MonoidalCategory.tensorHom_def, hev_eq, id_whiskerRight,
        Category.id_comp]
  have htr := congrArg (tensorRightHomEquiv (Zᘁ) Z (Zᘁ) (𝟙_ C)) hcancel
  simp only [tensorRightHomEquiv_whiskerRight_comp_evaluation] at htr
  exact (cancel_mono (λ_ (Zᘁ)).inv).mp htr

private lemma catDim_rightDual_of_spherical (P : PivotalStructure C) (hsph : IsSpherical P)
    (Z : C) : catDim P (Zᘁ) = catDim P Z := by
  dsimp only [catDim]
  congr 1
  have hinv : (P.j (Zᘁ)).inv = ((P.j Z).hom)ᘁ := by
    calc
      (P.j (Zᘁ)).inv = (P.j (Zᘁ)).inv ≫ (P.j (Zᘁ)).hom ≫ ((P.j Z).hom)ᘁ := by
        rw [j_dual_inv P Z, Category.comp_id]
      _ = ((P.j Z).hom)ᘁ := by simp
  rw [hsph Z (𝟙 Z)]
  dsimp only [pivotalLeftTrace, pivotalRightTrace]
  rw [hinv, MonoidalCategory.whiskerLeft_id, Category.id_comp, id_whiskerRight, Category.id_comp]
  rw [coevaluation_comp_rightAdjointMate_assoc (P.j Z).hom]

/-! #### Section 2b: Realness and positivity of `globalDim P` for spherical fusion categories -/

private lemma catDim_conj_eq_rightDual (P : PivotalStructure C) (Z : C) :
    starRingEnd ℂ (catDim P Z) = catDim P (Zᘁ) := by
  let _ : Fintype (Irr C) := @Fintype.ofFinite (Irr C) hC.finite_irr
  let M : Irr C → Irr C → ℕ := fun W X => Module.finrank ℂ (W.out.1 ⟶ Z ⊗ X.out.1)
  have hsymm : ∀ W X : Irr C, M W X = Module.finrank ℂ (X.out.1 ⟶ (Zᘁ : C) ⊗ W.out.1) := by
    intro W X
    dsimp only [M]
    let e : ((Zᘁ : C) ⊗ W.out.1 ⟶ X.out.1) ≃ₗ[ℂ] (W.out.1 ⟶ Z ⊗ X.out.1) :=
      { toFun := tensorLeftHomEquiv W.out.1 Z (Zᘁ) X.out.1
        invFun := (tensorLeftHomEquiv W.out.1 Z (Zᘁ) X.out.1).symm
        left_inv := (tensorLeftHomEquiv W.out.1 Z (Zᘁ) X.out.1).left_inv
        right_inv := (tensorLeftHomEquiv W.out.1 Z (Zᘁ) X.out.1).right_inv
        map_add' := fun f g => by
          dsimp [tensorLeftHomEquiv]
          simp [MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add]
        map_smul' := fun r f => by
          dsimp [tensorLeftHomEquiv]
          simp [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul] }
    rw [← e.finrank_eq]
    obtain ⟨n, S, ι, π, hS, hιπ, hιπ0, hsum⟩ := hC.semisimple ((Zᘁ : C) ⊗ W.out.1)
    have _ : Simple X.out.1 := X.out.2
    exact (finrank_hom_symm_of_simple hC.hom_finite ι π hS hιπ hιπ0 hsum).symm
  have hcol : ∀ X : Irr C,
      ∑ W : Irr C, (M W X : ℂ) * catDim P W.out.1 = catDim P Z * catDim P X.out.1 := by
    intro X
    rw [← catDim_tensor P Z X.out.1, catDim_decomp P (Z ⊗ X.out.1)]
    rfl
  have hrow : ∀ W : Irr C,
      ∑ X : Irr C, (M W X : ℂ) * catDim P X.out.1 = catDim P (Zᘁ) * catDim P W.out.1 := by
    intro W
    calc
      ∑ X : Irr C, (M W X : ℂ) * catDim P X.out.1
        = ∑ X : Irr C, (Module.finrank ℂ (X.out.1 ⟶ (Zᘁ : C) ⊗ W.out.1) : ℂ) *
            catDim P X.out.1 :=
          Finset.sum_congr rfl fun X _ => by rw [hsymm W X]
      _ = catDim P ((Zᘁ : C) ⊗ W.out.1) := (catDim_decomp P ((Zᘁ : C) ⊗ W.out.1)).symm
      _ = catDim P (Zᘁ) * catDim P W.out.1 := catDim_tensor P (Zᘁ) W.out.1
  let normSq : ℂ := ∑ X : Irr C, starRingEnd ℂ (catDim P X.out.1) * catDim P X.out.1
  have hnorm_ne : normSq ≠ 0 := by
    let U₁ : Irr C := Quotient.mk (simpleIsoSetoid C) ⟨𝟙_ C, hC.simple_unit⟩
    obtain ⟨e₁⟩ : Nonempty (U₁.out.1 ≅ 𝟙_ C) := Quotient.exact (Quotient.out_eq U₁)
    have hre : (normSq).re ≥ 1 := by
      have hterm : ∀ X : Irr C,
          0 ≤ (starRingEnd ℂ (catDim P X.out.1) * catDim P X.out.1).re := by
        intro X
        rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
        nlinarith [sq_nonneg (catDim P X.out.1).re, sq_nonneg (catDim P X.out.1).im]
      have hU₁_val : (starRingEnd ℂ (catDim P U₁.out.1) * catDim P U₁.out.1).re = 1 := by
        rw [catDim_iso P e₁, catDim_unit P]
        simp
      calc
        (normSq).re = ∑ X : Irr C, (starRingEnd ℂ (catDim P X.out.1) * catDim P X.out.1).re := by
          simp [normSq]
        _ ≥ (starRingEnd ℂ (catDim P U₁.out.1) * catDim P U₁.out.1).re :=
          Finset.single_le_sum (fun X _ => hterm X) (Finset.mem_univ U₁)
        _ = 1 := hU₁_val
    intro h0
    rw [h0, Complex.zero_re] at hre
    linarith
  have hdouble : starRingEnd ℂ (catDim P Z) * normSq = catDim P (Zᘁ) * normSq := by
    calc
      starRingEnd ℂ (catDim P Z) * normSq
        = ∑ X : Irr C, starRingEnd ℂ (catDim P Z * catDim P X.out.1) * catDim P X.out.1 := by
          simp only [normSq, Finset.mul_sum, map_mul, mul_assoc]
      _ = ∑ X : Irr C, starRingEnd ℂ (∑ W : Irr C, (M W X : ℂ) * catDim P W.out.1) *
            catDim P X.out.1 :=
          Finset.sum_congr rfl fun X _ => by rw [hcol X]
      _ = ∑ X : Irr C, ∑ W : Irr C, (M W X : ℂ) * starRingEnd ℂ (catDim P W.out.1) *
            catDim P X.out.1 := by
          refine Finset.sum_congr rfl fun X _ => ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun W _ => ?_
          rw [map_mul, map_natCast]
      _ = ∑ W : Irr C, starRingEnd ℂ (catDim P W.out.1) *
            ∑ X : Irr C, (M W X : ℂ) * catDim P X.out.1 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun W _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun X _ => by ring
      _ = ∑ W : Irr C, starRingEnd ℂ (catDim P W.out.1) *
            (catDim P (Zᘁ) * catDim P W.out.1) :=
          Finset.sum_congr rfl fun W _ => by rw [hrow W]
      _ = catDim P (Zᘁ) * normSq := by
          simp only [normSq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun W _ => by ring
  exact mul_right_cancel₀ hnorm_ne hdouble

private lemma globalDim_ne_zero (P : PivotalStructure C) (hsph : IsSpherical P) :
    globalDim P ≠ 0 := by
  let _ : Fintype (Irr C) := @Fintype.ofFinite (Irr C) hC.finite_irr
  have hreal : ∀ Z : C, (catDim P Z).im = 0 := by
    intro Z
    have h := catDim_conj_eq_rightDual P Z
    rw [catDim_rightDual_of_spherical P hsph Z] at h
    exact Complex.conj_eq_iff_im.mp h
  let U₁ : Irr C := Quotient.mk (simpleIsoSetoid C) ⟨𝟙_ C, hC.simple_unit⟩
  obtain ⟨e₁⟩ : Nonempty (U₁.out.1 ≅ 𝟙_ C) := Quotient.exact (Quotient.out_eq U₁)
  have hre : (globalDim P).re ≥ 1 := by
    have hterm : ∀ S : Irr C, 0 ≤ ((catDim P S.out.1) ^ 2).re := by
      intro S
      rw [sq, Complex.mul_re, hreal S.out.1]
      nlinarith [sq_nonneg (catDim P S.out.1).re]
    have hU₁_val : ((catDim P U₁.out.1) ^ 2).re = 1 := by
      rw [catDim_iso P e₁, catDim_unit P]
      simp
    calc
      (globalDim P).re = ∑ S : Irr C, ((catDim P S.out.1) ^ 2).re := by
        change (∑ S : Irr C, (catDim P S.out.1) ^ 2).re = _
        simp
      _ ≥ ((catDim P U₁.out.1) ^ 2).re :=
        Finset.single_le_sum (fun S _ => hterm S) (Finset.mem_univ U₁)
      _ = 1 := hU₁_val
  intro h0
  rw [h0, Complex.zero_re] at hre
  linarith

end FusionPivotal

/-! #### Section 3: Monoidal and pivotal functors preserve duals and traces -/

section MonoidalDuals

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
  [MonoidalCategory C] [MonoidalCategory D] [RigidCategory C] [RigidCategory D]

private lemma mapRightDual_spec (F : C ⥤ D) [F.Monoidal] (X : C) :
    (mapRightDualHom F X ≫ mapRightDualInv F X = 𝟙 (F.obj (Xᘁ))) ∧
    (mapRightDualInv F X ≫ mapRightDualHom F X = 𝟙 ((F.obj X)ᘁ)) ∧
    (mapRightDualHom F X ▷ F.obj X ≫ ε_ (F.obj X) ((F.obj X)ᘁ) =
      Functor.LaxMonoidal.μ F (Xᘁ) X ≫ F.map (ε_ X (Xᘁ)) ≫ Functor.OplaxMonoidal.η F) ∧
    (η_ (F.obj X) ((F.obj X)ᘁ) ≫ F.obj X ◁ mapRightDualInv F X =
      Functor.LaxMonoidal.ε F ≫ F.map (η_ X (Xᘁ)) ≫ Functor.OplaxMonoidal.δ F X (Xᘁ)) ∧
    ((Functor.LaxMonoidal.ε F ≫ F.map (η_ X (Xᘁ)) ≫ Functor.OplaxMonoidal.δ F X (Xᘁ)) ▷ F.obj X ⊗≫
      F.obj X ◁ (Functor.LaxMonoidal.μ F (Xᘁ) X ≫ F.map (ε_ X (Xᘁ)) ≫ Functor.OplaxMonoidal.η F) =
      ⊗𝟙.hom) := by
  let ep : ExactPairing (F.obj X) (F.obj (Xᘁ)) :=
    { coevaluation' :=
        Functor.LaxMonoidal.ε F ≫ F.map (η_ X (Xᘁ)) ≫ Functor.OplaxMonoidal.δ F X (Xᘁ)
      evaluation' :=
        Functor.LaxMonoidal.μ F (Xᘁ) X ≫ F.map (ε_ X (Xᘁ)) ≫ Functor.OplaxMonoidal.η F
      coevaluation_evaluation' := by
        have hC := congrArg F.map (ExactPairing.coevaluation_evaluation X (Xᘁ))
        simp only [Functor.map_comp] at hC
        have h1 : F.obj (Xᘁ) ◁ Functor.LaxMonoidal.ε F =
            (ρ_ (F.obj (Xᘁ))).hom ≫ F.map (ρ_ (Xᘁ)).inv ≫
              Functor.OplaxMonoidal.δ F (Xᘁ) (𝟙_ C) := by
          rw [Functor.LaxMonoidal.right_unitality F (Xᘁ), Category.assoc, Category.assoc,
              ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id, Category.id_comp,
              Functor.Monoidal.μ_δ, Category.comp_id]
        have h2 : Functor.OplaxMonoidal.η F ▷ F.obj (Xᘁ) =
            Functor.LaxMonoidal.μ F (𝟙_ C) (Xᘁ) ≫ F.map (λ_ (Xᘁ)).hom ≫
              (λ_ (F.obj (Xᘁ))).inv := by
          rw [Functor.OplaxMonoidal.left_unitality F (Xᘁ), ← F.map_comp_assoc, Iso.hom_inv_id,
              F.map_id, Category.id_comp, Functor.Monoidal.μ_δ_assoc]
        calc
          F.obj (Xᘁ) ◁ (Functor.LaxMonoidal.ε F ≫ F.map (η_ X (Xᘁ)) ≫
              Functor.OplaxMonoidal.δ F X (Xᘁ)) ≫
              (α_ (F.obj (Xᘁ)) (F.obj X) (F.obj (Xᘁ))).inv ≫
              (Functor.LaxMonoidal.μ F (Xᘁ) X ≫ F.map (ε_ X (Xᘁ)) ≫
                Functor.OplaxMonoidal.η F) ▷ F.obj (Xᘁ)
            = (ρ_ (F.obj (Xᘁ))).hom ≫ F.map (ρ_ (Xᘁ)).inv ≫
                (Functor.OplaxMonoidal.δ F (Xᘁ) (𝟙_ C) ≫ F.obj (Xᘁ) ◁ F.map (η_ X (Xᘁ))) ≫
                (F.obj (Xᘁ) ◁ Functor.OplaxMonoidal.δ F X (Xᘁ) ≫
                  (α_ (F.obj (Xᘁ)) (F.obj X) (F.obj (Xᘁ))).inv) ≫
                Functor.LaxMonoidal.μ F (Xᘁ) X ▷ F.obj (Xᘁ) ≫
                F.map (ε_ X (Xᘁ)) ▷ F.obj (Xᘁ) ≫
                Functor.LaxMonoidal.μ F (𝟙_ C) (Xᘁ) ≫
                F.map (λ_ (Xᘁ)).hom ≫ (λ_ (F.obj (Xᘁ))).inv := by
              simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
                h1, h2]
          _ = (ρ_ (F.obj (Xᘁ))).hom ≫ F.map (ρ_ (Xᘁ)).inv ≫
                F.map ((Xᘁ : C) ◁ η_ X (Xᘁ)) ≫
                (Functor.OplaxMonoidal.δ F (Xᘁ) (X ⊗ Xᘁ) ≫
                  F.obj (Xᘁ) ◁ Functor.OplaxMonoidal.δ F X (Xᘁ) ≫
                  (α_ (F.obj (Xᘁ)) (F.obj X) (F.obj (Xᘁ))).inv) ≫
                Functor.LaxMonoidal.μ F (Xᘁ) X ▷ F.obj (Xᘁ) ≫
                F.map (ε_ X (Xᘁ)) ▷ F.obj (Xᘁ) ≫
                Functor.LaxMonoidal.μ F (𝟙_ C) (Xᘁ) ≫
                F.map (λ_ (Xᘁ)).hom ≫ (λ_ (F.obj (Xᘁ))).inv := by
              rw [Functor.OplaxMonoidal.δ_natural_right]; simp only [Category.assoc]
          _ = (ρ_ (F.obj (Xᘁ))).hom ≫ F.map (ρ_ (Xᘁ)).inv ≫
                F.map ((Xᘁ : C) ◁ η_ X (Xᘁ)) ≫ F.map (α_ (Xᘁ) X (Xᘁ)).inv ≫
                Functor.OplaxMonoidal.δ F ((Xᘁ : C) ⊗ X) (Xᘁ) ≫
                (Functor.OplaxMonoidal.δ F (Xᘁ) X ▷ F.obj (Xᘁ) ≫
                  Functor.LaxMonoidal.μ F (Xᘁ) X ▷ F.obj (Xᘁ)) ≫
                F.map (ε_ X (Xᘁ)) ▷ F.obj (Xᘁ) ≫
                Functor.LaxMonoidal.μ F (𝟙_ C) (Xᘁ) ≫
                F.map (λ_ (Xᘁ)).hom ≫ (λ_ (F.obj (Xᘁ))).inv := by
              rw [Functor.OplaxMonoidal.associativity_inv]; simp only [Category.assoc]
          _ = (ρ_ (F.obj (Xᘁ))).hom ≫ F.map (ρ_ (Xᘁ)).inv ≫
                (F.map ((Xᘁ : C) ◁ η_ X (Xᘁ)) ≫ F.map (α_ (Xᘁ) X (Xᘁ)).inv ≫
                  F.map (ε_ X (Xᘁ) ▷ (Xᘁ : C))) ≫
                F.map (λ_ (Xᘁ)).hom ≫ (λ_ (F.obj (Xᘁ))).inv := by
              rw [Functor.Monoidal.whiskerRight_δ_μ, Category.id_comp,
                  Functor.LaxMonoidal.μ_natural_left_assoc, Functor.Monoidal.δ_μ_assoc]
              simp only [Category.assoc]
          _ = (ρ_ (F.obj (Xᘁ))).hom ≫ (λ_ (F.obj (Xᘁ))).inv := by
              rw [hC]
              simp only [Category.assoc]
              rw [← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp,
                  ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]
      evaluation_coevaluation' := by
        have hC := congrArg F.map (ExactPairing.evaluation_coevaluation X (Xᘁ))
        simp only [Functor.map_comp] at hC
        have h1 : Functor.LaxMonoidal.ε F ▷ F.obj X =
            (λ_ (F.obj X)).hom ≫ F.map (λ_ X).inv ≫ Functor.OplaxMonoidal.δ F (𝟙_ C) X := by
          rw [Functor.LaxMonoidal.left_unitality F X, Category.assoc, Category.assoc,
              ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id, Category.id_comp,
              Functor.Monoidal.μ_δ, Category.comp_id]
        have h2 : F.obj X ◁ Functor.OplaxMonoidal.η F =
            Functor.LaxMonoidal.μ F X (𝟙_ C) ≫ F.map (ρ_ X).hom ≫ (ρ_ (F.obj X)).inv := by
          rw [Functor.OplaxMonoidal.right_unitality F X, ← F.map_comp_assoc, Iso.hom_inv_id,
              F.map_id, Category.id_comp, Functor.Monoidal.μ_δ_assoc]
        calc
          (Functor.LaxMonoidal.ε F ≫ F.map (η_ X (Xᘁ)) ≫
              Functor.OplaxMonoidal.δ F X (Xᘁ)) ▷ F.obj X ≫
              (α_ (F.obj X) (F.obj (Xᘁ)) (F.obj X)).hom ≫
              F.obj X ◁ (Functor.LaxMonoidal.μ F (Xᘁ) X ≫ F.map (ε_ X (Xᘁ)) ≫
                Functor.OplaxMonoidal.η F)
            = (λ_ (F.obj X)).hom ≫ F.map (λ_ X).inv ≫
                (Functor.OplaxMonoidal.δ F (𝟙_ C) X ≫ F.map (η_ X (Xᘁ)) ▷ F.obj X) ≫
                (Functor.OplaxMonoidal.δ F X (Xᘁ) ▷ F.obj X ≫
                  (α_ (F.obj X) (F.obj (Xᘁ)) (F.obj X)).hom) ≫
                F.obj X ◁ Functor.LaxMonoidal.μ F (Xᘁ) X ≫
                F.obj X ◁ F.map (ε_ X (Xᘁ)) ≫
                Functor.LaxMonoidal.μ F X (𝟙_ C) ≫
                F.map (ρ_ X).hom ≫ (ρ_ (F.obj X)).inv := by
              simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
                h1, h2]
          _ = (λ_ (F.obj X)).hom ≫ F.map (λ_ X).inv ≫
                F.map (η_ X (Xᘁ) ▷ X) ≫
                (Functor.OplaxMonoidal.δ F (X ⊗ Xᘁ) X ≫
                  Functor.OplaxMonoidal.δ F X (Xᘁ) ▷ F.obj X ≫
                  (α_ (F.obj X) (F.obj (Xᘁ)) (F.obj X)).hom) ≫
                F.obj X ◁ Functor.LaxMonoidal.μ F (Xᘁ) X ≫
                F.obj X ◁ F.map (ε_ X (Xᘁ)) ≫
                Functor.LaxMonoidal.μ F X (𝟙_ C) ≫
                F.map (ρ_ X).hom ≫ (ρ_ (F.obj X)).inv := by
              rw [Functor.OplaxMonoidal.δ_natural_left]; simp only [Category.assoc]
          _ = (λ_ (F.obj X)).hom ≫ F.map (λ_ X).inv ≫
                F.map (η_ X (Xᘁ) ▷ X) ≫ F.map (α_ X (Xᘁ) X).hom ≫
                Functor.OplaxMonoidal.δ F X ((Xᘁ : C) ⊗ X) ≫
                (F.obj X ◁ Functor.OplaxMonoidal.δ F (Xᘁ) X ≫
                  F.obj X ◁ Functor.LaxMonoidal.μ F (Xᘁ) X) ≫
                F.obj X ◁ F.map (ε_ X (Xᘁ)) ≫
                Functor.LaxMonoidal.μ F X (𝟙_ C) ≫
                F.map (ρ_ X).hom ≫ (ρ_ (F.obj X)).inv := by
              rw [Functor.OplaxMonoidal.oplax_associativity]; simp only [Category.assoc]
          _ = (λ_ (F.obj X)).hom ≫ F.map (λ_ X).inv ≫
                (F.map (η_ X (Xᘁ) ▷ X) ≫ F.map (α_ X (Xᘁ) X).hom ≫
                  F.map (X ◁ ε_ X (Xᘁ))) ≫
                F.map (ρ_ X).hom ≫ (ρ_ (F.obj X)).inv := by
              rw [Functor.Monoidal.whiskerLeft_δ_μ, Category.id_comp,
                  Functor.LaxMonoidal.μ_natural_right_assoc, Functor.Monoidal.δ_μ_assoc]
              simp only [Category.assoc]
          _ = (λ_ (F.obj X)).hom ≫ (ρ_ (F.obj X)).inv := by
              rw [hC]
              simp only [Category.assoc]
              rw [← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp,
                  ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp] }
  let iso : F.obj (Xᘁ) ≅ (F.obj X)ᘁ :=
    rightDualIso ep (RightRigidCategory.rightDual (F.obj X)).exact
  have hhom : iso.hom = mapRightDualHom F X := by
    dsimp only [iso, rightDualIso, rightAdjointMate, mapRightDualHom, ep]
    simp only [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rfl
  have hinv : iso.inv = mapRightDualInv F X := by
    dsimp only [iso, rightDualIso, rightAdjointMate, mapRightDualInv, ep]
    simp only [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hhom, ← hinv, Iso.hom_inv_id]
  · rw [← hhom, ← hinv, Iso.inv_hom_id]
  · rw [← hhom]
    have h : iso.hom ▷ F.obj X ≫ ε_ (F.obj X) ((F.obj X)ᘁ) =
        F.obj (Xᘁ) ◁ 𝟙 (F.obj X) ≫
          (Functor.LaxMonoidal.μ F (Xᘁ) X ≫ F.map (ε_ X (Xᘁ)) ≫ Functor.OplaxMonoidal.η F) :=
      @rightAdjointMate_comp_evaluation D _ _ (F.obj X) (F.obj X)
        (RightRigidCategory.rightDual (F.obj X))
        (@HasRightDual.mk D _ _ (F.obj X) (F.obj (Xᘁ)) ep) (𝟙 (F.obj X))
    simpa only [MonoidalCategory.whiskerLeft_id, Category.id_comp] using h
  · rw [← hinv]
    have h : η_ (F.obj X) ((F.obj X)ᘁ) ≫ F.obj X ◁ iso.inv =
        (Functor.LaxMonoidal.ε F ≫ F.map (η_ X (Xᘁ)) ≫ Functor.OplaxMonoidal.δ F X (Xᘁ)) ≫
          𝟙 (F.obj X) ▷ F.obj (Xᘁ) :=
      @coevaluation_comp_rightAdjointMate D _ _ (F.obj X) (F.obj X)
        (@HasRightDual.mk D _ _ (F.obj X) (F.obj (Xᘁ)) ep)
        (RightRigidCategory.rightDual (F.obj X)) (𝟙 (F.obj X))
    simpa only [id_whiskerRight, Category.comp_id] using h
  · exact @ExactPairing.evaluation_coevaluation'' D _ _ (F.obj X) (F.obj (Xᘁ)) ep

private lemma mapRightDualHom_comp_inv (F : C ⥤ D) [F.Monoidal] (X : C) :
    mapRightDualHom F X ≫ mapRightDualInv F X = 𝟙 (F.obj (Xᘁ)) :=
  (mapRightDual_spec F X).1

private lemma mapRightDualHom_eval (F : C ⥤ D) [F.Monoidal] (X : C) :
    mapRightDualHom F X ▷ F.obj X ≫ ε_ (F.obj X) ((F.obj X)ᘁ) =
      Functor.LaxMonoidal.μ F (Xᘁ) X ≫ F.map (ε_ X (Xᘁ)) ≫ Functor.OplaxMonoidal.η F :=
  (mapRightDual_spec F X).2.2.1

private lemma mapRightDualInv_coeval (F : C ⥤ D) [F.Monoidal] (X : C) :
    η_ (F.obj X) ((F.obj X)ᘁ) ≫ F.obj X ◁ mapRightDualInv F X =
      Functor.LaxMonoidal.ε F ≫ F.map (η_ X (Xᘁ)) ≫ Functor.OplaxMonoidal.δ F X (Xᘁ) :=
  (mapRightDual_spec F X).2.2.2.1

private lemma mapRightDual_snake (F : C ⥤ D) [F.Monoidal] (X : C) :
    (Functor.LaxMonoidal.ε F ≫ F.map (η_ X (Xᘁ)) ≫ Functor.OplaxMonoidal.δ F X (Xᘁ)) ▷ F.obj X ⊗≫
      F.obj X ◁ (Functor.LaxMonoidal.μ F (Xᘁ) X ≫ F.map (ε_ X (Xᘁ)) ≫ Functor.OplaxMonoidal.η F) =
      ⊗𝟙.hom :=
  (mapRightDual_spec F X).2.2.2.2

private lemma pivotalFunctor_trace_eq (P_C : PivotalStructure C) (P_D : PivotalStructure D)
    (F : C ⥤ D) [F.Monoidal] (hpiv : IsPivotalFunctor P_C P_D F) (X : C)
    (e : F.obj X ⟶ F.obj X) :
    pivotalLeftTrace P_D e =
      Functor.LaxMonoidal.ε F ≫
        F.map (η_ (Xᘁ) ((Xᘁ)ᘁ) ≫ (Xᘁ) ◁ (P_C.j X).inv) ≫
        Functor.OplaxMonoidal.δ F (Xᘁ) X ≫
        F.obj (Xᘁ) ◁ e ≫
        Functor.LaxMonoidal.μ F (Xᘁ) X ≫
        F.map (ε_ X (Xᘁ)) ≫
        Functor.OplaxMonoidal.η F := by
  have hj_inv : (P_D.j (F.obj X)).inv =
      (mapRightDualHom F X)ᘁ ≫ mapRightDualInv F (Xᘁ) ≫ F.map (P_C.j X).inv := by
    have h1 : (P_D.j (F.obj X)).hom ≫
        ((mapRightDualHom F X)ᘁ ≫ mapRightDualInv F (Xᘁ) ≫ F.map (P_C.j X).inv) =
        𝟙 (F.obj X) := by
      rw [← hpiv X]
      dsimp only [mapDoubleRightDualHom]
      simp only [Category.assoc]
      rw [← comp_rightAdjointMate_assoc, mapRightDualHom_comp_inv, rightAdjointMate_id,
          Category.id_comp, ← Category.assoc (mapRightDualHom F (Xᘁ)), mapRightDualHom_comp_inv,
          Category.id_comp, ← F.map_comp, Iso.hom_inv_id, F.map_id]
    calc
      (P_D.j (F.obj X)).inv = (P_D.j (F.obj X)).inv ≫ (P_D.j (F.obj X)).hom ≫
          ((mapRightDualHom F X)ᘁ ≫ mapRightDualInv F (Xᘁ) ≫ F.map (P_C.j X).inv) := by
        rw [h1, Category.comp_id]
      _ = (mapRightDualHom F X)ᘁ ≫ mapRightDualInv F (Xᘁ) ≫ F.map (P_C.j X).inv := by simp
  dsimp only [pivotalLeftTrace]
  rw [hj_inv, MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc]
  rw [coevaluation_comp_rightAdjointMate_assoc (mapRightDualHom F X)]
  rw [← whisker_exchange_assoc, ← Category.assoc (η_ (F.obj (Xᘁ)) ((F.obj (Xᘁ))ᘁ)),
      mapRightDualInv_coeval F (Xᘁ)]
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, Functor.OplaxMonoidal.δ_natural_right_assoc,
      ← whisker_exchange_assoc, mapRightDualHom_eval F X]
  simp only [Functor.map_comp, Category.assoc]

private lemma pivotalFunctor_catDim_map
    [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusionCategory C]
    [Abelian D] [Linear ℂ D] [MonoidalPreadditive D] [MonoidalLinear ℂ D] [IsFusionCategory D]
    (P_C : PivotalStructure C) (P_D : PivotalStructure D)
    (F : C ⥤ D) [F.Monoidal] [F.Linear ℂ] (hpiv : IsPivotalFunctor P_C P_D F) (X : C) :
    catDim P_D (F.obj X) = catDim P_C X := by
  have htr : pivotalLeftTrace P_D (𝟙 (F.obj X)) =
      Functor.LaxMonoidal.ε F ≫ F.map (pivotalLeftTrace P_C (𝟙 X)) ≫ Functor.OplaxMonoidal.η F := by
    rw [pivotalFunctor_trace_eq P_C P_D F hpiv X (𝟙 (F.obj X))]
    dsimp only [pivotalLeftTrace]
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Functor.Monoidal.δ_μ_assoc,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
    simp only [Functor.map_comp, Category.assoc]
  have hspec : pivotalLeftTrace P_C (𝟙 X) = catDim P_C X • 𝟙 (𝟙_ C) := unitScalar_spec _
  dsimp only [catDim]
  rw [htr, hspec, Functor.Linear.map_smul, F.map_id, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Functor.Monoidal.ε_η, unitScalar_smul_id (C := D),
      unitScalar_smul_id (C := C)]

end MonoidalDuals

/-! #### Section 4: Explicit right adjoint `I : D ⥤ C` and projection isomorphism -/

section RightAdjoint

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
  [Abelian C] [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [hC : IsFusionCategory C]
  [Abelian D] [Linear ℂ D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D]
  [RigidCategory D] [hD : IsFusionCategory D]

/-- Existence of a `ℂ`-linear right adjoint `I : D ⥤ C` for any `ℂ`-linear additive functor
`F : C ⥤ D` between fusion categories over `ℂ`. -/
private lemma exists_linear_rightAdjoint (F : C ⥤ D) [F.Additive] [F.Linear ℂ] :
    ∃ (I : D ⥤ C) (_ : F ⊣ I), I.Linear ℂ := by
  let _ : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  let _ : Fintype (Irr C) := @Fintype.ofFinite (Irr C) hC.finite_irr
  let m : Irr C → D → ℕ := fun S Y => Module.finrank ℂ (F.obj S.out.1 ⟶ Y)
  let bas : ∀ (S : Irr C) (Y : D), Module.Basis (Fin (m S Y)) ℂ (F.obj S.out.1 ⟶ Y) :=
    fun S Y =>
      have _ : FiniteDimensional ℂ (F.obj S.out.1 ⟶ Y) := hD.hom_finite _ _
      Module.finBasis ℂ (F.obj S.out.1 ⟶ Y)
  let idx (Y : D) : Type u := Σ S : Irr C, Fin (m S Y)
  have hfin_idx : ∀ Y : D, Finite (idx Y) := fun Y => inferInstance
  let ftype_idx : ∀ Y : D, Fintype (idx Y) := fun Y => @Fintype.ofFinite (idx Y) (hfin_idx Y)
  have hbp : ∀ Y : D, HasBiproduct (fun p : idx Y => p.1.out.1) := fun Y =>
    have _ : Fintype (idx Y) := ftype_idx Y
    inferInstance
  let Iobj : D → C := fun Y =>
    @biproduct (idx Y) C _ _ (fun p : idx Y => p.1.out.1) (hbp Y)
  let counitApp : ∀ Y : D, F.obj (Iobj Y) ⟶ Y := fun Y =>
    @Finset.sum (idx Y) (F.obj (Iobj Y) ⟶ Y) _ (@Fintype.elems (idx Y) (ftype_idx Y))
      (fun p => F.map (@biproduct.π (idx Y) C _ _ (fun q : idx Y => q.1.out.1) (hbp Y) p) ≫
        bas p.1 Y p.2)
  -- For every `X : C` and `Y : D`, the linear map `g ↦ F.map g ≫ counitApp Y` is bijective.
  let phi (X : C) (Y : D) : (X ⟶ Iobj Y) →ₗ[ℂ] (F.obj X ⟶ Y) :=
    { toFun := fun g => F.map g ≫ counitApp Y
      map_add' := fun g₁ g₂ => by rw [F.map_add, Preadditive.add_comp]
      map_smul' := fun r g => by
        dsimp only [RingHom.id_apply]
        rw [Functor.Linear.map_smul, Linear.smul_comp] }
  have hbij_simple : ∀ (S : Irr C) (Y : D), Function.Bijective (phi S.out.1 Y) := by
    intro S Y
    let _ : Fintype (idx Y) := ftype_idx Y
    let _ : HasBiproduct (fun p : idx Y => p.1.out.1) := hbp Y
    have _ : Simple S.out.1 := S.out.2
    have hι_eval : ∀ k : Fin (m S Y),
        phi S.out.1 Y (biproduct.ι (fun p : idx Y => p.1.out.1) ⟨S, k⟩) = bas S Y k := by
      intro k
      dsimp only [phi, counitApp, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Preadditive.comp_sum]
      rw [Finset.sum_eq_single (⟨S, k⟩ : idx Y)]
      · rw [← F.map_comp_assoc, biproduct.ι_π_self, F.map_id, Category.id_comp]
      · intro p _ hp
        rw [← F.map_comp_assoc, biproduct.ι_π_ne _ hp.symm, F.map_zero, Limits.zero_comp]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hcoeff : ∀ g : S.out.1 ⟶ Iobj Y,
        ∃ c : Fin (m S Y) → ℂ,
          g = ∑ k : Fin (m S Y), c k • biproduct.ι (fun p : idx Y => p.1.out.1) ⟨S, k⟩ := by
      intro g
      have hc : ∀ k : Fin (m S Y),
          ∃ r : ℂ, g ≫ biproduct.π (fun p : idx Y => p.1.out.1) ⟨S, k⟩ = r • 𝟙 S.out.1 := by
        intro k
        have _ : FiniteDimensional ℂ (S.out.1 ⟶ S.out.1) := hC.hom_finite _ _
        obtain ⟨r, hr, _⟩ := simple_end_eq_smul_id
          (g ≫ biproduct.π (fun p : idx Y => p.1.out.1) ⟨S, k⟩)
        exact ⟨r, hr⟩
      choose c hc using hc
      refine ⟨c, ?_⟩
      apply biproduct.hom_ext
      intro p
      rw [Preadditive.sum_comp]
      by_cases hS : p.1 = S
      · cases p with
        | mk S' k' =>
          dsimp only at hS
          subst hS
          rw [Finset.sum_eq_single k']
          · rw [Linear.smul_comp, biproduct.ι_π_self, hc k']
          · intro k _ hkk'
            have hne : (⟨S', k⟩ : idx Y) ≠ ⟨S', k'⟩ :=
              fun h => hkk' (eq_of_heq (Sigma.mk.inj h).2)
            rw [Linear.smul_comp, biproduct.ι_π_ne _ hne, smul_zero]
          · intro h; exact (h (Finset.mem_univ k')).elim
      · have hnot : ¬ Nonempty (S.out.1 ≅ p.1.out.1) := by
          intro hiso
          apply hS
          have hq : Quotient.mk (simpleIsoSetoid C) S.out =
              Quotient.mk (simpleIsoSetoid C) p.1.out := Quotient.sound hiso
          have h1 : Quotient.mk (simpleIsoSetoid C) S.out = S := Quotient.out_eq S
          have h2 : Quotient.mk (simpleIsoSetoid C) p.1.out = p.1 := Quotient.out_eq p.1
          rw [h1, h2] at hq
          exact hq.symm
        have _ : Simple p.1.out.1 := p.1.out.2
        rw [hom_simple_eq_zero_of_not_iso hnot
          (g ≫ biproduct.π (fun q : idx Y => q.1.out.1) p)]
        symm
        apply Finset.sum_eq_zero
        intro k _
        have hne : (⟨S, k⟩ : idx Y) ≠ p := fun h => hS (by rw [← h])
        rw [Linear.smul_comp, biproduct.ι_π_ne _ hne, smul_zero]
    constructor
    · intro g₁ g₂ hEq
      have h0 : phi S.out.1 Y (g₁ - g₂) = 0 := by rw [map_sub, hEq, sub_self]
      obtain ⟨c, hc⟩ := hcoeff (g₁ - g₂)
      have hsum0 : ∑ k : Fin (m S Y), c k • bas S Y k = 0 := by
        rw [hc, map_sum] at h0
        simpa only [map_smul, hι_eval] using h0
      have hc0 : ∀ k, c k = 0 := by
        intro k
        have := (Fintype.linearIndependent_iff.mp (bas S Y).linearIndependent) c hsum0 k
        exact this
      have hdiff0 : g₁ - g₂ = 0 := by rw [hc]; simp [hc0]
      exact sub_eq_zero.mp hdiff0
    · intro f
      refine ⟨∑ k : Fin (m S Y), (bas S Y).repr f k •
        biproduct.ι (fun p : idx Y => p.1.out.1) ⟨S, k⟩, ?_⟩
      rw [map_sum]
      simp only [map_smul, hι_eval]
      exact (bas S Y).sum_repr f
  have hbij : ∀ (X : C) (Y : D), Function.Bijective (phi X Y) := by
    intro X Y
    obtain ⟨n, S, ι, π, hS, hιπ, hιπ0, hsum⟩ := hC.semisimple X
    have hbij_i : ∀ i : Fin n, Function.Bijective (phi (S i) Y) := by
      intro i
      let U : Irr C := Quotient.mk (simpleIsoSetoid C) ⟨S i, hS i⟩
      obtain ⟨e⟩ : Nonempty (U.out.1 ≅ S i) := Quotient.exact (Quotient.out_eq U)
      have hcomm : ∀ g : S i ⟶ Iobj Y,
          F.map e.hom ≫ phi (S i) Y g = phi U.out.1 Y (e.hom ≫ g) := by
        intro g
        dsimp only [phi, LinearMap.coe_mk, AddHom.coe_mk]
        rw [F.map_comp, Category.assoc]
      constructor
      · intro g₁ g₂ hEq
        have hEq' : phi U.out.1 Y (e.hom ≫ g₁) = phi U.out.1 Y (e.hom ≫ g₂) := by
          rw [← hcomm, ← hcomm, hEq]
        exact (cancel_epi e.hom).mp ((hbij_simple U Y).1 hEq')
      · intro f
        obtain ⟨g, hg⟩ := (hbij_simple U Y).2 (F.map e.hom ≫ f)
        refine ⟨e.inv ≫ g, ?_⟩
        apply (cancel_epi (F.map e.hom)).mp
        rw [hcomm, ← Category.assoc, e.hom_inv_id, Category.id_comp, hg]
    constructor
    · intro g₁ g₂ hEq
      have hcomp : ∀ i : Fin n, ι i ≫ g₁ = ι i ≫ g₂ := by
        intro i
        apply (hbij_i i).1
        dsimp only [phi, LinearMap.coe_mk, AddHom.coe_mk]
        rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc]
        exact congrArg (F.map (ι i) ≫ ·) hEq
      calc
        g₁ = (∑ i : Fin n, π i ≫ ι i) ≫ g₁ := by rw [hsum, Category.id_comp]
        _ = ∑ i : Fin n, π i ≫ (ι i ≫ g₁) := by simp [Preadditive.sum_comp, Category.assoc]
        _ = ∑ i : Fin n, π i ≫ (ι i ≫ g₂) := by simp [hcomp]
        _ = (∑ i : Fin n, π i ≫ ι i) ≫ g₂ := by simp [Preadditive.sum_comp, Category.assoc]
        _ = g₂ := by rw [hsum, Category.id_comp]
    · intro f
      have hex : ∀ i : Fin n, ∃ g : S i ⟶ Iobj Y, phi (S i) Y g = F.map (ι i) ≫ f :=
        fun i => (hbij_i i).2 (F.map (ι i) ≫ f)
      choose g hg using hex
      refine ⟨∑ i : Fin n, π i ≫ g i, ?_⟩
      dsimp only [phi]
      calc
        F.map (∑ i : Fin n, π i ≫ g i) ≫ counitApp Y
          = ∑ i : Fin n, F.map (π i) ≫ (F.map (g i) ≫ counitApp Y) := by
            simp [F.map_sum, F.map_comp, Preadditive.sum_comp, Category.assoc]
        _ = ∑ i : Fin n, F.map (π i) ≫ F.map (ι i) ≫ f := by
            refine Finset.sum_congr rfl fun i _ => ?_
            exact congrArg (F.map (π i) ≫ ·) (hg i)
        _ = F.map (∑ i : Fin n, π i ≫ ι i) ≫ f := by
            simp [F.map_sum, F.map_comp, Preadditive.sum_comp, Category.assoc]
        _ = f := by rw [hsum, F.map_id, Category.id_comp]
  let equivHom (X : C) (Y : D) : (F.obj X ⟶ Y) ≃ₗ[ℂ] (X ⟶ Iobj Y) :=
    (LinearEquiv.ofBijective (phi X Y) (hbij X Y)).symm
  have hequiv_symm : ∀ (X : C) (Y : D) (g : X ⟶ Iobj Y),
      (equivHom X Y).symm g = F.map g ≫ counitApp Y := fun _ _ _ => rfl
  let I : D ⥤ C :=
    { obj := Iobj
      map := fun {Y₁ Y₂} h => equivHom (Iobj Y₁) Y₂ (counitApp Y₁ ≫ h)
      map_id := fun Y => by
        apply (equivHom (Iobj Y) Y).symm.injective
        rw [LinearEquiv.symm_apply_apply, hequiv_symm, F.map_id, Category.id_comp, Category.comp_id]
      map_comp := fun {Y₁ Y₂ Y₃} h₁ h₂ => by
        apply (equivHom (Iobj Y₁) Y₃).symm.injective
        rw [LinearEquiv.symm_apply_apply, hequiv_symm, F.map_comp, Category.assoc]
        have h2 := LinearEquiv.symm_apply_apply (equivHom (Iobj Y₂) Y₃) (counitApp Y₂ ≫ h₂)
        have h1 := LinearEquiv.symm_apply_apply (equivHom (Iobj Y₁) Y₂) (counitApp Y₁ ≫ h₁)
        rw [hequiv_symm] at h1 h2
        rw [h2, ← Category.assoc (F.map ((equivHom (Iobj Y₁) Y₂) (counitApp Y₁ ≫ h₁))), h1,
            Category.assoc] }
  let adj : F ⊣ I :=
    Adjunction.mkOfHomEquiv
      { homEquiv := fun X Y => (equivHom X Y).toEquiv
        homEquiv_naturality_left_symm := fun {X' X Y} f g => by
          change F.map (f ≫ g) ≫ counitApp Y = F.map f ≫ F.map g ≫ counitApp Y
          rw [F.map_comp, Category.assoc]
        homEquiv_naturality_right := fun {X Y Y'} f g => by
          apply (equivHom X Y').symm.injective
          dsimp only [LinearEquiv.coe_toEquiv]
          rw [LinearEquiv.symm_apply_apply, hequiv_symm, F.map_comp, Category.assoc]
          have hg := LinearEquiv.symm_apply_apply (equivHom (Iobj Y) Y') (counitApp Y ≫ g)
          have hf := LinearEquiv.symm_apply_apply (equivHom X Y) f
          rw [hequiv_symm] at hf hg
          rw [hg, ← Category.assoc (F.map ((equivHom X Y) f)), hf] }
  have hIlin : I.Linear ℂ :=
    { map_smul := fun {Y₁ Y₂} r h => by
        dsimp only [I]
        rw [Linear.comp_smul, map_smul] }
  exact ⟨I, adj, hIlin⟩

end RightAdjoint

/-! #### Projection isomorphism `Z ⊗ I(W) ≅ I(F(Z) ⊗ W)` -/

section Projection

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
  [MonoidalCategory C] [MonoidalCategory D] [RigidCategory C] [RigidCategory D]
  (F : C ⥤ D) [F.Monoidal] (I : D ⥤ C) (adj : F ⊣ I)

private noncomputable def projHom (Z : C) (W : D) : Z ⊗ I.obj W ⟶ I.obj (F.obj Z ⊗ W) :=
  adj.homEquiv (Z ⊗ I.obj W) (F.obj Z ⊗ W)
    (Functor.OplaxMonoidal.δ F Z (I.obj W) ≫ F.obj Z ◁ adj.counit.app W)

private noncomputable def projInv (Z : C) (W : D) : I.obj (F.obj Z ⊗ W) ⟶ Z ⊗ I.obj W :=
  tensorLeftHomEquiv (I.obj (F.obj Z ⊗ W)) Z (Zᘁ) (I.obj W)
    (adj.homEquiv ((Zᘁ : C) ⊗ I.obj (F.obj Z ⊗ W)) W
      (Functor.OplaxMonoidal.δ F (Zᘁ) (I.obj (F.obj Z ⊗ W)) ≫
        F.obj (Zᘁ) ◁ adj.counit.app (F.obj Z ⊗ W) ≫
        (α_ (F.obj (Zᘁ)) (F.obj Z) W).inv ≫
        (Functor.LaxMonoidal.μ F (Zᘁ) Z ≫ F.map (ε_ Z (Zᘁ)) ≫ Functor.OplaxMonoidal.η F) ▷ W ≫
        (λ_ W).hom))

omit [RigidCategory C] [RigidCategory D] in
private lemma projHom_symm (Z : C) (W : D) :
    (adj.homEquiv (Z ⊗ I.obj W) (F.obj Z ⊗ W)).symm (projHom F I adj Z W) =
      Functor.OplaxMonoidal.δ F Z (I.obj W) ≫ F.obj Z ◁ adj.counit.app W :=
  (adj.homEquiv _ _).symm_apply_apply _

omit [RigidCategory D] in
private lemma projHom_comp_projInv (Z : C) (W : D) :
    projHom F I adj Z W ≫ projInv F I adj Z W = 𝟙 (Z ⊗ I.obj W) := by
  apply (tensorLeftHomEquiv (Z ⊗ I.obj W) Z (Zᘁ) (I.obj W)).symm.injective
  rw [tensorLeftHomEquiv_symm_naturality]
  dsimp only [projInv]
  rw [Equiv.symm_apply_apply]
  apply (adj.homEquiv ((Zᘁ : C) ⊗ (Z ⊗ I.obj W)) W).symm.injective
  rw [adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
  have hL :
      F.map ((Zᘁ : C) ◁ projHom F I adj Z W) ≫
        Functor.OplaxMonoidal.δ F (Zᘁ) (I.obj (F.obj Z ⊗ W)) ≫
        F.obj (Zᘁ) ◁ adj.counit.app (F.obj Z ⊗ W) =
      Functor.OplaxMonoidal.δ F (Zᘁ) (Z ⊗ I.obj W) ≫
        F.obj (Zᘁ) ◁ Functor.OplaxMonoidal.δ F Z (I.obj W) ≫
        F.obj (Zᘁ) ◁ F.obj Z ◁ adj.counit.app W := by
    rw [← Functor.OplaxMonoidal.δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp]
    have h := projHom_symm F I adj Z W
    rw [Adjunction.homEquiv_counit] at h
    rw [h, MonoidalCategory.whiskerLeft_comp]
  have hR :
      (adj.homEquiv ((Zᘁ : C) ⊗ (Z ⊗ I.obj W)) W).symm
        ((tensorLeftHomEquiv (Z ⊗ I.obj W) Z (Zᘁ) (I.obj W)).symm (𝟙 (Z ⊗ I.obj W))) =
      F.map ((α_ (Zᘁ) Z (I.obj W)).inv ≫ ε_ Z (Zᘁ) ▷ I.obj W ≫ (λ_ (I.obj W)).hom) ≫
        adj.counit.app W := by
    simp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk, Adjunction.homEquiv_counit,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have hL' := congrArg (· ≫ (α_ (F.obj (Zᘁ)) (F.obj Z) W).inv ≫
      (Functor.LaxMonoidal.μ F (Zᘁ) Z ≫ F.map (ε_ Z (Zᘁ)) ≫ Functor.OplaxMonoidal.η F) ▷ W ≫
      (λ_ W).hom) hL
  simp only [Category.assoc] at hL'
  rw [hR, hL']
  dsimp only [Functor.id_obj]
  rw [MonoidalCategory.associator_inv_naturality_right_assoc,
      Functor.OplaxMonoidal.associativity_inv_assoc,
      ← whisker_exchange_assoc]
  simp only [comp_whiskerRight, Category.assoc]
  rw [Functor.Monoidal.whiskerRight_δ_μ_assoc,
      whisker_exchange_assoc,
      Functor.OplaxMonoidal.δ_natural_left_assoc]
  simp only [Functor.map_comp, Category.assoc]
  have h3 :
      Functor.OplaxMonoidal.δ F (𝟙_ C) (I.obj W) ≫
        (F.obj (𝟙_ C) ◁ adj.counit.app W ≫ Functor.OplaxMonoidal.η F ▷ W) ≫ (λ_ W).hom =
      F.map (λ_ (I.obj W)).hom ≫ adj.counit.app W := by
    dsimp only [Functor.id_obj]
    rw [whisker_exchange]
    simp only [Category.assoc]
    rw [MonoidalCategory.leftUnitor_naturality,
        Functor.OplaxMonoidal.left_unitality_hom_assoc]
  calc
    F.map (α_ (Zᘁ) Z (I.obj W)).inv ≫
        F.map (ε_ Z (Zᘁ) ▷ I.obj W) ≫
        Functor.OplaxMonoidal.δ F (𝟙_ C) (I.obj W) ≫
        F.obj (𝟙_ C) ◁ adj.counit.app W ≫
        Functor.OplaxMonoidal.η F ▷ W ≫ (λ_ W).hom
      = F.map (α_ (Zᘁ) Z (I.obj W)).inv ≫
          F.map (ε_ Z (Zᘁ) ▷ I.obj W) ≫
          (Functor.OplaxMonoidal.δ F (𝟙_ C) (I.obj W) ≫
            (F.obj (𝟙_ C) ◁ adj.counit.app W ≫ Functor.OplaxMonoidal.η F ▷ W) ≫
            (λ_ W).hom) := by
        simp only [Category.assoc]
    _ = F.map (α_ (Zᘁ) Z (I.obj W)).inv ≫
          F.map (ε_ Z (Zᘁ) ▷ I.obj W) ≫
          F.map (λ_ (I.obj W)).hom ≫ adj.counit.app W := by
        rw [h3]

private lemma projInv_comp_projHom (Z : C) (W : D) :
    projInv F I adj Z W ≫ projHom F I adj Z W = 𝟙 (I.obj (F.obj Z ⊗ W)) := by
  apply (adj.homEquiv (I.obj (F.obj Z ⊗ W)) (F.obj Z ⊗ W)).symm.injective
  rw [adj.homEquiv_naturality_left_symm, projHom_symm]
  have hR : (adj.homEquiv (I.obj (F.obj Z ⊗ W)) (F.obj Z ⊗ W)).symm (𝟙 (I.obj (F.obj Z ⊗ W))) =
      adj.counit.app (F.obj Z ⊗ W) := by
    rw [Adjunction.homEquiv_counit, F.map_id, Category.id_comp]
  rw [hR]
  dsimp only [projInv, tensorLeftHomEquiv, Equiv.coe_fn_mk]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.OplaxMonoidal.δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp]
  have hEq :
      F.map (adj.homEquiv ((Zᘁ : C) ⊗ I.obj (F.obj Z ⊗ W)) W
        (Functor.OplaxMonoidal.δ F (Zᘁ) (I.obj (F.obj Z ⊗ W)) ≫
          F.obj (Zᘁ) ◁ adj.counit.app (F.obj Z ⊗ W) ≫
          (α_ (F.obj (Zᘁ)) (F.obj Z) W).inv ≫
          (Functor.LaxMonoidal.μ F (Zᘁ) Z ≫ F.map (ε_ Z (Zᘁ)) ≫
            Functor.OplaxMonoidal.η F) ▷ W ≫
          (λ_ W).hom)) ≫ adj.counit.app W =
      Functor.OplaxMonoidal.δ F (Zᘁ) (I.obj (F.obj Z ⊗ W)) ≫
        F.obj (Zᘁ) ◁ adj.counit.app (F.obj Z ⊗ W) ≫
        (α_ (F.obj (Zᘁ)) (F.obj Z) W).inv ≫
        (Functor.LaxMonoidal.μ F (Zᘁ) Z ≫ F.map (ε_ Z (Zᘁ)) ≫
          Functor.OplaxMonoidal.η F) ▷ W ≫
        (λ_ W).hom := by
    have := (adj.homEquiv ((Zᘁ : C) ⊗ I.obj (F.obj Z ⊗ W)) W).symm_apply_apply
      (Functor.OplaxMonoidal.δ F (Zᘁ) (I.obj (F.obj Z ⊗ W)) ≫
        F.obj (Zᘁ) ◁ adj.counit.app (F.obj Z ⊗ W) ≫
        (α_ (F.obj (Zᘁ)) (F.obj Z) W).inv ≫
        (Functor.LaxMonoidal.μ F (Zᘁ) Z ≫ F.map (ε_ Z (Zᘁ)) ≫
          Functor.OplaxMonoidal.η F) ▷ W ≫
        (λ_ W).hom)
    rwa [Adjunction.homEquiv_counit] at this
  rw [hEq]
  -- Now use the snake identity `mapRightDual_snake F Z`!
  let coeval : 𝟙_ D ⟶ F.obj Z ⊗ F.obj (Zᘁ) :=
    Functor.LaxMonoidal.ε F ≫ F.map (η_ Z (Zᘁ)) ≫ Functor.OplaxMonoidal.δ F Z (Zᘁ)
  let eval : F.obj (Zᘁ) ⊗ F.obj Z ⟶ 𝟙_ D :=
    Functor.LaxMonoidal.μ F (Zᘁ) Z ≫ F.map (ε_ Z (Zᘁ)) ≫ Functor.OplaxMonoidal.η F
  have hsnake : coeval ▷ F.obj Z ⊗≫ F.obj Z ◁ eval = ⊗𝟙.hom := mapRightDual_snake F Z
  have hstep1 :
      F.map (λ_ (I.obj (F.obj Z ⊗ W))).inv ≫
        F.map (η_ Z (Zᘁ) ▷ I.obj (F.obj Z ⊗ W)) ≫
        F.map (α_ Z (Zᘁ) (I.obj (F.obj Z ⊗ W))).hom ≫
        Functor.OplaxMonoidal.δ F Z ((Zᘁ : C) ⊗ I.obj (F.obj Z ⊗ W)) ≫
        F.obj Z ◁ Functor.OplaxMonoidal.δ F (Zᘁ) (I.obj (F.obj Z ⊗ W)) =
      (λ_ (F.obj (I.obj (F.obj Z ⊗ W)))).inv ≫
        coeval ▷ F.obj (I.obj (F.obj Z ⊗ W)) ≫
        (α_ (F.obj Z) (F.obj (Zᘁ)) (F.obj (I.obj (F.obj Z ⊗ W)))).hom := by
    rw [← Functor.OplaxMonoidal.oplax_associativity]
    rw [← Functor.OplaxMonoidal.δ_natural_left_assoc]
    have hlam :
        F.map (λ_ (I.obj (F.obj Z ⊗ W))).inv ≫ Functor.OplaxMonoidal.δ F (𝟙_ C) _ =
        (λ_ (F.obj (I.obj (F.obj Z ⊗ W)))).inv ≫
          Functor.LaxMonoidal.ε F ▷ F.obj (I.obj (F.obj Z ⊗ W)) := by
      rw [← Functor.LaxMonoidal.left_unitality_inv_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
    rw [← Category.assoc (F.map (λ_ _).inv), hlam]
    simp only [coeval, comp_whiskerRight, Category.assoc]
  have hstep1' := congrArg (· ≫ F.obj Z ◁ F.obj (Zᘁ) ◁ adj.counit.app (F.obj Z ⊗ W) ≫
      F.obj Z ◁ (α_ (F.obj (Zᘁ)) (F.obj Z) W).inv ≫
      F.obj Z ◁ eval ▷ W ≫ F.obj Z ◁ (λ_ W).hom) hstep1
  simp only [Category.assoc] at hstep1'
  simp only [MonoidalCategory.whiskerLeft_comp]
  rw [hstep1']
  let c : F.obj (I.obj (F.obj Z ⊗ W)) ⟶ F.obj Z ⊗ W := adj.counit.app (F.obj Z ⊗ W)
  change
    (λ_ (F.obj (I.obj (F.obj Z ⊗ W)))).inv ≫
        coeval ▷ F.obj (I.obj (F.obj Z ⊗ W)) ≫
        (α_ (F.obj Z) (F.obj (Zᘁ)) (F.obj (I.obj (F.obj Z ⊗ W)))).hom ≫
        F.obj Z ◁ F.obj (Zᘁ) ◁ c ≫
        F.obj Z ◁ (α_ (F.obj (Zᘁ)) (F.obj Z) W).inv ≫
        F.obj Z ◁ eval ▷ W ≫
        F.obj Z ◁ (λ_ W).hom = c
  calc
    (λ_ (F.obj (I.obj (F.obj Z ⊗ W)))).inv ≫
        coeval ▷ F.obj (I.obj (F.obj Z ⊗ W)) ≫
        (α_ (F.obj Z) (F.obj (Zᘁ)) (F.obj (I.obj (F.obj Z ⊗ W)))).hom ≫
        F.obj Z ◁ F.obj (Zᘁ) ◁ c ≫
        F.obj Z ◁ (α_ (F.obj (Zᘁ)) (F.obj Z) W).inv ≫
        F.obj Z ◁ eval ▷ W ≫
        F.obj Z ◁ (λ_ W).hom
      = 𝟙 _ ⊗≫ (coeval ▷ F.obj (I.obj (F.obj Z ⊗ W)) ≫
          (F.obj Z ⊗ F.obj (Zᘁ)) ◁ c) ⊗≫
          F.obj Z ◁ eval ▷ W ⊗≫ 𝟙 _ := by
        monoidal
    _ = c ⊗≫ (coeval ▷ F.obj Z ⊗≫ F.obj Z ◁ eval) ▷ W ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = c := by
        rw [hsnake]; monoidal

private noncomputable def projIso (Z : C) (W : D) : Z ⊗ I.obj W ≅ I.obj (F.obj Z ⊗ W) where
  hom := projHom F I adj Z W
  inv := projInv F I adj Z W
  hom_inv_id := projHom_comp_projInv F I adj Z W
  inv_hom_id := projInv_comp_projHom F I adj Z W

omit [RigidCategory C] [RigidCategory D] in
private lemma projHom_natural_left {Z₁ Z₂ : C} (f : Z₁ ⟶ Z₂) (W : D) :
    f ▷ I.obj W ≫ projHom F I adj Z₂ W = projHom F I adj Z₁ W ≫ I.map (F.map f ▷ W) := by
  apply (adj.homEquiv (Z₁ ⊗ I.obj W) (F.obj Z₂ ⊗ W)).symm.injective
  rw [adj.homEquiv_naturality_left_symm, adj.homEquiv_naturality_right_symm,
      projHom_symm, projHom_symm]
  rw [← Functor.OplaxMonoidal.δ_natural_left_assoc, ← whisker_exchange]
  simp only [Category.assoc, Functor.id_obj]

omit [RigidCategory C] [RigidCategory D] in
private lemma projHom_natural_right (Z : C) {W₁ W₂ : D} (g : W₁ ⟶ W₂) :
    Z ◁ I.map g ≫ projHom F I adj Z W₂ = projHom F I adj Z W₁ ≫ I.map (F.obj Z ◁ g) := by
  apply (adj.homEquiv (Z ⊗ I.obj W₁) (F.obj Z ⊗ W₂)).symm.injective
  rw [adj.homEquiv_naturality_left_symm, adj.homEquiv_naturality_right_symm,
      projHom_symm, projHom_symm]
  have hn : F.map (I.map g) ≫ adj.counit.app W₂ = adj.counit.app W₁ ≫ g :=
    adj.counit.naturality g
  rw [← Functor.OplaxMonoidal.δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp,
      hn, MonoidalCategory.whiskerLeft_comp, Category.assoc]

omit [RigidCategory C] [RigidCategory D] in
private lemma projHom_tensor (Z₁ Z₂ : C) (W : D) :
    (α_ Z₁ Z₂ (I.obj W)).hom ≫ Z₁ ◁ projHom F I adj Z₂ W ≫ projHom F I adj Z₁ (F.obj Z₂ ⊗ W) =
      projHom F I adj (Z₁ ⊗ Z₂) W ≫
        I.map (Functor.OplaxMonoidal.δ F Z₁ Z₂ ▷ W ≫ (α_ (F.obj Z₁) (F.obj Z₂) W).hom) := by
  apply (adj.homEquiv ((Z₁ ⊗ Z₂) ⊗ I.obj W) (F.obj Z₁ ⊗ (F.obj Z₂ ⊗ W))).symm.injective
  rw [adj.homEquiv_naturality_left_symm, adj.homEquiv_naturality_left_symm,
      adj.homEquiv_naturality_right_symm, projHom_symm, projHom_symm]
  rw [← Functor.OplaxMonoidal.δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp]
  have h := projHom_symm F I adj Z₂ W
  rw [Adjunction.homEquiv_counit] at h
  rw [h, MonoidalCategory.whiskerLeft_comp]
  have hassoc := congrArg (· ≫ F.obj Z₁ ◁ F.obj Z₂ ◁ adj.counit.app W)
    (Functor.OplaxMonoidal.oplax_associativity F Z₁ Z₂ (I.obj W))
  simp only [Category.assoc] at hassoc ⊢
  rw [← hassoc, ← MonoidalCategory.associator_naturality_right, ← whisker_exchange_assoc]
  dsimp only [Functor.id_obj]

omit [RigidCategory C] [RigidCategory D] in
private lemma projHom_unit (W : D) :
    projHom F I adj (𝟙_ C) W ≫ I.map (Functor.OplaxMonoidal.η F ▷ W ≫ (λ_ W).hom) =
      (λ_ (I.obj W)).hom := by
  apply (adj.homEquiv (𝟙_ C ⊗ I.obj W) W).symm.injective
  rw [adj.homEquiv_naturality_right_symm, projHom_symm, Adjunction.homEquiv_counit]
  dsimp only [Functor.id_obj]
  rw [Category.assoc, whisker_exchange_assoc,
      MonoidalCategory.leftUnitor_naturality,
      Functor.OplaxMonoidal.left_unitality_hom_assoc]

end Projection

/-! #### Section 5: Core theorem `catDim_I_eq` and final assembly -/

section MainProof

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
  [Abelian C] [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [hC : IsFusionCategory C]
  [Abelian D] [Linear ℂ D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D]
  [RigidCategory D] [hD : IsFusionCategory D]

private lemma catDim_I_eq
    (P_C : PivotalStructure C) (P_D : PivotalStructure D)
    (F : C ⥤ D) [F.Monoidal] [F.Linear ℂ] (hdom : IsDominant F)
    (hpiv : IsPivotalFunctor P_C P_D F)
    (I : D ⥤ C) (adj : F ⊣ I) [I.Linear ℂ] (T : Irr D) :
    catDim P_C (I.obj T.out.1) = catDim P_C (I.obj (𝟙_ D)) * catDim P_D T.out.1 := by
  have _ : Simple T.out.1 := T.out.2
  obtain ⟨X, ι, hmono⟩ := hdom T.out.1
  obtain ⟨n, S, ιS, πS, hS, _, _, hsum⟩ := hD.semisimple (F.obj X)
  obtain ⟨p, hιp⟩ := exists_retract_of_mono_simple ι ιS πS hS hsum
  let e : F.obj X ⟶ F.obj X := p ≫ ι
  have htr_e : pivotalLeftTrace P_D e = catDim P_D T.out.1 • 𝟙 (𝟙_ D) := by
    rw [pivotalLeftTrace_cyclic P_D p ι, hιp]
    exact unitScalar_spec (pivotalLeftTrace P_D (𝟙 T.out.1))
  let A : C := I.obj (𝟙_ D)
  let eTilde : X ⊗ A ⟶ X ⊗ A :=
    (projIso F I adj X (𝟙_ D)).hom ≫ I.map (e ▷ (𝟙_ D)) ≫ (projIso F I adj X (𝟙_ D)).inv
  -- Prove `partialLeftTrace P_C X A eTilde = catDim P_D T.out.1 • 𝟙 A` by applying `I.map`
  -- to `pivotalFunctor_trace_eq P_C P_D F hpiv X e` and conjugating by `projIso`!
  have hpt : partialLeftTrace P_C X A eTilde = catDim P_D T.out.1 • 𝟙 A := by
    let uIso : 𝟙_ C ⊗ A ≅ I.obj (F.obj (𝟙_ C) ⊗ 𝟙_ D) := projIso F I adj (𝟙_ C) (𝟙_ D)
    let xIso : X ⊗ A ≅ I.obj (F.obj X ⊗ 𝟙_ D) := projIso F I adj X (𝟙_ D)
    let x2Iso : ((Xᘁ : C) ⊗ X) ⊗ A ≅ I.obj (F.obj ((Xᘁ : C) ⊗ X) ⊗ 𝟙_ D) :=
      projIso F I adj ((Xᘁ : C) ⊗ X) (𝟙_ D)
    let x1Iso : (Xᘁ : C) ⊗ I.obj (F.obj X ⊗ 𝟙_ D) ≅ I.obj (F.obj (Xᘁ) ⊗ (F.obj X ⊗ 𝟙_ D)) :=
      projIso F I adj (Xᘁ) (F.obj X ⊗ 𝟙_ D)
    have hη_iso : uIso.hom ≫ I.map (Functor.OplaxMonoidal.η F ▷ (𝟙_ D) ≫ (λ_ (𝟙_ D)).hom) =
        (λ_ A).hom := projHom_unit F I adj (𝟙_ D)
    have hε_iso : (λ_ A).inv ≫ uIso.hom =
        I.map ((λ_ (𝟙_ D)).inv ≫ Functor.LaxMonoidal.ε F ▷ (𝟙_ D)) := by
      have hcomp :
          I.map ((λ_ (𝟙_ D)).inv ≫ Functor.LaxMonoidal.ε F ▷ (𝟙_ D)) ≫
            I.map (Functor.OplaxMonoidal.η F ▷ (𝟙_ D) ≫ (λ_ (𝟙_ D)).hom) = 𝟙 A := by
        rw [← I.map_comp]
        simp only [Category.assoc, Functor.Monoidal.whiskerRight_ε_η_assoc, Iso.inv_hom_id,
          I.map_id]
        rfl
      have hiso : IsIso (I.map (Functor.OplaxMonoidal.η F ▷ (𝟙_ D) ≫ (λ_ (𝟙_ D)).hom)) := by
        refine ⟨I.map ((λ_ (𝟙_ D)).inv ≫ Functor.LaxMonoidal.ε F ▷ (𝟙_ D)), ?_, hcomp⟩
        rw [← I.map_comp]
        simp only [Category.assoc, Iso.hom_inv_id_assoc, Functor.Monoidal.whiskerRight_η_ε,
          I.map_id]
      apply (cancel_mono (I.map (Functor.OplaxMonoidal.η F ▷ (𝟙_ D) ≫ (λ_ (𝟙_ D)).hom))).mp
      rw [Category.assoc, hη_iso, Iso.inv_hom_id, hcomp]
    have hcoev :
        (η_ (Xᘁ) ((Xᘁ)ᘁ) ≫ (Xᘁ) ◁ (P_C.j X).inv) ▷ A ≫ x2Iso.hom =
          uIso.hom ≫ I.map (F.map (η_ (Xᘁ) ((Xᘁ)ᘁ) ≫ (Xᘁ) ◁ (P_C.j X).inv) ▷ (𝟙_ D)) :=
      projHom_natural_left F I adj (η_ (Xᘁ) ((Xᘁ)ᘁ) ≫ (Xᘁ) ◁ (P_C.j X).inv) (𝟙_ D)
    have hev :
        ε_ X (Xᘁ) ▷ A ≫ uIso.hom = x2Iso.hom ≫ I.map (F.map (ε_ X (Xᘁ)) ▷ (𝟙_ D)) :=
      projHom_natural_left F I adj (ε_ X (Xᘁ)) (𝟙_ D)
    have hmid :
        (α_ (Xᘁ) X A).hom ≫ (Xᘁ) ◁ eTilde ≫ (α_ (Xᘁ) X A).inv ≫ x2Iso.hom =
          x2Iso.hom ≫ I.map ((Functor.OplaxMonoidal.δ F (Xᘁ) X ≫ F.obj (Xᘁ) ◁ e ≫
            Functor.LaxMonoidal.μ F (Xᘁ) X) ▷ (𝟙_ D)) := by
      have htens := projHom_tensor F I adj (Xᘁ) X (𝟙_ D)
      have hnatR := projHom_natural_right F I adj (Xᘁ) (e ▷ (𝟙_ D))
      have h1 :
          (α_ (Xᘁ) X A).hom ≫ (Xᘁ) ◁ eTilde ≫ (α_ (Xᘁ) X A).inv ≫ x2Iso.hom ≫
            I.map (Functor.OplaxMonoidal.δ F (Xᘁ) X ▷ (𝟙_ D) ≫
              (α_ (F.obj (Xᘁ)) (F.obj X) (𝟙_ D)).hom) =
          x2Iso.hom ≫ I.map (Functor.OplaxMonoidal.δ F (Xᘁ) X ▷ (𝟙_ D) ≫
            (α_ (F.obj (Xᘁ)) (F.obj X) (𝟙_ D)).hom ≫ F.obj (Xᘁ) ◁ (e ▷ (𝟙_ D))) := by
        dsimp only [x2Iso, xIso, x1Iso, eTilde, projIso, A]
        rw [← htens]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [Iso.inv_hom_id_assoc,
            ← MonoidalCategory.whiskerLeft_comp_assoc (Xᘁ) (projInv F I adj X (𝟙_ D)),
            projInv_comp_projHom, MonoidalCategory.whiskerLeft_id, Category.id_comp, hnatR]
        have htens' := congrArg (· ≫ I.map (F.obj (Xᘁ) ◁ (e ▷ (𝟙_ D)))) htens
        simp only [Category.assoc, ← I.map_comp] at htens'
        exact htens'
      have hiso2 : IsIso (I.map (Functor.OplaxMonoidal.δ F (Xᘁ) X ▷ (𝟙_ D) ≫
          (α_ (F.obj (Xᘁ)) (F.obj X) (𝟙_ D)).hom)) := by
        refine ⟨I.map ((α_ (F.obj (Xᘁ)) (F.obj X) (𝟙_ D)).inv ≫
          Functor.LaxMonoidal.μ F (Xᘁ) X ▷ (𝟙_ D)), ?_, ?_⟩
        · rw [← I.map_comp]
          simp only [Category.assoc, Iso.hom_inv_id_assoc, Functor.Monoidal.whiskerRight_δ_μ,
            I.map_id]
        · rw [← I.map_comp]
          simp only [Category.assoc, Functor.Monoidal.whiskerRight_μ_δ_assoc, Iso.inv_hom_id,
            I.map_id]
      apply (cancel_mono (I.map (Functor.OplaxMonoidal.δ F (Xᘁ) X ▷ (𝟙_ D) ≫
        (α_ (F.obj (Xᘁ)) (F.obj X) (𝟙_ D)).hom))).mp
      rw [Category.assoc, Category.assoc, Category.assoc, h1, Category.assoc, ← I.map_comp]
      congr 2
      simp only [comp_whiskerRight, Category.assoc, Functor.Monoidal.whiskerRight_μ_δ_assoc,
        MonoidalCategory.associator_naturality_middle]
    -- Now assemble `partialLeftTrace P_C X A eTilde`:
    dsimp only [partialLeftTrace]
    have htr_D := pivotalFunctor_trace_eq P_C P_D F hpiv X e
    rw [htr_e] at htr_D
    have htr_I := congrArg I.map htr_D
    rw [Functor.Linear.map_smul, I.map_id] at htr_I
    calc
      (λ_ A).inv ≫ (η_ (Xᘁ) ((Xᘁ)ᘁ) ≫ (Xᘁ) ◁ (P_C.j X).inv) ▷ A ≫
          (α_ (Xᘁ) X A).hom ≫ (Xᘁ) ◁ eTilde ≫ (α_ (Xᘁ) X A).inv ≫
          ε_ X (Xᘁ) ▷ A ≫ (λ_ A).hom
        = (λ_ A).inv ≫ (η_ (Xᘁ) ((Xᘁ)ᘁ) ≫ (Xᘁ) ◁ (P_C.j X).inv) ▷ A ≫
            (α_ (Xᘁ) X A).hom ≫ (Xᘁ) ◁ eTilde ≫ (α_ (Xᘁ) X A).inv ≫
            (ε_ X (Xᘁ) ▷ A ≫ uIso.hom) ≫
            I.map (Functor.OplaxMonoidal.η F ▷ (𝟙_ D) ≫ (λ_ (𝟙_ D)).hom) := by
          rw [← hη_iso]; simp only [Category.assoc]
      _ = (λ_ A).inv ≫ (η_ (Xᘁ) ((Xᘁ)ᘁ) ≫ (Xᘁ) ◁ (P_C.j X).inv) ▷ A ≫
            ((α_ (Xᘁ) X A).hom ≫ (Xᘁ) ◁ eTilde ≫ (α_ (Xᘁ) X A).inv ≫ x2Iso.hom) ≫
            I.map (F.map (ε_ X (Xᘁ)) ▷ (𝟙_ D)) ≫
            I.map (Functor.OplaxMonoidal.η F ▷ (𝟙_ D) ≫ (λ_ (𝟙_ D)).hom) := by
          rw [hev]; simp only [Category.assoc]
      _ = (λ_ A).inv ≫ ((η_ (Xᘁ) ((Xᘁ)ᘁ) ≫ (Xᘁ) ◁ (P_C.j X).inv) ▷ A ≫ x2Iso.hom) ≫
            I.map ((Functor.OplaxMonoidal.δ F (Xᘁ) X ≫ F.obj (Xᘁ) ◁ e ≫
              Functor.LaxMonoidal.μ F (Xᘁ) X) ▷ (𝟙_ D)) ≫
            I.map (F.map (ε_ X (Xᘁ)) ▷ (𝟙_ D)) ≫
            I.map (Functor.OplaxMonoidal.η F ▷ (𝟙_ D) ≫ (λ_ (𝟙_ D)).hom) := by
          rw [hmid]; simp only [Category.assoc]
      _ = ((λ_ A).inv ≫ uIso.hom) ≫
            I.map (F.map (η_ (Xᘁ) ((Xᘁ)ᘁ) ≫ (Xᘁ) ◁ (P_C.j X).inv) ▷ (𝟙_ D)) ≫
            I.map ((Functor.OplaxMonoidal.δ F (Xᘁ) X ≫ F.obj (Xᘁ) ◁ e ≫
              Functor.LaxMonoidal.μ F (Xᘁ) X) ▷ (𝟙_ D)) ≫
            I.map (F.map (ε_ X (Xᘁ)) ▷ (𝟙_ D)) ≫
            I.map (Functor.OplaxMonoidal.η F ▷ (𝟙_ D) ≫ (λ_ (𝟙_ D)).hom) := by
          rw [hcoev]; simp only [Category.assoc]
      _ = I.map ((λ_ (𝟙_ D)).inv ≫
            (Functor.LaxMonoidal.ε F ≫
              F.map (η_ (Xᘁ) ((Xᘁ)ᘁ) ≫ (Xᘁ) ◁ (P_C.j X).inv) ≫
              Functor.OplaxMonoidal.δ F (Xᘁ) X ≫ F.obj (Xᘁ) ◁ e ≫
              Functor.LaxMonoidal.μ F (Xᘁ) X ≫ F.map (ε_ X (Xᘁ)) ≫
              Functor.OplaxMonoidal.η F) ▷ (𝟙_ D) ≫
            (λ_ (𝟙_ D)).hom) := by
          rw [hε_iso]
          simp only [← I.map_comp, comp_whiskerRight, Category.assoc]
      _ = I.map (Functor.LaxMonoidal.ε F ≫
            F.map (η_ (Xᘁ) ((Xᘁ)ᘁ) ≫ (Xᘁ) ◁ (P_C.j X).inv) ≫
            Functor.OplaxMonoidal.δ F (Xᘁ) X ≫ F.obj (Xᘁ) ◁ e ≫
            Functor.LaxMonoidal.μ F (Xᘁ) X ≫ F.map (ε_ X (Xᘁ)) ≫
            Functor.OplaxMonoidal.η F) := by
          congr 1
          rw [MonoidalCategory.unitors_inv_equal, MonoidalCategory.unitors_equal,
            ← MonoidalCategory.rightUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
      _ = catDim P_D T.out.1 • 𝟙 A := htr_I.symm
  -- Take `pivotalLeftTrace P_C` of both sides!
  have htr_eq : pivotalLeftTrace P_C eTilde = catDim P_D T.out.1 • pivotalLeftTrace P_C (𝟙 A) := by
    rw [← pivotalLeftTrace_partialLeftTrace P_C X A eTilde, hpt, pivotalLeftTrace_smul]
  have htr_eTilde : pivotalLeftTrace P_C eTilde = pivotalLeftTrace P_C (𝟙 (I.obj T.out.1)) := by
    dsimp only [eTilde]
    rw [pivotalLeftTrace_iso_conj P_C (projIso F I adj X (𝟙_ D)) (I.map (e ▷ (𝟙_ D)))]
    have hρ : e ▷ (𝟙_ D) = (ρ_ (F.obj X)).hom ≫ e ≫ (ρ_ (F.obj X)).inv := by
      rw [← MonoidalCategory.rightUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hρ, I.map_comp, I.map_comp]
    have := pivotalLeftTrace_iso_conj P_C (I.mapIso (ρ_ (F.obj X))) (I.map e)
    dsimp only [Functor.mapIso_hom, Functor.mapIso_inv] at this
    rw [this]
    dsimp only [e]
    rw [I.map_comp, pivotalLeftTrace_cyclic P_C (I.map p) (I.map ι), ← I.map_comp, hιp, I.map_id]
  dsimp only [catDim]
  rw [← htr_eTilde, htr_eq, unitScalar_smul, mul_comm]
  rfl

end MainProof

private theorem solution_aux :
    ∀ (C D : Type u) [Category.{v} C] [Category.{v} D]
      [Abelian C] [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C]
      [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory C]
      [Abelian D] [Linear ℂ D] [MonoidalCategory D] [MonoidalPreadditive D]
      [MonoidalLinear ℂ D] [RigidCategory D] [IsFusionCategory D]
      (P_C : PivotalStructure C) (P_D : PivotalStructure D),
      IsSpherical P_C → IsSpherical P_D →
      ∀ (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear ℂ],
        IsDominant F → IsPivotalFunctor P_C P_D F →
        globalDim P_D ≠ 0 ∧
        ∀ T : Irr D,
          mapRegularCoeff P_C F T = (globalDim P_C / globalDim P_D) * catDim P_D T.out.1 := by
  intro C D _ _ _ _ _ _ _ _ hC _ _ _ _ _ _ hD P_C P_D _ hsphD F _ _ _ hdom hpiv
  refine ⟨globalDim_ne_zero P_D hsphD, ?_⟩
  obtain ⟨I, adj, hIlin⟩ := exists_linear_rightAdjoint F
  let _ : Fintype (Irr C) := @Fintype.ofFinite (Irr C) hC.finite_irr
  let _ : Fintype (Irr D) := @Fintype.ofFinite (Irr D) hD.finite_irr
  have hcoeff : ∀ T : Irr D,
      mapRegularCoeff P_C F T = catDim P_C (I.obj (𝟙_ D)) * catDim P_D T.out.1 := by
    intro T
    rw [← catDim_I_eq P_C P_D F hdom hpiv I adj T, catDim_decomp P_C (I.obj T.out.1)]
    change ∑ S : Irr C, catDim P_C S.out.1 *
        (Module.finrank ℂ (T.out.1 ⟶ F.obj S.out.1) : ℂ) =
      ∑ S : Irr C, (Module.finrank ℂ (S.out.1 ⟶ I.obj T.out.1) : ℂ) * catDim P_C S.out.1
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [mul_comm]
    congr 2
    -- `finrank (T ⟶ F S) = finrank (F S ⟶ T) = finrank (S ⟶ I T)`!
    let eAdj : (F.obj S.out.1 ⟶ T.out.1) ≃ₗ[ℂ] (S.out.1 ⟶ I.obj T.out.1) :=
      { toFun := adj.homEquiv S.out.1 T.out.1
        invFun := (adj.homEquiv S.out.1 T.out.1).symm
        left_inv := (adj.homEquiv S.out.1 T.out.1).left_inv
        right_inv := (adj.homEquiv S.out.1 T.out.1).right_inv
        map_add' := fun f₁ f₂ => by
          apply (adj.homEquiv S.out.1 T.out.1).symm.injective
          rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit, F.map_add,
            Preadditive.add_comp, ← Adjunction.homEquiv_counit, ← Adjunction.homEquiv_counit,
            Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        map_smul' := fun r f => by
          apply (adj.homEquiv S.out.1 T.out.1).symm.injective
          rw [Equiv.symm_apply_apply, RingHom.id_apply, Adjunction.homEquiv_counit,
            Functor.Linear.map_smul, Linear.smul_comp, ← Adjunction.homEquiv_counit,
            Equiv.symm_apply_apply] }
    rw [← eAdj.finrank_eq]
    obtain ⟨n, U, ιU, πU, hU, hιπ, hιπ0, hsum⟩ := hD.semisimple (F.obj S.out.1)
    have _ : Simple T.out.1 := T.out.2
    exact finrank_hom_symm_of_simple hD.hom_finite ιU πU hU hιπ hιπ0 hsum
  -- Sum `mapRegularCoeff P_C F T * catDim P_D T.out.1` over `T : Irr D` to identify the scalar!
  have hscalar : catDim P_C (I.obj (𝟙_ D)) * globalDim P_D = globalDim P_C := by
    calc
      catDim P_C (I.obj (𝟙_ D)) * globalDim P_D
        = ∑ T : Irr D, (catDim P_C (I.obj (𝟙_ D)) * catDim P_D T.out.1) * catDim P_D T.out.1 := by
          change catDim P_C (I.obj (𝟙_ D)) * ∑ T : Irr D, (catDim P_D T.out.1) ^ 2 = _
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T _ => by ring
      _ = ∑ T : Irr D, mapRegularCoeff P_C F T * catDim P_D T.out.1 :=
          Finset.sum_congr rfl fun T _ => by rw [hcoeff T]
      _ = ∑ T : Irr D, ∑ S : Irr C, catDim P_C S.out.1 *
            (Module.finrank ℂ (T.out.1 ⟶ F.obj S.out.1) : ℂ) * catDim P_D T.out.1 := by
          refine Finset.sum_congr rfl fun T _ => ?_
          change (∑ S : Irr C, catDim P_C S.out.1 *
            (Module.finrank ℂ (T.out.1 ⟶ F.obj S.out.1) : ℂ)) * catDim P_D T.out.1 = _
          rw [Finset.sum_mul]
      _ = ∑ S : Irr C, catDim P_C S.out.1 *
            ∑ T : Irr D, (Module.finrank ℂ (T.out.1 ⟶ F.obj S.out.1) : ℂ) *
              catDim P_D T.out.1 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T _ => by ring
      _ = ∑ S : Irr C, catDim P_C S.out.1 * catDim P_D (F.obj S.out.1) :=
          Finset.sum_congr rfl fun S _ => by rw [catDim_decomp P_D (F.obj S.out.1)]; rfl
      _ = ∑ S : Irr C, catDim P_C S.out.1 * catDim P_C S.out.1 :=
          Finset.sum_congr rfl fun S _ => by rw [pivotalFunctor_catDim_map P_C P_D F hpiv S.out.1]
      _ = globalDim P_C := by
          change _ = ∑ S : Irr C, (catDim P_C S.out.1) ^ 2
          refine Finset.sum_congr rfl fun S _ => by ring
  have hdiv : catDim P_C (I.obj (𝟙_ D)) = globalDim P_C / globalDim P_D :=
    eq_div_of_mul_eq (globalDim_ne_zero P_D hsphD) hscalar
  intro T
  rw [hcoeff T, hdiv]

end OMA.P_mo_217681

theorem OMA.solution : type_of% @OMA.S_mo_217681.main :=
  OMA.P_mo_217681.solution_aux
