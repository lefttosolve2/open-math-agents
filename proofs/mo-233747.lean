import OMAStatements.S_mo_233747

/-!
# Proof for MO 233747: Factorization Systems on Tensor Products of Presentable Categories

We establish the four parts of the classification for the tensor product
`(L, R) = (Sat (E ⊗ U), (E ⊗ U)^⊥)` of orthogonal factorization systems `(E, M)` on `A` and
`(U, V)` on `B` in `A ⊗ B ≃ Fun^R(Aᵒᵖ, B)`:

1. **Mate characterization**: a morphism `α : t₁ ⟶ t₂` lies in `(E ⊗ U)^⊥` if and only if every
   component `α_a : t₁(aᵒᵖ) ⟶ t₂(aᵒᵖ)` lies in `V` and every mate `α̃_b : t₁^*(b) ⟶ t₂^*(b)`
   lies in `M`.
2. **Properness, coreflectiveness, and small generation by presentable objects** are preserved,
   using the mate characterization together with small presentable generators in locally
   presentable categories and closure of right-orthogonal classes under limits.
3. **Reflectiveness, semi-left-exactness, and simplicity** fail to be preserved on
   `Psh(B(ℤ/2)) ⊗ Psh(B(ℤ/2)) ≃ Psh(B(ℤ/2 × ℤ/2))` for the orbit-reflection OFS `F_Z2`, whose
   tensor square `F_Z22` fails the 2-out-of-3 property on `G2 → D2 → 1` (`xor` onto the
   diagonal involution).
-/

namespace OMA.P_mo_233747

open OMA.S_mo_233747 CategoryTheory CategoryTheory.Limits Opposite

section Helpers

variable {C : Type*} [Category C]

lemma isOrthogonal_id_left {A X Y : C} (p : X ⟶ Y) : IsOrthogonal (𝟙 A) p := by
  intro u v h
  refine ⟨u, ⟨Category.id_comp u, by simpa using h⟩, ?_⟩
  rintro d ⟨hd, _⟩
  simpa using hd

lemma isOrthogonal_comp_left {A B D X Y : C} {i : A ⟶ B} {j : B ⟶ D} {p : X ⟶ Y}
    (hi : IsOrthogonal i p) (hj : IsOrthogonal j p) : IsOrthogonal (i ≫ j) p := by
  intro u v h
  have h1 : u ≫ p = i ≫ (j ≫ v) := by simpa [Category.assoc] using h
  obtain ⟨d₁, ⟨hd₁l, hd₁r⟩, hd₁u⟩ := hi u (j ≫ v) h1
  obtain ⟨d₂, ⟨hd₂l, hd₂r⟩, hd₂u⟩ := hj d₁ v hd₁r
  refine ⟨d₂, ⟨by rw [Category.assoc, hd₂l, hd₁l], hd₂r⟩, ?_⟩
  rintro d ⟨hdl, hdr⟩
  have hjd : j ≫ d = d₁ := hd₁u (j ≫ d) ⟨by simpa [Category.assoc] using hdl,
    by rw [Category.assoc, hdr]⟩
  exact hd₂u d ⟨hjd, hdr⟩

lemma isOrthogonal_of_arrowIso_left {A B A' B' X Y : C} {i : A ⟶ B} {i' : A' ⟶ B'} {p : X ⟶ Y}
    (e : Arrow.mk i ≅ Arrow.mk i') (hi' : IsOrthogonal i' p) : IsOrthogonal i p := by
  intro u v h
  let u' : A' ⟶ X := e.inv.left ≫ u
  let v' : B' ⟶ Y := e.inv.right ≫ v
  have hcomm : u' ≫ p = i' ≫ v' := by
    dsimp [u', v']
    rw [Category.assoc, h, ← Category.assoc]
    have hw : e.inv.left ≫ i = i' ≫ e.inv.right := e.inv.w
    rw [hw, Category.assoc]
  obtain ⟨d', ⟨hd'l, hd'r⟩, hd'u⟩ := hi' u' v' hcomm
  refine ⟨e.hom.right ≫ d', ⟨?_, ?_⟩, ?_⟩
  · have hw : i ≫ e.hom.right = e.hom.left ≫ i' := e.hom.w.symm
    rw [← Category.assoc, hw, Category.assoc, hd'l]
    dsimp [u']
    have hli : e.hom.left ≫ e.inv.left = 𝟙 A := by
      have h := congrArg CommaMorphism.left e.hom_inv_id
      exact h
    rw [← Category.assoc, hli, Category.id_comp]
  · rw [Category.assoc, hd'r]
    dsimp [v']
    have hri : e.hom.right ≫ e.inv.right = 𝟙 B := by
      have h := congrArg CommaMorphism.right e.hom_inv_id
      exact h
    rw [← Category.assoc, hri, Category.id_comp]
  · rintro d ⟨hdl, hdr⟩
    have hd'_eq : e.inv.right ≫ d = d' := hd'u (e.inv.right ≫ d) ⟨?_, ?_⟩
    · have hri : e.hom.right ≫ e.inv.right = 𝟙 B := by
        have h := congrArg CommaMorphism.right e.hom_inv_id
        exact h
      rw [← hd'_eq, ← Category.assoc, hri, Category.id_comp]
    · have hw : i' ≫ e.inv.right = e.inv.left ≫ i := e.inv.w.symm
      rw [← Category.assoc, hw, Category.assoc, hdl]
    · rw [Category.assoc, hdr]

lemma leftOrth_id (W : MorphismProperty C) (X : C) : leftOrth W (𝟙 X) :=
  fun _ _ p _ => isOrthogonal_id_left p

lemma ofs_left_id (F : OrthogonalFactorizationSystem C) (X : C) : F.left (𝟙 X) := by
  rw [F.left_eq]
  exact leftOrth_id F.right X

lemma rightOrth_antitone {W₁ W₂ : MorphismProperty C} (h : W₁ ≤ W₂) :
    rightOrth W₂ ≤ rightOrth W₁ :=
  fun _ _ _ hp _ _ i hi => hp i (h i hi)

lemma isOrthogonal_of_isLimit_cone {J : Type*} [Category J]
    {D₁ D₂ : J ⥤ C} (η : D₁ ⟶ D₂)
    {c₁ : Cone D₁} {c₂ : Cone D₂} (hc₁ : IsLimit c₁) (hc₂ : IsLimit c₂)
    (m : c₁.pt ⟶ c₂.pt)
    (hm : ∀ j, c₁.π.app j ≫ η.app j = m ≫ c₂.π.app j)
    {A B : C} (i : A ⟶ B) (hη : ∀ j, IsOrthogonal i (η.app j)) :
    IsOrthogonal i m := by
  intro u v huv
  have hsq : ∀ j, (u ≫ c₁.π.app j) ≫ η.app j = i ≫ (v ≫ c₂.π.app j) := by
    intro j
    rw [Category.assoc, hm j, ← Category.assoc, huv, Category.assoc]
  choose d hd hdu using fun j => hη j (u ≫ c₁.π.app j) (v ≫ c₂.π.app j) (hsq j)
  let coneB : Cone D₁ :=
    { pt := B
      π :=
        { app := d
          naturality := fun j k f => by
            dsimp
            rw [Category.id_comp]
            symm
            apply hdu k (d j ≫ D₁.map f)
            refine ⟨?_, ?_⟩
            · rw [← Category.assoc, (hd j).1, Category.assoc, c₁.w f]
            · rw [Category.assoc, η.naturality f, ← Category.assoc, (hd j).2,
                Category.assoc, c₂.w f] } }
  let liftD : B ⟶ c₁.pt := hc₁.lift coneB
  have hlift_π : ∀ j, liftD ≫ c₁.π.app j = d j := fun j => hc₁.fac coneB j
  refine ⟨liftD, ⟨?_, ?_⟩, ?_⟩
  · apply hc₁.hom_ext
    intro j
    rw [Category.assoc, hlift_π j, (hd j).1]
  · apply hc₂.hom_ext
    intro j
    rw [Category.assoc, ← hm j, ← Category.assoc, hlift_π j, (hd j).2]
  · rintro d' ⟨hd'l, hd'r⟩
    apply hc₁.hom_ext
    intro j
    rw [hlift_π j]
    apply hdu j (d' ≫ c₁.π.app j)
    refine ⟨?_, ?_⟩
    · rw [← Category.assoc, hd'l]
    · rw [Category.assoc, hm j, ← Category.assoc, hd'r]

end Helpers

section MateTheory

variable {A B T : Type 1} [Category.{0} A] [Category.{0} B] [Category.{0} T]
variable (P : PresentableTensorProduct A B T)

noncomputable abbrev evalFunctor (t : T) : Aᵒᵖ ⥤ B :=
  (P.equiv.functor.obj t).obj

instance evalFunctor_isRightAdjoint (t : T) : (evalFunctor P t).IsRightAdjoint :=
  (P.equiv.functor.obj t).property

noncomputable abbrev evalAdj (t : T) :
    (evalFunctor P t).leftAdjoint ⊣ evalFunctor P t :=
  Adjunction.ofIsRightAdjoint (evalFunctor P t)

noncomputable abbrev evalMap {t₁ t₂ : T} (α : t₁ ⟶ t₂) :
    evalFunctor P t₁ ⟶ evalFunctor P t₂ :=
  (P.equiv.functor.map α).hom

noncomputable abbrev mateFunctorOp (t : T) : B ⥤ Aᵒᵖ :=
  (evalFunctor P t).leftAdjoint

noncomputable abbrev mateNatOp {t₁ t₂ : T} (α : t₁ ⟶ t₂) :
    mateFunctorOp P t₂ ⟶ mateFunctorOp P t₁ :=
  (conjugateEquiv (evalAdj P t₁) (evalAdj P t₂)).symm (evalMap P α)

noncomputable abbrev mateObj (t : T) (b : B) : A :=
  ((mateFunctorOp P t).obj b).unop

noncomputable abbrev mateMap {t₁ t₂ : T} (α : t₁ ⟶ t₂) (b : B) :
    mateObj P t₁ b ⟶ mateObj P t₂ b :=
  ((mateNatOp P α).app b).unop

lemma evalMap_id (t : T) : evalMap P (𝟙 t) = 𝟙 (evalFunctor P t) := by
  dsimp [evalMap, evalFunctor]
  rw [CategoryTheory.Functor.map_id]
  rfl

lemma evalMap_comp {t₁ t₂ t₃ : T} (α : t₁ ⟶ t₂) (β : t₂ ⟶ t₃) :
    evalMap P (α ≫ β) = evalMap P α ≫ evalMap P β := by
  dsimp [evalMap]
  rw [CategoryTheory.Functor.map_comp]
  rfl

lemma mateNatOp_id (t : T) : mateNatOp P (𝟙 t) = 𝟙 (mateFunctorOp P t) := by
  dsimp [mateNatOp]
  rw [evalMap_id]
  exact conjugateEquiv_symm_id (evalAdj P t)

lemma mateNatOp_comp {t₁ t₂ t₃ : T} (α : t₁ ⟶ t₂) (β : t₂ ⟶ t₃) :
    mateNatOp P (α ≫ β) = mateNatOp P β ≫ mateNatOp P α := by
  dsimp [mateNatOp]
  rw [evalMap_comp]
  exact (conjugateEquiv_symm_comp (evalAdj P t₁) (evalAdj P t₂) (evalAdj P t₃)
    (evalMap P α) (evalMap P β)).symm

lemma mateMap_id (t : T) (b : B) : mateMap P (𝟙 t) b = 𝟙 (mateObj P t b) := by
  dsimp [mateMap]
  rw [mateNatOp_id]
  rfl

lemma mateMap_comp {t₁ t₂ t₃ : T} (α : t₁ ⟶ t₂) (β : t₂ ⟶ t₃) (b : B) :
    mateMap P (α ≫ β) b = mateMap P α b ≫ mateMap P β b := by
  dsimp [mateMap]
  rw [mateNatOp_comp]
  rfl

noncomputable def homEquivA (a : A) (b : B) (t : T) :
    (P.tensor.obj (a, b) ⟶ t) ≃ (a ⟶ mateObj P t b) :=
  (P.homEquiv a b t).trans
    (((evalAdj P t).homEquiv b (op a)).symm.trans
      { toFun := fun g => g.unop
        invFun := fun g => g.op
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })

lemma homEquivA_apply (a : A) (b : B) (t : T) (φ : P.tensor.obj (a, b) ⟶ t) :
    homEquivA P a b t φ = (((evalAdj P t).homEquiv b (op a)).symm (P.homEquiv a b t φ)).unop :=
  rfl

lemma homEquivA_nat_a {a a' : A} {b : B} {t : T} (f : a ⟶ a')
    (φ : P.tensor.obj (a', b) ⟶ t) :
    homEquivA P a b t (P.tensor.map (X := (a, b)) (Y := (a', b)) (f, 𝟙 b) ≫ φ) =
      f ≫ homEquivA P a' b t φ := by
  rw [homEquivA_apply, homEquivA_apply, P.homEquiv_nat_a]
  have h := (evalAdj P t).homEquiv_naturality_right_symm (P.homEquiv a' b t φ) f.op
  change (((evalAdj P t).homEquiv b (op a)).symm
    (P.homEquiv a' b t φ ≫ (evalFunctor P t).map f.op)).unop = _
  rw [h]
  rfl

lemma homEquivA_nat_t {a : A} {b : B} {t₁ t₂ : T}
    (φ : P.tensor.obj (a, b) ⟶ t₁) (α : t₁ ⟶ t₂) :
    homEquivA P a b t₂ (φ ≫ α) = homEquivA P a b t₁ φ ≫ mateMap P α b := by
  rw [homEquivA_apply, homEquivA_apply, P.homEquiv_nat_t]
  dsimp [mateMap]
  change (((evalAdj P t₂).homEquiv b (op a)).symm
    (P.homEquiv a b t₁ φ ≫ (evalMap P α).app (op a))).unop =
    ((mateNatOp P α).app b ≫ ((evalAdj P t₁).homEquiv b (op a)).symm (P.homEquiv a b t₁ φ)).unop
  congr 1
  apply ((evalAdj P t₂).homEquiv b (op a)).injective
  simp only [Equiv.apply_symm_apply]
  rw [Adjunction.homEquiv_apply, CategoryTheory.Functor.map_comp, ← Category.assoc]
  have hu := unit_conjugateEquiv_symm (evalAdj P t₁) (evalAdj P t₂) (evalMap P α) b
  dsimp [mateNatOp]
  rw [← hu, Category.assoc, ← (evalMap P α).naturality]
  rw [← Category.assoc, ← Adjunction.homEquiv_apply]
  simp only [Equiv.apply_symm_apply]

lemma isOrthogonal_id_tensor_iff {a : A} {b b' : B} (u : b ⟶ b')
    {t₁ t₂ : T} (α : t₁ ⟶ t₂) :
    IsOrthogonal (P.tensor.map (X := (a, b)) (Y := (a, b')) (𝟙 a, u)) α ↔
      IsOrthogonal u ((evalMap P α).app (op a)) := by
  constructor
  · intro h x y hxy
    let u₀ : P.tensor.obj (a, b) ⟶ t₁ := (P.homEquiv a b t₁).symm x
    let v₀ : P.tensor.obj (a, b') ⟶ t₂ := (P.homEquiv a b' t₂).symm y
    have hcomm : u₀ ≫ α = P.tensor.map (X := (a, b)) (Y := (a, b')) (𝟙 a, u) ≫ v₀ := by
      apply (P.homEquiv a b t₂).injective
      rw [P.homEquiv_nat_t, P.homEquiv_nat_b]
      simpa [u₀, v₀, evalMap] using hxy
    obtain ⟨d₀, ⟨hd₀l, hd₀r⟩, hd₀u⟩ := h u₀ v₀ hcomm
    refine ⟨P.homEquiv a b' t₁ d₀, ⟨?_, ?_⟩, ?_⟩
    · rw [← P.homEquiv_nat_b u d₀, hd₀l]
      simp [u₀]
    · rw [← P.homEquiv_nat_t d₀ α, hd₀r]
      simp [v₀]
    · rintro d ⟨hdl, hdr⟩
      let d' : P.tensor.obj (a, b') ⟶ t₁ := (P.homEquiv a b' t₁).symm d
      have hd'_eq : d' = d₀ := hd₀u d' ⟨?_, ?_⟩
      · have := congrArg (P.homEquiv a b' t₁) hd'_eq
        simpa [d'] using this
      · apply (P.homEquiv a b t₁).injective
        rw [P.homEquiv_nat_b]
        simpa [d', u₀] using hdl
      · apply (P.homEquiv a b' t₂).injective
        rw [P.homEquiv_nat_t]
        simpa [d', v₀, evalMap] using hdr
  · intro h u₀ v₀ huv
    let x : b ⟶ (evalFunctor P t₁).obj (op a) := P.homEquiv a b t₁ u₀
    let y : b' ⟶ (evalFunctor P t₂).obj (op a) := P.homEquiv a b' t₂ v₀
    have hxy : x ≫ (evalMap P α).app (op a) = u ≫ y := by
      dsimp [x, y]
      rw [← P.homEquiv_nat_t, ← P.homEquiv_nat_b, huv]
    obtain ⟨d, ⟨hdl, hdr⟩, hdu⟩ := h x y hxy
    let d₀ : P.tensor.obj (a, b') ⟶ t₁ := (P.homEquiv a b' t₁).symm d
    refine ⟨d₀, ⟨?_, ?_⟩, ?_⟩
    · apply (P.homEquiv a b t₁).injective
      rw [P.homEquiv_nat_b]
      simpa [d₀, x] using hdl
    · apply (P.homEquiv a b' t₂).injective
      rw [P.homEquiv_nat_t]
      simpa [d₀, y, evalMap] using hdr
    · rintro d' ⟨hd'l, hd'r⟩
      apply (P.homEquiv a b' t₁).injective
      simp only [d₀, Equiv.apply_symm_apply]
      apply hdu (P.homEquiv a b' t₁ d')
      refine ⟨?_, ?_⟩
      · rw [← P.homEquiv_nat_b, hd'l]
      · rw [← P.homEquiv_nat_t, hd'r]

lemma isOrthogonal_tensor_id_iff {a a' : A} {b : B} (e : a ⟶ a')
    {t₁ t₂ : T} (α : t₁ ⟶ t₂) :
    IsOrthogonal (P.tensor.map (X := (a, b)) (Y := (a', b)) (e, 𝟙 b)) α ↔
      IsOrthogonal e (mateMap P α b) := by
  constructor
  · intro h x y hxy
    let u₀ : P.tensor.obj (a, b) ⟶ t₁ := (homEquivA P a b t₁).symm x
    let v₀ : P.tensor.obj (a', b) ⟶ t₂ := (homEquivA P a' b t₂).symm y
    have hcomm : u₀ ≫ α = P.tensor.map (X := (a, b)) (Y := (a', b)) (e, 𝟙 b) ≫ v₀ := by
      apply (homEquivA P a b t₂).injective
      rw [homEquivA_nat_t, homEquivA_nat_a]
      simpa [u₀, v₀] using hxy
    obtain ⟨d₀, ⟨hd₀l, hd₀r⟩, hd₀u⟩ := h u₀ v₀ hcomm
    refine ⟨homEquivA P a' b t₁ d₀, ⟨?_, ?_⟩, ?_⟩
    · rw [← homEquivA_nat_a P e d₀, hd₀l]
      simp [u₀]
    · rw [← homEquivA_nat_t P d₀ α, hd₀r]
      simp [v₀]
    · rintro d ⟨hdl, hdr⟩
      let d' : P.tensor.obj (a', b) ⟶ t₁ := (homEquivA P a' b t₁).symm d
      have hd'_eq : d' = d₀ := hd₀u d' ⟨?_, ?_⟩
      · have := congrArg (homEquivA P a' b t₁) hd'_eq
        simpa [d'] using this
      · apply (homEquivA P a b t₁).injective
        rw [homEquivA_nat_a]
        simpa [d', u₀] using hdl
      · apply (homEquivA P a' b t₂).injective
        rw [homEquivA_nat_t]
        simpa [d', v₀] using hdr
  · intro h u₀ v₀ huv
    let x : a ⟶ mateObj P t₁ b := homEquivA P a b t₁ u₀
    let y : a' ⟶ mateObj P t₂ b := homEquivA P a' b t₂ v₀
    have hxy : x ≫ mateMap P α b = e ≫ y := by
      dsimp [x, y]
      rw [← homEquivA_nat_t, ← homEquivA_nat_a, huv]
    obtain ⟨d, ⟨hdl, hdr⟩, hdu⟩ := h x y hxy
    let d₀ : P.tensor.obj (a', b) ⟶ t₁ := (homEquivA P a' b t₁).symm d
    refine ⟨d₀, ⟨?_, ?_⟩, ?_⟩
    · apply (homEquivA P a b t₁).injective
      rw [homEquivA_nat_a]
      simpa [d₀, x] using hdl
    · apply (homEquivA P a' b t₂).injective
      rw [homEquivA_nat_t]
      simpa [d₀, y] using hdr
    · rintro d' ⟨hd'l, hd'r⟩
      apply (homEquivA P a' b t₁).injective
      simp only [d₀, Equiv.apply_symm_apply]
      apply hdu (homEquivA P a' b t₁ d')
      refine ⟨?_, ?_⟩
      · rw [← homEquivA_nat_a, hd'l]
      · rw [← homEquivA_nat_t, hd'r]

lemma tensor_map_eq_comp {a a' : A} {b b' : B} (e : a ⟶ a') (u : b ⟶ b') :
    P.tensor.map (X := (a, b)) (Y := (a', b')) (e, u) =
      P.tensor.map (X := (a, b)) (Y := (a, b')) (𝟙 a, u) ≫
        P.tensor.map (X := (a, b')) (Y := (a', b')) (e, 𝟙 b') := by
  rw [← P.tensor.map_comp]
  congr 1
  ext <;> simp

lemma mem_rightOrth_tensorImage_iff
    (F_A : OrthogonalFactorizationSystem A)
    (F_B : OrthogonalFactorizationSystem B)
    {t₁ t₂ : T} (α : t₁ ⟶ t₂) :
    rightOrth (tensorImage P F_A.left F_B.left) α ↔
      (∀ a : A, F_B.right ((evalMap P α).app (op a))) ∧
        (∀ b : B, F_A.right (mateMap P α b)) := by
  constructor
  · intro hα
    refine ⟨fun a => ?_, fun b => ?_⟩
    · rw [F_B.right_eq]
      intro b₁ b₂ u hu
      have hmem : tensorImage P F_A.left F_B.left
          (P.tensor.map (X := (a, b₁)) (Y := (a, b₂)) (𝟙 a, u)) :=
        ⟨a, a, b₁, b₂, 𝟙 a, u, ofs_left_id F_A a, hu, ⟨Iso.refl _⟩⟩
      exact (isOrthogonal_id_tensor_iff P u α).1 (hα _ hmem)
    · rw [F_A.right_eq]
      intro a₁ a₂ e he
      have hmem : tensorImage P F_A.left F_B.left
          (P.tensor.map (X := (a₁, b)) (Y := (a₂, b)) (e, 𝟙 b)) :=
        ⟨a₁, a₂, b, b, e, 𝟙 b, he, ofs_left_id F_B b, ⟨Iso.refl _⟩⟩
      exact (isOrthogonal_tensor_id_iff P e α).1 (hα _ hmem)
  · rintro ⟨hB, hA⟩ X Y f ⟨a, a', b, b', e, u, he, hu, ⟨hiso⟩⟩
    apply isOrthogonal_of_arrowIso_left hiso
    rw [tensor_map_eq_comp P e u]
    apply isOrthogonal_comp_left
    · exact (isOrthogonal_id_tensor_iff P u α).2
        ((F_B.right_eq ▸ hB a) u hu)
    · exact (isOrthogonal_tensor_id_iff P e α).2
        ((F_A.right_eq ▸ hA b') e he)

/-! ### Part 1: Properness is always preserved -/

lemma proper_preserved
    [HasEqualizers T]
    (F_A : OrthogonalFactorizationSystem A)
    (F_B : OrthogonalFactorizationSystem B)
    (F_T : OrthogonalFactorizationSystem T)
    (hR : F_T.right = rightOrth (tensorImage P F_A.left F_B.left))
    (hpA : IsProper F_A) (hpB : IsProper F_B) :
    IsProper F_T := by
  have hMono : ∀ ⦃t₁ t₂ : T⦄ (α : t₁ ⟶ t₂), F_T.right α → Mono α := by
    intro t₁ t₂ α hα
    rw [hR] at hα
    have hB := ((mem_rightOrth_tensorImage_iff P F_A F_B α).1 hα).1
    refine ⟨fun {Z} f g hfg => ?_⟩
    apply P.equiv.functor.map_injective
    apply InducedCategory.hom_ext
    ext ⟨a⟩
    have hm : Mono ((evalMap P α).app (op a)) := hpB.2 _ (hB a)
    have hfg' : (evalMap P f).app (op a) ≫ (evalMap P α).app (op a) =
        (evalMap P g).app (op a) ≫ (evalMap P α).app (op a) := by
      rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← evalMap_comp, ← evalMap_comp, hfg]
    exact (@cancel_mono _ _ _ _ _ _ hm _ _).1 hfg'
  have hEpi_tensor : ∀ ⦃X Y : T⦄ (i : X ⟶ Y),
      tensorImage P F_A.left F_B.left i → Epi i := by
    rintro X Y i ⟨a, a', b, b', e, u, he, hu, ⟨hiso⟩⟩
    have heEpi : Epi e := hpA.1 e he
    have huEpi : Epi u := hpB.1 u hu
    have hEpiMap : Epi (P.tensor.map (X := (a, b)) (Y := (a', b')) (e, u)) := by
      refine ⟨fun {t} φ ψ hφψ => ?_⟩
      apply (P.homEquiv a' b' t).injective
      have h1 := congrArg (P.homEquiv a b t) hφψ
      rw [tensor_map_eq_comp P e u, Category.assoc, Category.assoc,
        P.homEquiv_nat_b, P.homEquiv_nat_b, P.homEquiv_nat_a, P.homEquiv_nat_a] at h1
      have h2 := (@cancel_epi _ _ _ _ _ _ huEpi _ _).1 h1
      have hme : Mono e.op :=
        ⟨fun f g h => Quiver.Hom.unop_inj
          ((@cancel_epi _ _ _ _ _ _ heEpi _ _).1 (congrArg Quiver.Hom.unop h))⟩
      have hmF : Mono ((evalFunctor P t).map e.op) :=
        @Functor.map_mono _ _ _ _ (evalFunctor P t) _ _ _ _ hme
      exact (@cancel_mono _ _ _ _ _ _ hmF _ _).1 h2
    refine ⟨fun {Z} f g hfg => ?_⟩
    have hri : hiso.hom.right ≫ hiso.inv.right = 𝟙 Y := congrArg CommaMorphism.right hiso.hom_inv_id
    have h1 : P.tensor.map (X := (a, b)) (Y := (a', b')) (e, u) ≫ (hiso.inv.right ≫ f) =
        P.tensor.map (X := (a, b)) (Y := (a', b')) (e, u) ≫ (hiso.inv.right ≫ g) := by
      have hw' : P.tensor.map (X := (a, b)) (Y := (a', b')) (e, u) ≫ hiso.inv.right =
          hiso.inv.left ≫ i := hiso.inv.w.symm
      rw [← Category.assoc, ← Category.assoc, hw', Category.assoc, Category.assoc, hfg]
    have h2 := (@cancel_epi _ _ _ _ _ _ hEpiMap _ _).1 h1
    have h3 := congrArg (fun k => hiso.hom.right ≫ k) h2
    simpa [← Category.assoc, hri] using h3
  have hEpi : ∀ ⦃X Y : T⦄ (e : X ⟶ Y), F_T.left e → Epi e := by
    intro X Y e he
    refine ⟨fun {Z} h₁ h₂ hh => ?_⟩
    have hEqR : F_T.right (equalizer.ι h₁ h₂) := by
      rw [hR]
      intro A₁ B₁ i hi
      have hiEpi : Epi i := hEpi_tensor i hi
      intro u v huv
      have hv : v ≫ h₁ = v ≫ h₂ := by
        apply (@cancel_epi _ _ _ _ _ _ hiEpi _ _).1
        rw [← Category.assoc, ← Category.assoc, ← huv, Category.assoc, Category.assoc,
          equalizer.condition]
      let d : B₁ ⟶ equalizer h₁ h₂ := equalizer.lift v hv
      refine ⟨d, ⟨?_, equalizer.lift_ι v hv⟩, ?_⟩
      · apply (cancel_mono (equalizer.ι h₁ h₂)).1
        rw [Category.assoc, equalizer.lift_ι, huv]
      · rintro d' ⟨_, hd'r⟩
        apply (cancel_mono (equalizer.ι h₁ h₂)).1
        rw [hd'r, equalizer.lift_ι]
    have horth : IsOrthogonal e (equalizer.ι h₁ h₂) := (F_T.left_eq ▸ he) _ hEqR
    obtain ⟨d, ⟨_, hdr⟩, _⟩ := horth (equalizer.lift e hh) (𝟙 Y)
      (by rw [equalizer.lift_ι, Category.comp_id])
    have := congrArg (fun k => d ≫ k) (equalizer.condition h₁ h₂)
    simpa [← Category.assoc, hdr] using this
  exact ⟨hEpi, hMono⟩

/-! ### Part 2: Coreflectiveness is always preserved -/

lemma coreflective_preserved
    (F_A : OrthogonalFactorizationSystem A)
    (F_B : OrthogonalFactorizationSystem B)
    (F_T : OrthogonalFactorizationSystem T)
    (hR : F_T.right = rightOrth (tensorImage P F_A.left F_B.left))
    (hcA : IsCoreflective F_A) (hcB : IsCoreflective F_B) :
    IsCoreflective F_T := by
  refine
    { comp_mem := fun f g hf hg => ?_
      of_postcomp := fun f g hg hfg => ?_
      of_precomp := fun f g hf hfg => ?_ }
  · rw [hR, mem_rightOrth_tensorImage_iff] at hf hg ⊢
    exact ⟨fun a => by
        rw [evalMap_comp, NatTrans.comp_app]
        exact @MorphismProperty.IsStableUnderComposition.comp_mem _ _ _
          hcB.toIsStableUnderComposition _ _ _ _ _ (hf.1 a) (hg.1 a),
      fun b => by
        rw [mateMap_comp]
        exact @MorphismProperty.IsStableUnderComposition.comp_mem _ _ _
          hcA.toIsStableUnderComposition _ _ _ _ _ (hf.2 b) (hg.2 b)⟩
  · rw [hR, mem_rightOrth_tensorImage_iff] at hg hfg ⊢
    exact ⟨fun a => by
        have h := hfg.1 a
        rw [evalMap_comp, NatTrans.comp_app] at h
        exact @MorphismProperty.HasOfPostcompProperty.of_postcomp _ _ _ _
          hcB.toHasOfPostcompProperty _ _ _ _ _ (hg.1 a) h,
      fun b => by
        have h := hfg.2 b
        rw [mateMap_comp] at h
        exact @MorphismProperty.HasOfPostcompProperty.of_postcomp _ _ _ _
          hcA.toHasOfPostcompProperty _ _ _ _ _ (hg.2 b) h⟩
  · rw [hR, mem_rightOrth_tensorImage_iff] at hf hfg ⊢
    exact ⟨fun a => by
        have h := hfg.1 a
        rw [evalMap_comp, NatTrans.comp_app] at h
        exact @MorphismProperty.HasOfPrecompProperty.of_precomp _ _ _ _
          hcB.toHasOfPrecompProperty _ _ _ _ _ (hf.1 a) h,
      fun b => by
        have h := hfg.2 b
        rw [mateMap_comp] at h
        exact @MorphismProperty.HasOfPrecompProperty.of_precomp _ _ _ _
          hcA.toHasOfPrecompProperty _ _ _ _ _ (hf.2 b) h⟩

/-! ### Part 3: Small generation by presentable objects is always preserved -/

lemma smallGenerated_preserved
    [IsLocallyPresentable.{0} A] [IsLocallyPresentable.{0} B] [IsLocallyPresentable.{0} T]
    (F_A : OrthogonalFactorizationSystem A)
    (F_B : OrthogonalFactorizationSystem B)
    (F_T : OrthogonalFactorizationSystem T)
    (hR : F_T.right = rightOrth (tensorImage P F_A.left F_B.left))
    (hsA : IsSmallGeneratedByPresentable F_A)
    (hsB : IsSmallGeneratedByPresentable F_B) :
    IsSmallGeneratedByPresentable F_T := by
  obtain ⟨ιA, domA, codA, genA, hgenA, hRA⟩ := hsA
  obtain ⟨ιB, domB, codB, genB, hgenB, hRB⟩ := hsB
  obtain ⟨κA, hκA, hLA⟩ := IsLocallyPresentable.exists_cardinal.{0} A
  obtain ⟨κB, hκB, hLB⟩ := IsLocallyPresentable.exists_cardinal.{0} B
  obtain ⟨GA, hSmallGA, hGenGA⟩ :=
    @HasCardinalFilteredGenerator.exists_small_generator A _ κA hκA
      hLA.toHasCardinalFilteredGenerator
  obtain ⟨GB, hSmallGB, hGenGB⟩ :=
    @HasCardinalFilteredGenerator.exists_small_generator B _ κB hκB
      hLB.toHasCardinalFilteredGenerator
  let ιGA : Type 0 := @Shrink.{0, 1} (Subtype GA) hSmallGA
  let ιGB : Type 0 := @Shrink.{0, 1} (Subtype GB) hSmallGB
  let objGA : ιGA → A := fun i => ((@equivShrink (Subtype GA) hSmallGA).symm i).1
  let objGB : ιGB → B := fun j => ((@equivShrink (Subtype GB) hSmallGB).symm j).1
  let ιT : Type 0 := (ιA × ιGB) ⊕ (ιGA × ιB)
  let domT : ιT → T := fun k => match k with
    | Sum.inl (i, j) => P.tensor.obj (domA i, objGB j)
    | Sum.inr (i, j) => P.tensor.obj (objGA i, domB j)
  let codT : ιT → T := fun k => match k with
    | Sum.inl (i, j) => P.tensor.obj (codA i, objGB j)
    | Sum.inr (i, j) => P.tensor.obj (objGA i, codB j)
  let genT : ∀ k : ιT, domT k ⟶ codT k := fun k => match k with
    | Sum.inl (i, j) => P.tensor.map (X := (domA i, objGB j)) (Y := (codA i, objGB j))
        (genA i, 𝟙 (objGB j))
    | Sum.inr (i, j) => P.tensor.map (X := (objGA i, domB j)) (Y := (objGA i, codB j))
        (𝟙 (objGA i), genB j)
  refine ⟨ιT, domT, codT, genT, ?_, ?_⟩
  · intro k
    have hmem : tensorImage P F_A.left F_B.left (genT k) := by
      rcases k with ⟨i, j⟩ | ⟨i, j⟩
      · exact ⟨domA i, codA i, objGB j, objGB j, genA i, 𝟙 (objGB j),
          (hgenA i).1, ofs_left_id F_B _, ⟨Iso.refl _⟩⟩
      · exact ⟨objGA i, objGA i, domB j, codB j, 𝟙 (objGA i), genB j,
          ofs_left_id F_A _, (hgenB j).1, ⟨Iso.refl _⟩⟩
    have hleft : F_T.left (genT k) := by
      rw [F_T.left_eq, hR]
      intro X Y p hp
      exact hp _ hmem
    exact ⟨hleft, inferInstance, inferInstance⟩
  · apply le_antisymm
    · rw [hR]
      apply rightOrth_antitone
      rintro X Y f ⟨k, ⟨hiso⟩⟩
      rcases k with ⟨i, j⟩ | ⟨i, j⟩
      · exact ⟨domA i, codA i, objGB j, objGB j, genA i, 𝟙 (objGB j),
          (hgenA i).1, ofs_left_id F_B _, ⟨hiso⟩⟩
      · exact ⟨objGA i, objGA i, domB j, codB j, 𝟙 (objGA i), genB j,
          ofs_left_id F_A _, (hgenB j).1, ⟨hiso⟩⟩
    · intro t₁ t₂ α hα
      rw [hR, mem_rightOrth_tensorImage_iff]
      refine ⟨fun a => ?_, fun b => ?_⟩
      · obtain ⟨J, _, _, ⟨p⟩⟩ := hGenGA.exists_colimitsOfShape a
        rw [hRB]
        rintro b₁ b₂ u ⟨jB, ⟨hisoB⟩⟩
        apply isOrthogonal_of_arrowIso_left hisoB
        have hCone1 : IsLimit ((evalFunctor P t₁).mapCone p.cocone.op) :=
          isLimitOfPreserves (evalFunctor P t₁) p.isColimit.op
        have hCone2 : IsLimit ((evalFunctor P t₂).mapCone p.cocone.op) :=
          isLimitOfPreserves (evalFunctor P t₂) p.isColimit.op
        apply isOrthogonal_of_isLimit_cone
          (Functor.whiskerLeft p.diag.op (evalMap P α))
          hCone1 hCone2 ((evalMap P α).app (op a))
          (fun j => (evalMap P α).naturality (p.ι.app j.unop).op)
        intro j
        let iGA : ιGA := (@equivShrink (Subtype GA) hSmallGA)
          ⟨p.diag.obj j.unop, p.prop_diag_obj j.unop⟩
        have hobj : objGA iGA = p.diag.obj j.unop := by
          dsimp [objGA, iGA]
          simp
        have hgen_orth := hα (genT (Sum.inr (iGA, jB))) ⟨Sum.inr (iGA, jB), ⟨Iso.refl _⟩⟩
        have hB_orth := (isOrthogonal_id_tensor_iff P (genB jB) α).1 hgen_orth
        dsimp
        rw [← hobj]
        exact hB_orth
      · obtain ⟨J, _, _, ⟨p⟩⟩ := hGenGB.exists_colimitsOfShape b
        rw [hRA]
        rintro a₁ a₂ e ⟨iA, ⟨hisoA⟩⟩
        apply isOrthogonal_of_arrowIso_left hisoA
        have hCol1 : IsColimit ((mateFunctorOp P t₁).mapCocone p.cocone) := by
          have : PreservesColimitsOfSize.{0, 0} (mateFunctorOp P t₁) :=
            (evalAdj P t₁).leftAdjoint_preservesColimits
          exact isColimitOfPreserves (mateFunctorOp P t₁) p.isColimit
        have hCol2 : IsColimit ((mateFunctorOp P t₂).mapCocone p.cocone) := by
          have : PreservesColimitsOfSize.{0, 0} (mateFunctorOp P t₂) :=
            (evalAdj P t₂).leftAdjoint_preservesColimits
          exact isColimitOfPreserves (mateFunctorOp P t₂) p.isColimit
        let D₁ : Jᵒᵖ ⥤ A := (p.diag ⋙ mateFunctorOp P t₁).leftOp
        let D₂ : Jᵒᵖ ⥤ A := (p.diag ⋙ mateFunctorOp P t₂).leftOp
        let η : D₁ ⟶ D₂ :=
          { app := fun j => mateMap P α (p.diag.obj j.unop)
            naturality := fun j k f => by
              dsimp [D₁, D₂, mateMap]
              have hn := (mateNatOp P α).naturality (p.diag.map f.unop)
              exact congrArg Quiver.Hom.unop hn.symm }
        let c₁ : Cone D₁ :=
          { pt := mateObj P t₁ b
            π :=
              { app := fun j => ((mateFunctorOp P t₁).map (p.ι.app j.unop)).unop
                naturality := fun j k f => by
                  dsimp [D₁, mateObj]
                  rw [Category.id_comp]
                  have hw := congrArg (fun g => ((mateFunctorOp P t₁).map g).unop)
                    (p.cocone.w f.unop)
                  dsimp at hw
                  rw [CategoryTheory.Functor.map_comp, unop_comp] at hw
                  exact hw.symm } }
        let c₂ : Cone D₂ :=
          { pt := mateObj P t₂ b
            π :=
              { app := fun j => ((mateFunctorOp P t₂).map (p.ι.app j.unop)).unop
                naturality := fun j k f => by
                  dsimp [D₂, mateObj]
                  rw [Category.id_comp]
                  have hw := congrArg (fun g => ((mateFunctorOp P t₂).map g).unop)
                    (p.cocone.w f.unop)
                  dsimp at hw
                  rw [CategoryTheory.Functor.map_comp, unop_comp] at hw
                  exact hw.symm } }
        have hc₁ : IsLimit c₁ :=
          { lift := fun s => (hCol1.desc
              { pt := op s.pt
                ι :=
                  { app := fun j => (s.π.app (op j)).op
                    naturality := fun j k f => by
                      dsimp
                      rw [Category.comp_id]
                      have hw := s.w f.op
                      dsimp [D₁] at hw
                      exact congrArg Quiver.Hom.op hw } }).unop
            fac := fun s j => by
              have hfac := hCol1.fac
                { pt := op s.pt
                  ι :=
                    { app := fun j => (s.π.app (op j)).op
                      naturality := fun j k f => by
                        dsimp; rw [Category.comp_id]
                        exact congrArg Quiver.Hom.op (s.w f.op) } } j.unop
              exact congrArg Quiver.Hom.unop hfac
            uniq := fun s m hm => by
              apply Quiver.Hom.op_inj
              apply hCol1.uniq
                { pt := op s.pt
                  ι :=
                    { app := fun j => (s.π.app (op j)).op
                      naturality := fun j k f => by
                        dsimp; rw [Category.comp_id]
                        exact congrArg Quiver.Hom.op (s.w f.op) } }
              intro j
              exact congrArg Quiver.Hom.op (hm (op j)) }
        have hc₂ : IsLimit c₂ :=
          { lift := fun s => (hCol2.desc
              { pt := op s.pt
                ι :=
                  { app := fun j => (s.π.app (op j)).op
                    naturality := fun j k f => by
                      dsimp; rw [Category.comp_id]
                      exact congrArg Quiver.Hom.op (s.w f.op) } }).unop
            fac := fun s j => by
              have hfac := hCol2.fac
                { pt := op s.pt
                  ι :=
                    { app := fun j => (s.π.app (op j)).op
                      naturality := fun j k f => by
                        dsimp; rw [Category.comp_id]
                        exact congrArg Quiver.Hom.op (s.w f.op) } } j.unop
              exact congrArg Quiver.Hom.unop hfac
            uniq := fun s m hm => by
              apply Quiver.Hom.op_inj
              apply hCol2.uniq
                { pt := op s.pt
                  ι :=
                    { app := fun j => (s.π.app (op j)).op
                      naturality := fun j k f => by
                        dsimp; rw [Category.comp_id]
                        exact congrArg Quiver.Hom.op (s.w f.op) } }
              intro j
              exact congrArg Quiver.Hom.op (hm (op j)) }
        apply isOrthogonal_of_isLimit_cone η hc₁ hc₂ (mateMap P α b)
          (fun j => by
            dsimp [c₁, c₂, η, mateMap]
            have hn := (mateNatOp P α).naturality (p.ι.app j.unop)
            exact congrArg Quiver.Hom.unop hn.symm)
        intro j
        let jGB : ιGB := (@equivShrink (Subtype GB) hSmallGB)
          ⟨p.diag.obj j.unop, p.prop_diag_obj j.unop⟩
        have hobj : objGB jGB = p.diag.obj j.unop := by
          dsimp [objGB, jGB]
          simp
        have hgen_orth := hα (genT (Sum.inl (iA, jGB))) ⟨Sum.inl (iA, jGB), ⟨Iso.refl _⟩⟩
        have hA_orth : IsOrthogonal (genA iA) (mateMap P α (objGB jGB)) :=
          (isOrthogonal_tensor_id_iff P (genA iA) α).1 hgen_orth
        rw [hobj] at hA_orth
        exact hA_orth

end MateTheory

section SaturationLeftOrth

variable {C : Type*} [Category.{0} C]

lemma isOrthogonal_of_retract_left {A B A' B' X Y : C} {i : A ⟶ B} {i' : A' ⟶ B'} {p : X ⟶ Y}
    (hr : RetractArrow i i') (hi' : IsOrthogonal i' p) : IsOrthogonal i p := by
  intro u v huv
  have hwr : hr.r.left ≫ i = i' ≫ hr.r.right := hr.r.w
  have hwi : i ≫ hr.i.right = hr.i.left ≫ i' := hr.i.w.symm
  have hcomm : (hr.r.left ≫ u) ≫ p = i' ≫ (hr.r.right ≫ v) := by
    rw [Category.assoc, huv, ← Category.assoc, hwr, Category.assoc]
  obtain ⟨d', ⟨hd'l, hd'r⟩, hd'u⟩ := hi' (hr.r.left ≫ u) (hr.r.right ≫ v) hcomm
  refine ⟨hr.i.right ≫ d', ⟨?_, ?_⟩, ?_⟩
  · rw [← Category.assoc, hwi, Category.assoc, hd'l, ← Category.assoc, hr.retract_left,
      Category.id_comp]
  · rw [Category.assoc, hd'r, ← Category.assoc, hr.retract_right, Category.id_comp]
  · rintro d ⟨hdl, hdr⟩
    have hd'_eq : hr.r.right ≫ d = d' := hd'u (hr.r.right ≫ d) ⟨?_, ?_⟩
    · rw [← hd'_eq, ← Category.assoc, hr.retract_right, Category.id_comp]
    · rw [← Category.assoc, ← hwr, Category.assoc, hdl]
    · rw [Category.assoc, hdr]

lemma isOrthogonal_of_isPushout_left {A B A' B' X Y : C} {i : A ⟶ B} {i' : A' ⟶ B'}
    {f : A ⟶ A'} {g : B ⟶ B'} {p : X ⟶ Y}
    (hpo : IsPushout f i i' g) (hi : IsOrthogonal i p) : IsOrthogonal i' p := by
  intro u v huv
  have hcomm : (f ≫ u) ≫ p = i ≫ (g ≫ v) := by
    rw [Category.assoc, huv, ← Category.assoc, hpo.w, Category.assoc]
  obtain ⟨d₀, ⟨hd₀l, hd₀r⟩, hd₀u⟩ := hi (f ≫ u) (g ≫ v) hcomm
  let d : B' ⟶ X := hpo.desc u d₀ hd₀l.symm
  refine ⟨d, ⟨hpo.inl_desc u d₀ hd₀l.symm, ?_⟩, ?_⟩
  · apply hpo.hom_ext
    · rw [← Category.assoc, hpo.inl_desc, huv]
    · rw [← Category.assoc, hpo.inr_desc, hd₀r]
  · rintro d₁ ⟨hd₁l, hd₁r⟩
    apply hpo.hom_ext
    · rw [hd₁l, hpo.inl_desc]
    · rw [hpo.inr_desc]
      apply hd₀u (g ≫ d₁)
      refine ⟨?_, ?_⟩
      · rw [← Category.assoc, ← hpo.w, Category.assoc, hd₁l]
      · rw [Category.assoc, hd₁r]

lemma hasLiftingProperty_of_isOrthogonal {A B X Y : C} {i : A ⟶ B} {p : X ⟶ Y}
    (h : IsOrthogonal i p) : HasLiftingProperty i p where
  sq_hasLift {u v} sq := ⟨⟨{
    l := (h u v sq.w).choose
    fac_left := (h u v sq.w).choose_spec.1.1
    fac_right := (h u v sq.w).choose_spec.1.2 }⟩⟩

lemma isSaturated_leftOrth (W : MorphismProperty C) : IsSaturated (leftOrth W) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact
      { id_mem := fun X => leftOrth_id W X
        comp_mem := fun _ _ hf hg _ _ p hp => isOrthogonal_comp_left (hf p hp) (hg p hp) }
  · exact ⟨fun hr hg _ _ p hp => isOrthogonal_of_retract_left hr (hg p hp)⟩
  · exact ⟨fun hpo hf _ _ p hp => isOrthogonal_of_isPushout_left hpo (hf p hp)⟩
  · refine ⟨fun J _ _ _ _ => ⟨fun X Y f ⟨h⟩ => ?_⟩⟩
    intro Z T p hp u v huv
    have hllp : W.llp f := by
      have h' : W.llp.TransfiniteCompositionOfShape J f :=
        { toTransfiniteCompositionOfShape := h.toTransfiniteCompositionOfShape
          map_mem := fun j hj _ _ q hq =>
            hasLiftingProperty_of_isOrthogonal (h.map_mem j hj q hq) }
      exact MorphismProperty.transfiniteCompositionsOfShape_le W.llp J f ⟨h'⟩
    have hLift : HasLiftingProperty f p := hllp p hp
    have hsq : CommSq u f p v := ⟨huv⟩
    have hex : ∃ d : Y ⟶ Z, f ≫ d = u ∧ d ≫ p = v :=
      ⟨hsq.lift, hsq.fac_left, hsq.fac_right⟩
    obtain ⟨d₀, hd₀l, hd₀r⟩ := hex
    refine ⟨d₀, ⟨hd₀l, hd₀r⟩, ?_⟩
    rintro d ⟨hdl, hdr⟩
    have hincl : ∀ j : J, h.incl.app j ≫ d = h.incl.app j ≫ d₀ := by
      intro j
      induction j using WellFoundedLT.induction with
      | ind j ih =>
        by_cases hbot : j = ⊥
        · subst hbot
          have h1 : h.isoBot.inv ≫ (h.incl.app ⊥ ≫ d) = h.isoBot.inv ≫ (h.incl.app ⊥ ≫ d₀) := by
            rw [← Category.assoc, ← Category.assoc, h.fac, hdl, hd₀l]
          exact (cancel_epi h.isoBot.inv).1 h1
        · by_cases hlim : Order.IsSuccLimit j
          · have := h.isWellOrderContinuous
            have hc := h.F.isColimitOfIsWellOrderContinuous j hlim
            apply hc.hom_ext
            rintro ⟨k, hk⟩
            have hcomp : h.F.map (homOfLE (le_of_lt hk)) ≫ h.incl.app j = h.incl.app k := by
              have hn := h.incl.naturality (homOfLE (le_of_lt hk))
              dsimp at hn
              rw [Category.comp_id] at hn
              exact hn
            change h.F.map (homOfLE (le_of_lt hk)) ≫ h.incl.app j ≫ d =
              h.F.map (homOfLE (le_of_lt hk)) ≫ h.incl.app j ≫ d₀
            rw [← Category.assoc, ← Category.assoc, hcomp]
            exact ih k hk
          · have hnotmin : ¬ IsMin j := fun hm => hbot (le_antisymm (hm bot_le) bot_le)
            have hnotpre : ¬ Order.IsSuccPrelimit j :=
              (Order.not_isSuccLimit_iff.1 hlim).resolve_left hnotmin
            have hcov : ∃ k, k ⋖ j := Order.not_isSuccPrelimit_iff.1 hnotpre
            obtain ⟨k, hkj⟩ := hcov
            have hsucc : Order.succ k = j := hkj.succ_eq
            have hk_lt : k < j := hkj.lt
            have hnotmax : ¬ IsMax k := not_isMax_of_lt hk_lt
            have hk_eq : h.incl.app k ≫ d = h.incl.app k ≫ d₀ := ih k hk_lt
            subst hsucc
            have hstep : IsOrthogonal (h.F.map (homOfLE (Order.le_succ k))) p :=
              h.map_mem k hnotmax p hp
            have hw : (h.incl.app k ≫ d₀) ≫ p =
                h.F.map (homOfLE (Order.le_succ k)) ≫ (h.incl.app (Order.succ k) ≫ v) := by
              rw [Category.assoc, hd₀r, ← Category.assoc]
              have hn := h.incl.naturality (homOfLE (Order.le_succ k))
              dsimp at hn
              rw [Category.comp_id] at hn
              rw [hn]
            obtain ⟨dstep, _, hunq⟩ := hstep (h.incl.app k ≫ d₀)
              (h.incl.app (Order.succ k) ≫ v) hw
            have h1 : h.incl.app (Order.succ k) ≫ d = dstep := hunq _ ⟨?_, ?_⟩
            · have h2 : h.incl.app (Order.succ k) ≫ d₀ = dstep := hunq _ ⟨?_, ?_⟩
              · rw [h1, h2]
              · have hn := h.incl.naturality (homOfLE (Order.le_succ k))
                dsimp at hn; rw [Category.comp_id] at hn
                rw [← Category.assoc, hn]
              · rw [Category.assoc, hd₀r]
            · have hn := h.incl.naturality (homOfLE (Order.le_succ k))
              dsimp at hn; rw [Category.comp_id] at hn
              rw [← Category.assoc, hn, hk_eq]
            · rw [Category.assoc, hdr]
    exact h.isColimit.hom_ext hincl

lemma saturation_le_leftOrth_rightOrth (W : MorphismProperty C) :
    saturation W ≤ leftOrth (rightOrth W) := by
  intro X Y f hf
  exact hf (leftOrth (rightOrth W)) (fun _ _ g hg _ _ p hp => hp g hg)
    (isSaturated_leftOrth (rightOrth W))

end SaturationLeftOrth

/-! ### Part 4: Counterexample for reflectiveness, semi-left-exactness, and simplicity -/

section Counterexample

/-- Single-object category `B(ℤ/2)` with morphisms `Bool` under `xor`. -/
inductive BZ2 : Type 0
  | star : BZ2
  deriving DecidableEq

instance : SmallCategory BZ2 where
  Hom _ _ := Bool
  id _ := false
  comp a b := xor a b
  id_comp a := by cases a <;> rfl
  comp_id a := by cases a <;> rfl
  assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

abbrev Psh1 : Type 1 := BZ2ᵒᵖ ⥤ Type 0
abbrev Psh2 : Type 1 := (BZ2 × BZ2)ᵒᵖ ⥤ Type 0

lemma app_congr {α β : Type 0} {f g : α ⟶ β} (h : f = g) (x : α) : f x = g x :=
  congrArg (fun k : α ⟶ β => k x) h

abbrev flip1 : BZ2.star ⟶ BZ2.star := true
abbrev flipL : (BZ2.star, BZ2.star) ⟶ (BZ2.star, BZ2.star) := (true, false)
abbrev flipR : (BZ2.star, BZ2.star) ⟶ (BZ2.star, BZ2.star) := (false, true)
abbrev flipLR : (BZ2.star, BZ2.star) ⟶ (BZ2.star, BZ2.star) := (true, true)

def inv1 (X : Psh1) (x : X.obj (op BZ2.star)) : X.obj (op BZ2.star) :=
  X.map (op flip1) x

lemma inv1_inv1 (X : Psh1) (x : X.obj (op BZ2.star)) : inv1 X (inv1 X x) = x := by
  have h : flip1 ≫ flip1 = 𝟙 BZ2.star := rfl
  have hm := congrArg (fun (g : X.obj (op BZ2.star) ⟶ X.obj (op BZ2.star)) => g x)
    (X.map_comp (op flip1) (op flip1))
  change X.map (op (flip1 ≫ flip1)) x = inv1 X (inv1 X x) at hm
  rw [← hm, h]
  change X.map (𝟙 _) x = x
  rw [X.map_id]
  rfl

lemma map_inv1 {X Y : Psh1} (f : X ⟶ Y) (x : X.obj (op BZ2.star)) :
    f.app (op BZ2.star) (inv1 X x) = inv1 Y (f.app (op BZ2.star) x) := by
  have h := congrArg (fun (g : X.obj (op BZ2.star) ⟶ Y.obj (op BZ2.star)) => g x)
    (f.naturality (op flip1))
  exact h

lemma psh1_hom_ext {X Y : Psh1} {f g : X ⟶ Y}
    (h : ∀ x, f.app (op BZ2.star) x = g.app (op BZ2.star) x) : f = g := by
  ext ⟨⟨⟩⟩ x
  exact h x

abbrev mkPsh1 (S : Type 0) (σ : S → S) (hσ : ∀ x, σ (σ x) = x) : Psh1 where
  obj _ := S
  map := fun f => if (f.unop : Bool) then TypeCat.ofHom σ else TypeCat.ofHom id
  map_id := fun _ => rfl
  map_comp := fun {a b c} f g => by
    rcases a with ⟨⟨⟩⟩; rcases b with ⟨⟨⟩⟩; rcases c with ⟨⟨⟩⟩
    rcases f with ⟨fb⟩; rcases g with ⟨gb⟩
    change Bool at fb gb
    cases fb <;> cases gb <;> ext x
    · rfl
    · rfl
    · rfl
    · exact (hσ x).symm

@[simp]
lemma inv1_mkPsh1 (S : Type 0) (σ : S → S) (hσ : ∀ x, σ (σ x) = x) (x : S) :
    inv1 (mkPsh1 S σ hσ) x = σ x := rfl

abbrev mkPsh1Hom {X Y : Psh1} (f : X.obj (op BZ2.star) → Y.obj (op BZ2.star))
    (hf : ∀ x, f (inv1 X x) = inv1 Y (f x)) : X ⟶ Y where
  app := fun _ => TypeCat.ofHom f
  naturality := fun {a b} g => by
    rcases a with ⟨⟨⟩⟩; rcases b with ⟨⟨⟩⟩; rcases g with ⟨gb⟩
    change Bool at gb
    cases gb
    · change X.map (𝟙 _) ≫ TypeCat.ofHom f = TypeCat.ofHom f ≫ Y.map (𝟙 _)
      rw [X.map_id, Y.map_id]; rfl
    · ext x
      exact hf x

def invL (Z : Psh2) (z : Z.obj (op (BZ2.star, BZ2.star))) :
    Z.obj (op (BZ2.star, BZ2.star)) :=
  Z.map (op flipL) z

def invR (Z : Psh2) (z : Z.obj (op (BZ2.star, BZ2.star))) :
    Z.obj (op (BZ2.star, BZ2.star)) :=
  Z.map (op flipR) z

lemma invL_invL (Z : Psh2) (z : Z.obj (op (BZ2.star, BZ2.star))) :
    invL Z (invL Z z) = z := by
  have h : flipL ≫ flipL = 𝟙 (BZ2.star, BZ2.star) := rfl
  have hm := congrArg (fun (g : Z.obj (op (BZ2.star, BZ2.star)) ⟶
      Z.obj (op (BZ2.star, BZ2.star))) => g z) (Z.map_comp (op flipL) (op flipL))
  change Z.map (op (flipL ≫ flipL)) z = invL Z (invL Z z) at hm
  rw [← hm, h]
  change Z.map (𝟙 _) z = z
  rw [Z.map_id]
  rfl

lemma invR_invR (Z : Psh2) (z : Z.obj (op (BZ2.star, BZ2.star))) :
    invR Z (invR Z z) = z := by
  have h : flipR ≫ flipR = 𝟙 (BZ2.star, BZ2.star) := rfl
  have hm := congrArg (fun (g : Z.obj (op (BZ2.star, BZ2.star)) ⟶
      Z.obj (op (BZ2.star, BZ2.star))) => g z) (Z.map_comp (op flipR) (op flipR))
  change Z.map (op (flipR ≫ flipR)) z = invR Z (invR Z z) at hm
  rw [← hm, h]
  change Z.map (𝟙 _) z = z
  rw [Z.map_id]
  rfl

lemma invL_invR (Z : Psh2) (z : Z.obj (op (BZ2.star, BZ2.star))) :
    invL Z (invR Z z) = invR Z (invL Z z) := by
  have h1 := congrArg (fun (g : Z.obj (op (BZ2.star, BZ2.star)) ⟶
      Z.obj (op (BZ2.star, BZ2.star))) => g z) (Z.map_comp (op flipR) (op flipL))
  have h2 := congrArg (fun (g : Z.obj (op (BZ2.star, BZ2.star)) ⟶
      Z.obj (op (BZ2.star, BZ2.star))) => g z) (Z.map_comp (op flipL) (op flipR))
  change Z.map (op flipLR) z = invL Z (invR Z z) at h1
  change Z.map (op flipLR) z = invR Z (invL Z z) at h2
  rw [← h1, h2]

lemma map_invL {Z W : Psh2} (f : Z ⟶ W) (z : Z.obj (op (BZ2.star, BZ2.star))) :
    f.app (op (BZ2.star, BZ2.star)) (invL Z z) = invL W (f.app (op (BZ2.star, BZ2.star)) z) := by
  have h := congrArg (fun (g : Z.obj (op (BZ2.star, BZ2.star)) ⟶
      W.obj (op (BZ2.star, BZ2.star))) => g z) (f.naturality (op flipL))
  exact h

lemma map_invR {Z W : Psh2} (f : Z ⟶ W) (z : Z.obj (op (BZ2.star, BZ2.star))) :
    f.app (op (BZ2.star, BZ2.star)) (invR Z z) = invR W (f.app (op (BZ2.star, BZ2.star)) z) := by
  have h := congrArg (fun (g : Z.obj (op (BZ2.star, BZ2.star)) ⟶
      W.obj (op (BZ2.star, BZ2.star))) => g z) (f.naturality (op flipR))
  exact h

lemma psh2_hom_ext {Z W : Psh2} {f g : Z ⟶ W}
    (h : ∀ z, f.app (op (BZ2.star, BZ2.star)) z = g.app (op (BZ2.star, BZ2.star)) z) : f = g := by
  ext ⟨⟨⟨⟩, ⟨⟩⟩⟩ z
  exact h z

abbrev mkPsh2 (S : Type 0) (σL σR : S → S)
    (hL : ∀ x, σL (σL x) = x) (hR : ∀ x, σR (σR x) = x)
    (hLR : ∀ x, σL (σR x) = σR (σL x)) : Psh2 where
  obj _ := S
  map := fun f =>
    match (f.unop.1 : Bool), (f.unop.2 : Bool) with
    | false, false => TypeCat.ofHom id
    | true, false => TypeCat.ofHom σL
    | false, true => TypeCat.ofHom σR
    | true, true => TypeCat.ofHom (fun x => σL (σR x))
  map_id := fun _ => rfl
  map_comp := fun {a b c} f g => by
    rcases a with ⟨⟨⟨⟩, ⟨⟩⟩⟩; rcases b with ⟨⟨⟨⟩, ⟨⟩⟩⟩; rcases c with ⟨⟨⟨⟩, ⟨⟩⟩⟩
    rcases f with ⟨⟨fl, fr⟩⟩; rcases g with ⟨⟨gl, gr⟩⟩
    change Bool at fl fr gl gr
    cases fl <;> cases fr <;> cases gl <;> cases gr <;> ext x
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact (hR x).symm
    · rfl
    · change σL x = σL (σR (σR x)); rw [hR]
    · rfl
    · exact hLR x
    · exact (hL x).symm
    · change σR x = σL (σR (σL x)); rw [← hLR, hL]
    · rfl
    · change σL x = σR (σL (σR x)); rw [← hLR, hR]
    · change σR x = σL (σL (σR x)); rw [hL]
    · change x = σL (σR (σL (σR x))); rw [← hLR (σR x), hL, hR]

@[simp]
lemma invL_mkPsh2 (S : Type 0) (σL σR : S → S)
    (hL : ∀ x, σL (σL x) = x) (hR : ∀ x, σR (σR x) = x)
    (hLR : ∀ x, σL (σR x) = σR (σL x)) (x : S) :
    invL (mkPsh2 S σL σR hL hR hLR) x = σL x := rfl

@[simp]
lemma invR_mkPsh2 (S : Type 0) (σL σR : S → S)
    (hL : ∀ x, σL (σL x) = x) (hR : ∀ x, σR (σR x) = x)
    (hLR : ∀ x, σL (σR x) = σR (σL x)) (x : S) :
    invR (mkPsh2 S σL σR hL hR hLR) x = σR x := rfl

abbrev mkPsh2Hom {Z W : Psh2}
    (f : Z.obj (op (BZ2.star, BZ2.star)) → W.obj (op (BZ2.star, BZ2.star)))
    (hL : ∀ z, f (invL Z z) = invL W (f z))
    (hR : ∀ z, f (invR Z z) = invR W (f z)) : Z ⟶ W where
  app := fun _ => TypeCat.ofHom f
  naturality := fun {a b} g => by
    rcases a with ⟨⟨⟨⟩, ⟨⟩⟩⟩; rcases b with ⟨⟨⟨⟩, ⟨⟩⟩⟩; rcases g with ⟨⟨gl, gr⟩⟩
    change Bool at gl gr
    cases gl <;> cases gr <;> ext z
    · change f (Z.map (𝟙 _) z) = W.map (𝟙 _) (f z)
      rw [Z.map_id, W.map_id]; rfl
    · exact hR z
    · exact hL z
    · have hz : Z.map (op flipLR) z = invL Z (invR Z z) :=
        congrArg (fun (k : Z.obj (op (BZ2.star, BZ2.star)) ⟶
            Z.obj (op (BZ2.star, BZ2.star))) => k z) (Z.map_comp (op flipR) (op flipL))
      have hw : W.map (op flipLR) (f z) = invL W (invR W (f z)) :=
        congrArg (fun (k : W.obj (op (BZ2.star, BZ2.star)) ⟶
            W.obj (op (BZ2.star, BZ2.star))) => k (f z)) (W.map_comp (op flipR) (op flipL))
      change f (Z.map (op flipLR) z) = W.map (op flipLR) (f z)
      rw [hz, hw, hL, hR]

/-! #### Presentable tensor product `Psh1 ⊗ Psh1 ≃ Psh2` -/

abbrev tensorZ2 : Psh1 × Psh1 ⥤ Psh2 where
  obj p := mkPsh2 (p.1.obj (op BZ2.star) × p.2.obj (op BZ2.star))
    (fun q => (inv1 p.1 q.1, q.2))
    (fun q => (q.1, inv1 p.2 q.2))
    (fun q => Prod.ext (inv1_inv1 p.1 q.1) rfl)
    (fun q => Prod.ext rfl (inv1_inv1 p.2 q.2))
    (fun _ => rfl)
  map f := mkPsh2Hom (fun q => (f.1.app (op BZ2.star) q.1, f.2.app (op BZ2.star) q.2))
    (fun q => Prod.ext (map_inv1 f.1 q.1) rfl)
    (fun q => Prod.ext rfl (map_inv1 f.2 q.2))
  map_id _ := psh2_hom_ext (fun _ => rfl)
  map_comp _ _ := psh2_hom_ext (fun _ => rfl)

abbrev phiObj (Z : Psh2) : Psh1ᵒᵖ ⥤ Psh1 where
  obj X := mkPsh1
    { φ : X.unop.obj (op BZ2.star) → Z.obj (op (BZ2.star, BZ2.star)) //
      ∀ x, φ (inv1 X.unop x) = invL Z (φ x) }
    (fun φ => ⟨fun x => invR Z (φ.1 x), fun x => by dsimp only; rw [φ.2 x, invL_invR]⟩)
    (fun φ => Subtype.ext (funext fun x => invR_invR Z (φ.1 x)))
  map f := mkPsh1Hom
    (fun φ => ⟨fun x => φ.1 (f.unop.app (op BZ2.star) x),
      fun x => by dsimp only; rw [map_inv1, φ.2]⟩)
    (fun _ => rfl)
  map_id _ := psh1_hom_ext (fun _ => rfl)
  map_comp _ _ := psh1_hom_ext (fun _ => rfl)

abbrev phiLeft (Z : Psh2) : Psh1 ⥤ Psh1ᵒᵖ where
  obj Y := op (mkPsh1
    { ψ : Y.obj (op BZ2.star) → Z.obj (op (BZ2.star, BZ2.star)) //
      ∀ y, ψ (inv1 Y y) = invR Z (ψ y) }
    (fun ψ => ⟨fun y => invL Z (ψ.1 y), fun y => by dsimp only; rw [ψ.2 y, invL_invR]⟩)
    (fun ψ => Subtype.ext (funext fun y => invL_invL Z (ψ.1 y))))
  map g := op (mkPsh1Hom
    (fun ψ => ⟨fun y => ψ.1 (g.app (op BZ2.star) y),
      fun y => by dsimp only; rw [map_inv1, ψ.2]⟩)
    (fun _ => rfl))
  map_id _ := Quiver.Hom.unop_inj (psh1_hom_ext (fun _ => rfl))
  map_comp _ _ := Quiver.Hom.unop_inj (psh1_hom_ext (fun _ => rfl))

def phiAdj (Z : Psh2) : phiLeft Z ⊣ phiObj Z :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Y X =>
        { toFun := fun h => mkPsh1Hom
            (fun y => ⟨fun x => (h.unop.app (op BZ2.star) x).1 y,
              fun x => by
                have := congrArg Subtype.val (map_inv1 h.unop x)
                exact congrFun this y⟩)
            (fun y => Subtype.ext (funext fun x => (h.unop.app (op BZ2.star) x).2 y))
          invFun := fun k => op (mkPsh1Hom
            (fun x => ⟨fun y => (k.app (op BZ2.star) y).1 x,
              fun y => by
                have := congrArg Subtype.val (map_inv1 k y)
                exact congrFun this x⟩)
            (fun x => Subtype.ext (funext fun y => (k.app (op BZ2.star) y).2 x)))
          left_inv := fun _ => Quiver.Hom.unop_inj (psh1_hom_ext (fun _ => Subtype.ext rfl))
          right_inv := fun _ => psh1_hom_ext (fun _ => Subtype.ext rfl) }
      homEquiv_naturality_left_symm := fun _ _ =>
        Quiver.Hom.unop_inj (psh1_hom_ext (fun _ => Subtype.ext rfl))
      homEquiv_naturality_right := fun _ _ =>
        psh1_hom_ext (fun _ => Subtype.ext rfl) }

abbrev phiFunctor : Psh2 ⥤ FunR Psh1 Psh1 where
  obj Z := ⟨phiObj Z, (phiAdj Z).isRightAdjoint⟩
  map α := ObjectProperty.homMk
    { app := fun _ => mkPsh1Hom
        (fun φ => ⟨fun x => α.app (op (BZ2.star, BZ2.star)) (φ.1 x),
          fun x => by dsimp only; rw [φ.2 x, map_invL]⟩)
        (fun φ => Subtype.ext (funext fun x => map_invR α (φ.1 x)))
      naturality := fun _ _ _ => psh1_hom_ext (fun _ => Subtype.ext rfl) }
  map_id _ := by
    apply InducedCategory.hom_ext
    apply NatTrans.ext; funext _; apply psh1_hom_ext; intro _; exact Subtype.ext rfl
  map_comp _ _ := by
    apply InducedCategory.hom_ext
    apply NatTrans.ext; funext _; apply psh1_hom_ext; intro _; exact Subtype.ext rfl

abbrev y1 : Psh1 := mkPsh1 Bool (! ·) Bool.not_not

abbrev sigmaY1 : y1 ⟶ y1 := mkPsh1Hom (! ·) (fun _ => rfl)

lemma sigmaY1_comp_sigmaY1 : sigmaY1 ≫ sigmaY1 = 𝟙 y1 :=
  psh1_hom_ext (fun b => Bool.not_not b)

def y1HomEquiv (X : Psh1) : (y1 ⟶ X) ≃ X.obj (op BZ2.star) where
  toFun f := f.app (op BZ2.star) false
  invFun x := mkPsh1Hom (fun b => if b then inv1 X x else x)
    (fun b => by
      cases b
      · rfl
      · exact (inv1_inv1 X x).symm)
  left_inv f := psh1_hom_ext (fun b => by
    cases b
    · rfl
    · exact (map_inv1 f false).symm)
  right_inv _ := rfl

lemma y1HomEquiv_symm_inv1 (X : Psh1) (x : X.obj (op BZ2.star)) :
    (y1HomEquiv X).symm (inv1 X x) = sigmaY1 ≫ (y1HomEquiv X).symm x :=
  psh1_hom_ext (fun b => by
    cases b
    · rfl
    · exact inv1_inv1 X x)

lemma y1HomEquiv_symm_comp {X Y : Psh1} (f : X ⟶ Y) (x : X.obj (op BZ2.star)) :
    (y1HomEquiv X).symm x ≫ f = (y1HomEquiv Y).symm (f.app (op BZ2.star) x) :=
  psh1_hom_ext (fun b => by
    cases b
    · rfl
    · exact map_inv1 f x)

abbrev psiFunctor : FunR Psh1 Psh1 ⥤ Psh2 where
  obj F := mkPsh2 ((F.obj.obj (op y1)).obj (op BZ2.star))
    (fun z => (F.obj.map (op sigmaY1)).app (op BZ2.star) z)
    (fun z => inv1 (F.obj.obj (op y1)) z)
    (fun z => by
      have hm := congrArg (fun (g : (F.obj.obj (op y1)).obj (op BZ2.star) ⟶
          (F.obj.obj (op y1)).obj (op BZ2.star)) => g z)
        (congrArg (fun η => η.app (op BZ2.star))
          (F.obj.map_comp (op sigmaY1) (op sigmaY1)))
      change (F.obj.map (op (sigmaY1 ≫ sigmaY1))).app (op BZ2.star) z =
        (F.obj.map (op sigmaY1)).app (op BZ2.star)
          ((F.obj.map (op sigmaY1)).app (op BZ2.star) z) at hm
      rw [← hm, sigmaY1_comp_sigmaY1]
      change (F.obj.map (𝟙 _)).app (op BZ2.star) z = z
      rw [F.obj.map_id]
      rfl)
    (fun z => inv1_inv1 _ z)
    (fun z => map_inv1 (F.obj.map (op sigmaY1)) z)
  map α := mkPsh2Hom ((α.hom.app (op y1)).app (op BZ2.star))
    (fun z => app_congr (congrArg (fun η => η.app (op BZ2.star))
      (α.hom.naturality (op sigmaY1))) z)
    (fun z => map_inv1 (α.hom.app (op y1)) z)
  map_id _ := psh2_hom_ext (fun _ => rfl)
  map_comp _ _ := psh2_hom_ext (fun _ => rfl)

def unitZ2Iso : 𝟭 Psh2 ≅ phiFunctor ⋙ psiFunctor :=
  NatIso.ofComponents (fun Z =>
    { hom := mkPsh2Hom
        (fun z => ⟨fun b => if b then invL Z z else z,
          fun b => by
            cases b
            · rfl
            · exact (invL_invL Z z).symm⟩)
        (fun z => Subtype.ext (funext fun b => by
          cases b
          · rfl
          · exact invL_invL Z z))
        (fun z => Subtype.ext (funext fun b => by
          cases b
          · rfl
          · exact invL_invR Z z))
      inv := mkPsh2Hom (fun φ => φ.1 false)
        (fun φ => by
          change φ.1 true = invL Z (φ.1 false)
          exact φ.2 false)
        (fun _ => rfl)
      hom_inv_id := psh2_hom_ext (fun _ => rfl)
      inv_hom_id := psh2_hom_ext (fun φ => Subtype.ext (funext fun b => by
        cases b
        · rfl
        · exact (φ.2 false).symm)) })
    (fun f => psh2_hom_ext (fun z => Subtype.ext (funext fun b => by
      cases b
      · rfl
      · exact (map_invL f z).symm)))

def counitInvHom (F : FunR Psh1 Psh1) : F.obj ⟶ phiObj (psiFunctor.obj F) where
  app X := mkPsh1Hom
    (fun z => ⟨fun x => (F.obj.map (op ((y1HomEquiv X.unop).symm x))).app (op BZ2.star) z,
      fun x => by
        dsimp only
        rw [y1HomEquiv_symm_inv1]
        exact app_congr (congrArg (fun η => η.app (op BZ2.star))
          (F.obj.map_comp (op ((y1HomEquiv X.unop).symm x)) (op sigmaY1))) z⟩)
    (fun z => Subtype.ext (funext fun x =>
      map_inv1 (F.obj.map (op ((y1HomEquiv X.unop).symm x))) z))
  naturality X Y f := psh1_hom_ext (fun z => Subtype.ext (funext fun y => by
    change (F.obj.map (op ((y1HomEquiv Y.unop).symm y))).app (op BZ2.star)
        ((F.obj.map f).app (op BZ2.star) z) =
      (F.obj.map (op ((y1HomEquiv X.unop).symm (f.unop.app (op BZ2.star) y)))).app (op BZ2.star) z
    rw [← y1HomEquiv_symm_comp]
    exact (app_congr (congrArg (fun η => η.app (op BZ2.star))
      (F.obj.map_comp f (op ((y1HomEquiv Y.unop).symm y)))) z).symm))

instance funR_isRightAdjoint (F : FunR Psh1 Psh1) : F.obj.IsRightAdjoint := F.property

noncomputable def counitZ2Iso : psiFunctor ⋙ phiFunctor ≅ 𝟭 (FunR Psh1 Psh1) :=
  (NatIso.ofComponents (fun (F : FunR Psh1 Psh1) =>
    let adj := Adjunction.ofIsRightAdjoint F.obj
    let opEq : (y1 ⟶ (F.obj.leftAdjoint.obj y1).unop) ≃ (F.obj.leftAdjoint.obj y1 ⟶ op y1) :=
      { toFun := fun g => g.op
        invFun := fun g => g.unop
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eL : (F.obj.leftAdjoint.obj y1).unop.obj (op BZ2.star) ≃
        (F.obj.obj (op y1)).obj (op BZ2.star) :=
      (y1HomEquiv _).symm.trans (opEq.trans ((adj.homEquiv y1 (op y1)).trans (y1HomEquiv _)))
    let heL_inv : ∀ w, eL (inv1 (F.obj.leftAdjoint.obj y1).unop w) =
        (F.obj.map (op sigmaY1)).app (op BZ2.star) (eL w) := by
      intro w
      dsimp [eL, opEq]
      rw [y1HomEquiv_symm_inv1, op_comp, adj.homEquiv_naturality_right]
      rfl
    let toF : (phiObj (psiFunctor.obj F)) ⟶ F.obj :=
      { app := fun X => mkPsh1Hom
          (fun φ =>
            let h : X.unop ⟶ (F.obj.leftAdjoint.obj y1).unop :=
              mkPsh1Hom (fun x => eL.symm (φ.1 x)) (fun x => by
                apply eL.injective
                rw [heL_inv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
                exact φ.2 x)
            y1HomEquiv _ (adj.homEquiv y1 X h.op))
          (fun φ => by
            let h : X.unop ⟶ (F.obj.leftAdjoint.obj y1).unop :=
              mkPsh1Hom (fun x => eL.symm (φ.1 x)) (fun x => by
                apply eL.injective
                rw [heL_inv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
                exact φ.2 x)
            have hσ : (mkPsh1Hom (fun x => eL.symm (inv1 (F.obj.obj (op y1)) (φ.1 x)))
                (fun x => by
                  apply eL.injective
                  rw [heL_inv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
                  have := φ.2 x
                  dsimp at this ⊢
                  rw [this, map_inv1])).op =
                F.obj.leftAdjoint.map sigmaY1 ≫ h.op := by
              apply Quiver.Hom.unop_inj
              apply psh1_hom_ext
              intro x
              apply eL.injective
              change eL (eL.symm (inv1 (F.obj.obj (op y1)) (φ.1 x))) = _
              rw [Equiv.apply_symm_apply]
              change inv1 (F.obj.obj (op y1)) (φ.1 x) =
                (y1HomEquiv (F.obj.obj (op y1))) ((adj.homEquiv y1 (op y1))
                  ((y1HomEquiv (F.obj.leftAdjoint.obj y1).unop).symm
                    ((F.obj.leftAdjoint.map sigmaY1).unop.app (op BZ2.star) (eL.symm (φ.1 x)))).op)
              have hcomp : ((y1HomEquiv _).symm
                  ((F.obj.leftAdjoint.map sigmaY1).unop.app (op BZ2.star) (eL.symm (φ.1 x)))).op =
                  F.obj.leftAdjoint.map sigmaY1 ≫ ((y1HomEquiv _).symm (eL.symm (φ.1 x))).op := by
                apply Quiver.Hom.unop_inj
                exact (y1HomEquiv_symm_comp (F.obj.leftAdjoint.map sigmaY1).unop _).symm
              rw [hcomp, adj.homEquiv_naturality_left]
              have h1 : inv1 (F.obj.obj (op y1)) (φ.1 x) =
                  inv1 (F.obj.obj (op y1)) ((adj.homEquiv y1 (op y1)
                    ((y1HomEquiv _).symm (eL.symm (φ.1 x))).op).app (op BZ2.star) false) :=
                congrArg (inv1 (F.obj.obj (op y1))) (Equiv.apply_symm_apply eL (φ.1 x)).symm
              exact h1.trans (map_inv1 (adj.homEquiv y1 (op y1)
                ((y1HomEquiv _).symm (eL.symm (φ.1 x))).op) false).symm
            change y1HomEquiv (F.obj.obj X) (adj.homEquiv y1 X
              (mkPsh1Hom (fun x => eL.symm (inv1 (F.obj.obj (op y1)) (φ.1 x))) _).op) = _
            rw [hσ, adj.homEquiv_naturality_left]
            exact map_inv1 (adj.homEquiv y1 X h.op) false)
        naturality := fun X Y f => psh1_hom_ext (fun φ => by
          let h1 : Y.unop ⟶ (F.obj.leftAdjoint.obj y1).unop :=
            mkPsh1Hom (fun x => eL.symm (φ.1 (f.unop.app (op BZ2.star) x))) (fun x => by
              apply eL.injective
              rw [heL_inv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
              dsimp only; rw [map_inv1, φ.2]; rfl)
          let h2 : X.unop ⟶ (F.obj.leftAdjoint.obj y1).unop :=
            mkPsh1Hom (fun x => eL.symm (φ.1 x)) (fun x => by
              apply eL.injective
              rw [heL_inv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
              exact φ.2 x)
          have hc : h1.op = h2.op ≫ f := by
            apply Quiver.Hom.unop_inj
            exact psh1_hom_ext (fun _ => rfl)
          change y1HomEquiv (F.obj.obj Y) (adj.homEquiv y1 Y h1.op) =
            (F.obj.map f).app (op BZ2.star) (y1HomEquiv (F.obj.obj X) (adj.homEquiv y1 X h2.op))
          rw [hc, adj.homEquiv_naturality_right]
          rfl) }
    { hom := @ObjectProperty.homMk _ _ _ F ((psiFunctor ⋙ phiFunctor).obj F) (counitInvHom F)
      inv := @ObjectProperty.homMk _ _ _ ((psiFunctor ⋙ phiFunctor).obj F) F toF
      hom_inv_id := by
        apply InducedCategory.hom_ext
        apply NatTrans.ext
        funext X
        apply psh1_hom_ext
        intro z
        dsimp [toF, counitInvHom]
        let hZ : X.unop ⟶ (F.obj.leftAdjoint.obj y1).unop :=
          mkPsh1Hom (fun x => eL.symm ((F.obj.map
              (op ((y1HomEquiv X.unop).symm x))).app (op BZ2.star) z)) (fun x => by
            apply eL.injective
            rw [heL_inv, Equiv.apply_symm_apply, Equiv.apply_symm_apply, y1HomEquiv_symm_inv1]
            exact app_congr (congrArg (fun η => η.app (op BZ2.star))
              (F.obj.map_comp (op ((y1HomEquiv X.unop).symm x)) (op sigmaY1))) z)
        have hEq : hZ.op = (adj.homEquiv y1 X).symm ((y1HomEquiv _).symm z) := by
          apply Quiver.Hom.unop_inj
          apply psh1_hom_ext
          intro x
          apply eL.injective
          change eL (eL.symm _) = _
          rw [Equiv.apply_symm_apply]
          change (F.obj.map (op ((y1HomEquiv X.unop).symm x))).app (op BZ2.star) z =
            (y1HomEquiv (F.obj.obj (op y1))) ((adj.homEquiv y1 (op y1))
              ((y1HomEquiv (F.obj.leftAdjoint.obj y1).unop).symm
                (((adj.homEquiv y1 X).symm ((y1HomEquiv _).symm z)).unop.app (op BZ2.star) x)).op)
          have hcomp : ((y1HomEquiv _).symm
              (((adj.homEquiv y1 X).symm ((y1HomEquiv _).symm z)).unop.app (op BZ2.star) x)).op =
              (adj.homEquiv y1 X).symm ((y1HomEquiv _).symm z) ≫
                (op ((y1HomEquiv X.unop).symm x)) := by
            apply Quiver.Hom.unop_inj
            exact (y1HomEquiv_symm_comp _ x).symm
          rw [hcomp, adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
          rfl
        change (y1HomEquiv (F.obj.obj X)) ((adj.homEquiv y1 X) hZ.op) = z
        rw [hEq, Equiv.apply_symm_apply]
        rfl
      inv_hom_id := by
        apply InducedCategory.hom_ext
        apply NatTrans.ext
        funext X
        apply psh1_hom_ext
        intro φ
        apply Subtype.ext
        funext x
        dsimp [toF, counitInvHom]
        let h : X.unop ⟶ (F.obj.leftAdjoint.obj y1).unop :=
          mkPsh1Hom (fun x => eL.symm (φ.1 x)) (fun x => by
            apply eL.injective
            rw [heL_inv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact φ.2 x)
        have h1 : y1HomEquiv _ (adj.homEquiv y1 X h.op ≫
            F.obj.map (op ((y1HomEquiv X.unop).symm x))) =
            (F.obj.map (op ((y1HomEquiv X.unop).symm x))).app (op BZ2.star)
              (y1HomEquiv _ (adj.homEquiv y1 X h.op)) := rfl
        change (F.obj.map (op ((y1HomEquiv X.unop).symm x))).app (op BZ2.star)
          (y1HomEquiv (F.obj.obj X) (adj.homEquiv y1 X h.op)) = φ.1 x
        rw [← h1, ← adj.homEquiv_naturality_right]
        have hc : h.op ≫ op ((y1HomEquiv X.unop).symm x) =
            op ((y1HomEquiv _).symm (eL.symm (φ.1 x))) := by
          apply Quiver.Hom.unop_inj
          exact y1HomEquiv_symm_comp h x
        rw [hc]
        exact Equiv.apply_symm_apply eL (φ.1 x) })
    (fun {F₁ F₂} α => by
      apply InducedCategory.hom_ext
      apply NatTrans.ext
      funext X
      apply psh1_hom_ext
      intro z
      apply Subtype.ext
      funext x
      dsimp [counitInvHom]
      exact (app_congr (congrArg (fun η => η.app (op BZ2.star))
        (α.hom.naturality (op ((y1HomEquiv X.unop).symm x)))) z).symm)).symm

noncomputable abbrev P_Z2 : PresentableTensorProduct Psh1 Psh1 Psh2 where
  tensor := tensorZ2
  equiv := CategoryTheory.Equivalence.mk phiFunctor psiFunctor unitZ2Iso counitZ2Iso
  homEquiv := fun _ _ _ =>
    { toFun := fun f => mkPsh1Hom
        (fun y => ⟨fun x => f.app (op (BZ2.star, BZ2.star)) (x, y),
          fun x => map_invL f (x, y)⟩)
        (fun y => Subtype.ext (funext fun x => map_invR f (x, y)))
      invFun := fun g => mkPsh2Hom
        (fun p => (g.app (op BZ2.star) p.2).1 p.1)
        (fun p => (g.app (op BZ2.star) p.2).2 p.1)
        (fun p => congrFun (congrArg Subtype.val (map_inv1 g p.2)) p.1)
      left_inv := fun _ => psh2_hom_ext (fun _ => rfl)
      right_inv := fun _ => psh1_hom_ext (fun _ => Subtype.ext rfl) }
  homEquiv_nat_b := fun _ _ => psh1_hom_ext (fun _ => Subtype.ext rfl)
  homEquiv_nat_a := fun _ _ => psh1_hom_ext (fun _ => Subtype.ext rfl)
  homEquiv_nat_t := fun _ _ => psh1_hom_ext (fun _ => Subtype.ext rfl)

/-! #### The orbit-reflection OFS `F_Z2` on `Psh1` -/

abbrev t1 : Psh1 := mkPsh1 PUnit (fun _ => PUnit.unit) (fun _ => rfl)

abbrev gen1 : y1 ⟶ t1 := mkPsh1Hom (fun _ => PUnit.unit) (fun _ => rfl)

def F_Z2_left : MorphismProperty Psh1 :=
  fun X _ e => Function.Surjective (e.app (op BZ2.star)) ∧
    ∀ x₁ x₂, e.app (op BZ2.star) x₁ = e.app (op BZ2.star) x₂ → x₁ = x₂ ∨ x₁ = inv1 X x₂

def F_Z2_right : MorphismProperty Psh1 :=
  fun X Y m => ∀ x, inv1 Y (m.app (op BZ2.star) x) = m.app (op BZ2.star) x → inv1 X x = x

lemma F_Z2_orth {A B X Y : Psh1} {e : A ⟶ B} {m : X ⟶ Y}
    (he : F_Z2_left e) (hm : F_Z2_right m) : IsOrthogonal e m := by
  intro u v huv
  have hwd : ∀ a₁ a₂, e.app (op BZ2.star) a₁ = e.app (op BZ2.star) a₂ →
      u.app (op BZ2.star) a₁ = u.app (op BZ2.star) a₂ := by
    intro a₁ a₂ ha
    rcases he.2 a₁ a₂ ha with rfl | rfl
    · rfl
    · have hfix : inv1 Y (m.app (op BZ2.star) (u.app (op BZ2.star) a₂)) =
          m.app (op BZ2.star) (u.app (op BZ2.star) a₂) := by
        have h1 := congrArg (fun g => g.app (op BZ2.star) a₂) huv
        have h2 := congrArg (fun g => g.app (op BZ2.star) (inv1 A a₂)) huv
        change m.app (op BZ2.star) (u.app (op BZ2.star) a₂) =
            v.app (op BZ2.star) (e.app (op BZ2.star) a₂) at h1
        change m.app (op BZ2.star) (u.app (op BZ2.star) (inv1 A a₂)) =
            v.app (op BZ2.star) (e.app (op BZ2.star) (inv1 A a₂)) at h2
        rw [map_inv1 u, map_inv1 m] at h2
        rw [h2, ha, ← h1]
      rw [map_inv1 u, hm _ hfix]
  let dFun : B.obj (op BZ2.star) → X.obj (op BZ2.star) :=
    fun b => u.app (op BZ2.star) (he.1 b).choose
  have hd_spec : ∀ a, dFun (e.app (op BZ2.star) a) = u.app (op BZ2.star) a :=
    fun a => hwd _ a (he.1 (e.app (op BZ2.star) a)).choose_spec
  let d : B ⟶ X := mkPsh1Hom dFun (fun b => by
    obtain ⟨a, rfl⟩ := he.1 b
    rw [← map_inv1 e, hd_spec, hd_spec, map_inv1 u])
  refine ⟨d, ⟨psh1_hom_ext hd_spec, psh1_hom_ext (fun b => by
    obtain ⟨a, rfl⟩ := he.1 b
    change m.app (op BZ2.star) (dFun (e.app (op BZ2.star) a)) = _
    rw [hd_spec]
    exact congrArg (fun g => g.app (op BZ2.star) a) huv)⟩, ?_⟩
  rintro d' ⟨hd'l, _⟩
  apply psh1_hom_ext
  intro b
  obtain ⟨a, rfl⟩ := he.1 b
  have h1 := congrArg (fun g => g.app (op BZ2.star) a) hd'l
  change d'.app (op BZ2.star) (e.app (op BZ2.star) a) = u.app (op BZ2.star) a at h1
  rw [h1]
  exact (hd_spec a).symm

lemma F_Z2_right_of_orth_gen1 {X Y : Psh1} (m : X ⟶ Y) (h : IsOrthogonal gen1 m) :
    F_Z2_right m := by
  intro x hx
  let u : y1 ⟶ X := (y1HomEquiv X).symm x
  let v : t1 ⟶ Y := mkPsh1Hom (fun _ => m.app (op BZ2.star) x) (fun _ => hx.symm)
  have huv : u ≫ m = gen1 ≫ v := psh1_hom_ext (fun b => by
    cases b
    · rfl
    · change m.app (op BZ2.star) (inv1 X x) = m.app (op BZ2.star) x
      rw [map_inv1, hx])
  obtain ⟨d, ⟨hdl, _⟩, _⟩ := h u v huv
  have h0 := congrArg (fun g => g.app (op BZ2.star) false) hdl
  have h1 := congrArg (fun g => g.app (op BZ2.star) true) hdl
  change d.app (op BZ2.star) PUnit.unit = x at h0
  change d.app (op BZ2.star) PUnit.unit = inv1 X x at h1
  rw [← h1, h0]

def setoid1 {X Y : Psh1} (f : X ⟶ Y) : Setoid (X.obj (op BZ2.star)) where
  r x₁ x₂ := x₁ = x₂ ∨ (x₁ = inv1 X x₂ ∧ inv1 Y (f.app (op BZ2.star) x₂) = f.app (op BZ2.star) x₂)
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by
        rintro x₁ x₂ (rfl | ⟨rfl, hfix⟩)
        · exact Or.inl rfl
        · refine Or.inr ⟨(inv1_inv1 X x₂).symm, ?_⟩
          rw [map_inv1 f, hfix, hfix]
      trans := by
        rintro x₁ x₂ x₃ (rfl | ⟨rfl, h1⟩) (rfl | ⟨rfl, h2⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨rfl, h2⟩
        · exact Or.inr ⟨rfl, h1⟩
        · exact Or.inl (inv1_inv1 X x₃) }

lemma F_Z2_factor {X Y : Psh1} (f : X ⟶ Y) :
    ∃ (Z : Psh1) (e : X ⟶ Z) (m : Z ⟶ Y), F_Z2_left e ∧ F_Z2_right m ∧ e ≫ m = f := by
  let S := setoid1 f
  let Z : Psh1 := mkPsh1 (Quotient S)
    (Quotient.lift (fun x => Quotient.mk S (inv1 X x)) (by
      intro x₁ x₂ h
      apply Quotient.sound
      rcases h with rfl | ⟨rfl, hfix⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨rfl, ?_⟩
        rw [map_inv1 f, hfix, hfix]))
    (fun q => Quotient.inductionOn q (fun x => congrArg (Quotient.mk S) (inv1_inv1 X x)))
  let e : X ⟶ Z := mkPsh1Hom (Quotient.mk S) (fun _ => rfl)
  let m : Z ⟶ Y := mkPsh1Hom
    (Quotient.lift (f.app (op BZ2.star)) (by
      rintro x₁ x₂ (rfl | ⟨rfl, hfix⟩)
      · rfl
      · rw [map_inv1 f, hfix]))
    (fun q => Quotient.inductionOn q (fun x => map_inv1 f x))
  refine ⟨Z, e, m, ⟨Quotient.mk_surjective, ?_⟩, ?_, psh1_hom_ext (fun _ => rfl)⟩
  · intro x₁ x₂ h
    rcases Quotient.exact h with h1 | ⟨h2, _⟩
    · exact Or.inl h1
    · exact Or.inr h2
  · intro q hq
    refine Quotient.inductionOn q (fun x hx => ?_) hq
    apply Quotient.sound
    exact Or.inr ⟨rfl, hx⟩

def F_Z2 : OrthogonalFactorizationSystem Psh1 where
  left := F_Z2_left
  right := F_Z2_right
  right_eq := by
    ext X Y m
    constructor
    · exact fun hm _ _ e he => F_Z2_orth he hm
    · intro hm
      apply F_Z2_right_of_orth_gen1
      exact hm gen1 ⟨fun _ => ⟨false, rfl⟩, fun a b _ => by cases a <;> cases b <;> decide⟩
  left_eq := by
    ext X Y f
    constructor
    · exact fun hf _ _ m hm => F_Z2_orth hf hm
    · intro hf
      obtain ⟨Z, e, m, he, hm, hfac⟩ := F_Z2_factor f
      obtain ⟨d, ⟨hdl, hdr⟩, _⟩ := hf m hm e (𝟙 Y) (by rw [hfac, Category.comp_id])
      have hmd : m ≫ d = 𝟙 Z := by
        apply psh1_hom_ext
        intro z
        obtain ⟨x, rfl⟩ := he.1 z
        have h1 := congrArg (fun g => g.app (op BZ2.star) x) hdl
        have h2 := congrArg (fun g => g.app (op BZ2.star) x) hfac
        change d.app (op BZ2.star) (f.app (op BZ2.star) x) = e.app (op BZ2.star) x at h1
        change m.app (op BZ2.star) (e.app (op BZ2.star) x) = f.app (op BZ2.star) x at h2
        change d.app (op BZ2.star) (m.app (op BZ2.star) (e.app (op BZ2.star) x)) =
          e.app (op BZ2.star) x
        rw [h2, h1]
      refine ⟨fun y => ?_, fun x₁ x₂ hx => ?_⟩
      · obtain ⟨x, hx⟩ := he.1 (d.app (op BZ2.star) y)
        refine ⟨x, ?_⟩
        have h1 := congrArg (fun g => g.app (op BZ2.star) x) hfac
        have h2 := congrArg (fun g => g.app (op BZ2.star) y) hdr
        change m.app (op BZ2.star) (e.app (op BZ2.star) x) = f.app (op BZ2.star) x at h1
        change m.app (op BZ2.star) (d.app (op BZ2.star) y) = y at h2
        rw [← h1, hx, h2]
      · apply he.2
        have h1 := congrArg (fun g => g.app (op BZ2.star) x₁) hdl
        have h2 := congrArg (fun g => g.app (op BZ2.star) x₂) hdl
        change d.app (op BZ2.star) (f.app (op BZ2.star) x₁) = e.app (op BZ2.star) x₁ at h1
        change d.app (op BZ2.star) (f.app (op BZ2.star) x₂) = e.app (op BZ2.star) x₂ at h2
        rw [← h1, ← h2, hx]
  factor := fun _ _ f => F_Z2_factor f

lemma isReflective_F_Z2 : IsReflective F_Z2 where
  comp_mem := fun {X Y Z} f g hf hg => by
    refine ⟨hg.1.comp hf.1, fun x₁ x₂ h => ?_⟩
    rcases hg.2 _ _ h with h1 | h2
    · exact hf.2 _ _ h1
    · change f.app (op BZ2.star) x₁ = inv1 Y (f.app (op BZ2.star) x₂) at h2
      rw [← map_inv1 f] at h2
      rcases hf.2 _ _ h2 with h3 | h4
      · exact Or.inr h3
      · rw [inv1_inv1] at h4; exact Or.inl h4
  of_postcomp := fun {X Y Z} f g hg hfg => by
    refine ⟨fun y => ?_, fun x₁ x₂ h => ?_⟩
    · obtain ⟨x, hx⟩ := hfg.1 (g.app (op BZ2.star) y)
      rcases hg.2 _ _ hx with h1 | h2
      · exact ⟨x, h1⟩
      · refine ⟨inv1 X x, ?_⟩
        change f.app (op BZ2.star) x = inv1 Y y at h2
        rw [map_inv1 f, h2, inv1_inv1]
    · apply hfg.2
      change g.app (op BZ2.star) (f.app (op BZ2.star) x₁) =
        g.app (op BZ2.star) (f.app (op BZ2.star) x₂)
      rw [h]
  of_precomp := fun {X Y Z} f g hf hfg => by
    refine ⟨fun z => by
        obtain ⟨x, hx⟩ := hfg.1 z
        exact ⟨f.app (op BZ2.star) x, hx⟩,
      fun y₁ y₂ h => ?_⟩
    obtain ⟨x₁, rfl⟩ := hf.1 y₁
    obtain ⟨x₂, rfl⟩ := hf.1 y₂
    rcases hfg.2 x₁ x₂ h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (map_inv1 f x₂)

lemma isSemiLeftExact_F_Z2 : IsSemiLeftExact F_Z2 := by
  refine ⟨isReflective_F_Z2, fun X Y X' Y' f g p q hpb hf hq => ?_⟩
  have hpbT := hpb.map ((evaluation BZ2ᵒᵖ (Type 0)).obj (op BZ2.star))
  have huniq : ∀ x₁ x₂, p.app (op BZ2.star) x₁ = p.app (op BZ2.star) x₂ ∧
      g.app (op BZ2.star) x₁ = g.app (op BZ2.star) x₂ → x₁ = x₂ :=
    fun _ _ ⟨h1, h2⟩ => Types.ext_of_isPullback hpbT h1 h2
  have hex : ∀ x y', f.app (op BZ2.star) x = q.app (op BZ2.star) y' →
      ∃ x', p.app (op BZ2.star) x' = x ∧ g.app (op BZ2.star) x' = y' :=
    Types.exists_of_isPullback hpbT
  refine ⟨fun y' => ?_, fun x₁ x₂ hgx => ?_⟩
  · obtain ⟨x, hx⟩ := hf.1 (q.app (op BZ2.star) y')
    obtain ⟨x', _, hgx'⟩ := hex x y' hx
    exact ⟨x', hgx'⟩
  · have hfp : f.app (op BZ2.star) (p.app (op BZ2.star) x₁) =
        f.app (op BZ2.star) (p.app (op BZ2.star) x₂) := by
      have hw1 := congrArg (fun k => k.app (op BZ2.star) x₁) hpb.w
      have hw2 := congrArg (fun k => k.app (op BZ2.star) x₂) hpb.w
      change f.app (op BZ2.star) (p.app (op BZ2.star) x₁) =
          q.app (op BZ2.star) (g.app (op BZ2.star) x₁) at hw1
      change f.app (op BZ2.star) (p.app (op BZ2.star) x₂) =
          q.app (op BZ2.star) (g.app (op BZ2.star) x₂) at hw2
      rw [hw1, hw2, hgx]
    rcases hf.2 _ _ hfp with hp | hp
    · exact Or.inl (huniq x₁ x₂ ⟨hp, hgx⟩)
    · have hqfix : inv1 Y (q.app (op BZ2.star) (g.app (op BZ2.star) x₂)) =
          q.app (op BZ2.star) (g.app (op BZ2.star) x₂) := by
        have hw1 := congrArg (fun k => k.app (op BZ2.star) x₁) hpb.w
        have hw2 := congrArg (fun k => k.app (op BZ2.star) x₂) hpb.w
        change f.app (op BZ2.star) (p.app (op BZ2.star) x₁) =
            q.app (op BZ2.star) (g.app (op BZ2.star) x₁) at hw1
        change f.app (op BZ2.star) (p.app (op BZ2.star) x₂) =
            q.app (op BZ2.star) (g.app (op BZ2.star) x₂) at hw2
        rw [← hw2, ← map_inv1 f, ← hp, hw1, hgx]
        exact hw2.symm
      have hgfix : inv1 Y' (g.app (op BZ2.star) x₂) = g.app (op BZ2.star) x₂ := hq _ hqfix
      refine Or.inr (huniq x₁ (inv1 X' x₂) ⟨?_, ?_⟩)
      · rw [map_inv1 p, hp]
      · rw [map_inv1 g, hgfix, hgx]

lemma isSimple_F_Z2 : IsSimple F_Z2 := by
  refine ⟨isReflective_F_Z2, ?_⟩
  apply le_antisymm
  · rw [F_Z2.right_eq]
    exact rightOrth_antitone (fun _ _ _ hf => hf.1)
  · intro X Y m hm
    let tIso : t1 ≅ ⊤_ Psh1 :=
      { hom := terminal.from t1
        inv := mkPsh1Hom (fun _ => PUnit.unit) (fun _ => rfl)
        hom_inv_id := psh1_hom_ext (fun _ => rfl)
        inv_hom_id := terminal.hom_ext _ _ }
    let g1 : y1 ⟶ ⊤_ Psh1 := gen1 ≫ tIso.hom
    have hg1L : F_Z2.left g1 := by
      have hgen : F_Z2.left gen1 :=
        ⟨fun _ => ⟨false, rfl⟩, fun a b _ => by cases a <;> cases b <;> decide⟩
      have hiso : F_Z2.left tIso.hom := by
        rw [F_Z2.left_eq]
        intro A B p _ u v huv
        refine ⟨tIso.inv ≫ u, ⟨by rw [← Category.assoc, tIso.hom_inv_id, Category.id_comp], ?_⟩, ?_⟩
        · rw [Category.assoc, huv, ← Category.assoc, tIso.inv_hom_id, Category.id_comp]
        · rintro d ⟨hdl, _⟩
          rw [← hdl, ← Category.assoc, tIso.inv_hom_id, Category.id_comp]
      exact isReflective_F_Z2.comp_mem _ _ hgen hiso
    have htermR : F_Z2.right (terminal.from (⊤_ Psh1)) := by
      intro x _
      have := congrArg (fun k => k.app (op BZ2.star) x) (terminal.hom_ext (𝟙 (⊤_ Psh1))
        (tIso.inv ≫ tIso.hom))
      have h1 : tIso.hom.app (op BZ2.star) (tIso.inv.app (op BZ2.star) x) = x := by
        have := congrArg (fun k => k.app (op BZ2.star) x) tIso.inv_hom_id
        exact this
      rw [← h1, ← map_inv1 tIso.hom]
    have horth : IsOrthogonal g1 m := hm g1 ⟨hg1L, htermR⟩
    have hgen_iso : Arrow.mk gen1 ≅ Arrow.mk g1 :=
      Arrow.isoMk (Iso.refl y1) tIso (by simp [g1])
    exact F_Z2_right_of_orth_gen1 m (isOrthogonal_of_arrowIso_left hgen_iso horth)

lemma isFinitelyPresentable_y1 : IsFinitelyPresentable.{0} y1 := by
  have : Fact (Cardinal.aleph0 : Cardinal.{0}).IsRegular := Cardinal.fact_isRegular_aleph0
  let e : y1 ≅ uliftYoneda.{0}.obj BZ2.star :=
    { hom := mkPsh1Hom (fun b => ULift.up b) (fun b => by cases b <;> rfl)
      inv := mkPsh1Hom (fun b => b.down) (fun b => by rcases b with ⟨b⟩; cases b <;> rfl)
      hom_inv_id := psh1_hom_ext (fun _ => rfl)
      inv_hom_id := psh1_hom_ext (fun _ => rfl) }
  exact isCardinalPresentable_of_iso e.symm Cardinal.aleph0

lemma isFinitelyPresentable_t1 : IsFinitelyPresentable.{0} t1 := by
  have : Fact (Cardinal.aleph0 : Cardinal.{0}).IsRegular := Cardinal.fact_isRegular_aleph0
  have : IsCardinalPresentable y1 (Cardinal.aleph0 : Cardinal.{0}) := isFinitelyPresentable_y1
  let c : Cofork (𝟙 y1) sigmaY1 := Cofork.ofπ gen1 (psh1_hom_ext (fun _ => rfl))
  have hc : IsColimit c := Cofork.IsColimit.mk c
    (fun s => mkPsh1Hom (fun _ => s.π.app (op BZ2.star) false) (fun _ => by
      have h := congrArg (fun g => g.app (op BZ2.star) false) s.condition
      change s.π.app (op BZ2.star) false = s.π.app (op BZ2.star) true at h
      have h2 := map_inv1 s.π false
      change s.π.app (op BZ2.star) true = inv1 s.pt (s.π.app (op BZ2.star) false) at h2
      rw [← h2, h]))
    (fun s => psh1_hom_ext (fun b => by
      cases b
      · rfl
      · have h := congrArg (fun g => g.app (op BZ2.star) false) s.condition
        exact h))
    (fun s m hm => psh1_hom_ext (fun ⟨⟩ =>
      congrArg (fun g => g.app (op BZ2.star) false) hm))
  have hFin : Finite (Arrow WalkingParallelPair) := inferInstance
  have hK : HasCardinalLT (Arrow WalkingParallelPair) (Cardinal.aleph0 : Cardinal.{0}) :=
    (hasCardinalLT_aleph0_iff _).2 hFin
  have hY : ∀ k : WalkingParallelPair,
      IsCardinalPresentable ((parallelPair (𝟙 y1) sigmaY1).obj k)
        (Cardinal.aleph0 : Cardinal.{0}) := by
    intro k
    cases k <;> exact isFinitelyPresentable_y1
  exact isCardinalPresentable_of_isColimit c hc Cardinal.aleph0 hK

lemma isSmallGeneratedByFinitelyPresentable_F_Z2 :
    IsSmallGeneratedByFinitelyPresentable F_Z2 := by
  have hgenL : F_Z2.left gen1 :=
    ⟨fun _ => ⟨false, rfl⟩, fun a b _ => by
      cases a <;> cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl rfl⟩
  refine ⟨PUnit, fun _ => y1, fun _ => t1, fun _ => gen1, fun _ => ?_, ?_⟩
  · exact ⟨hgenL, isFinitelyPresentable_y1, isFinitelyPresentable_t1⟩
  · apply le_antisymm
    · rw [F_Z2.right_eq]
      apply rightOrth_antitone
      rintro X Y f ⟨_, ⟨hiso⟩⟩
      have hgen : F_Z2.left gen1 := hgenL
      rw [F_Z2.left_eq] at hgen ⊢
      intro A B p hp
      exact isOrthogonal_of_arrowIso_left hiso (hgen p hp)
    · intro X Y m hm
      exact F_Z2_right_of_orth_gen1 m (hm gen1 ⟨PUnit.unit, ⟨Iso.refl _⟩⟩)

lemma F_Z2_left_epi : ∀ ⦃X Y : Psh1⦄ (e : X ⟶ Y), F_Z2.left e → Epi e := by
  intro X Y e he
  refine ⟨fun {Z} f g hfg => psh1_hom_ext (fun y => ?_)⟩
  obtain ⟨x, rfl⟩ := he.1 y
  exact congrArg (fun k => k.app (op BZ2.star) x) hfg

/-! #### The tensor-product OFS `F_Z22` on `Psh2` -/

def F_Z22_right : MorphismProperty Psh2 :=
  fun X Y m => ∀ x,
    (invL Y (m.app (op (BZ2.star, BZ2.star)) x) = m.app (op (BZ2.star, BZ2.star)) x →
      invL X x = x) ∧
    (invR Y (m.app (op (BZ2.star, BZ2.star)) x) = m.app (op (BZ2.star, BZ2.star)) x →
      invR X x = x)

def setoid2 {X Y : Psh2} (f : X ⟶ Y) : Setoid (X.obj (op (BZ2.star, BZ2.star))) where
  r x₁ x₂ :=
    x₁ = x₂ ∨
    (x₁ = invL X x₂ ∧ invL Y (f.app (op (BZ2.star, BZ2.star)) x₂) =
      f.app (op (BZ2.star, BZ2.star)) x₂) ∨
    (x₁ = invR X x₂ ∧ invR Y (f.app (op (BZ2.star, BZ2.star)) x₂) =
      f.app (op (BZ2.star, BZ2.star)) x₂) ∨
    (x₁ = invL X (invR X x₂) ∧
      invL Y (f.app (op (BZ2.star, BZ2.star)) x₂) = f.app (op (BZ2.star, BZ2.star)) x₂ ∧
      invR Y (f.app (op (BZ2.star, BZ2.star)) x₂) = f.app (op (BZ2.star, BZ2.star)) x₂)
  iseqv := by
    have hL_invL : ∀ x, invL Y (f.app (op (BZ2.star, BZ2.star)) x) =
        f.app (op (BZ2.star, BZ2.star)) x →
        invL Y (f.app (op (BZ2.star, BZ2.star)) (invL X x)) =
          f.app (op (BZ2.star, BZ2.star)) (invL X x) := fun x h => by rw [map_invL f, h, h]
    have hR_invR : ∀ x, invR Y (f.app (op (BZ2.star, BZ2.star)) x) =
        f.app (op (BZ2.star, BZ2.star)) x →
        invR Y (f.app (op (BZ2.star, BZ2.star)) (invR X x)) =
          f.app (op (BZ2.star, BZ2.star)) (invR X x) := fun x h => by rw [map_invR f, h, h]
    have hL_invR : ∀ x, invL Y (f.app (op (BZ2.star, BZ2.star)) x) =
        f.app (op (BZ2.star, BZ2.star)) x →
        invL Y (f.app (op (BZ2.star, BZ2.star)) (invR X x)) =
          f.app (op (BZ2.star, BZ2.star)) (invR X x) := fun x h => by
      rw [map_invR f, invL_invR, h]
    have hR_invL : ∀ x, invR Y (f.app (op (BZ2.star, BZ2.star)) x) =
        f.app (op (BZ2.star, BZ2.star)) x →
        invR Y (f.app (op (BZ2.star, BZ2.star)) (invL X x)) =
          f.app (op (BZ2.star, BZ2.star)) (invL X x) := fun x h => by
      rw [map_invL f, ← invL_invR, h]
    refine
      { refl := fun _ => Or.inl rfl
        symm := by
          rintro x₁ x₂ (rfl | ⟨rfl, hL⟩ | ⟨rfl, hR⟩ | ⟨rfl, hL, hR⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨(invL_invL X x₂).symm, hL_invL x₂ hL⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨(invR_invR X x₂).symm, hR_invR x₂ hR⟩))
          · refine Or.inr (Or.inr (Or.inr ⟨?_, hL_invL _ (hL_invR x₂ hL),
              hR_invL _ (hR_invR x₂ hR)⟩))
            rw [invL_invR, invL_invL, invR_invR]
        trans := by
          rintro x₁ x₂ x₃ (rfl | ⟨rfl, h1L⟩ | ⟨rfl, h1R⟩ | ⟨rfl, h1L, h1R⟩)
            (rfl | ⟨rfl, h2L⟩ | ⟨rfl, h2R⟩ | ⟨rfl, h2L, h2R⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨rfl, h2L⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, h2R⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, h2L, h2R⟩))
          · exact Or.inr (Or.inl ⟨rfl, h1L⟩)
          · exact Or.inl (invL_invL X x₃)
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, by
              have := hL_invR _ h1L; rw [invR_invR] at this; exact this, h2R⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨invL_invL X (invR X x₃), h2R⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, h1R⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨(invL_invR X x₃).symm, h2L, by
              have := hR_invL _ h1R; rw [invL_invL] at this; exact this⟩))
          · exact Or.inl (invR_invR X x₃)
          · exact Or.inr (Or.inl ⟨by rw [← invL_invR, invR_invR], h2L⟩)
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, h1L, h1R⟩))
          · refine Or.inr (Or.inr (Or.inl ⟨by rw [invL_invR, invL_invL], ?_⟩))
            have := hR_invL _ h1R; rw [invL_invL] at this; exact this
          · refine Or.inr (Or.inl ⟨by rw [invR_invR], ?_⟩)
            have := hL_invR _ h1L; rw [invR_invR] at this; exact this
          · exact Or.inl (by rw [← invL_invR, invR_invR, invL_invL]) }

lemma setoid2_invL_compat {X Y : Psh2} (f : X ⟶ Y) :
    ∀ x₁ x₂, (setoid2 f).r x₁ x₂ → (setoid2 f).r (invL X x₁) (invL X x₂) := by
  rintro x₁ x₂ (rfl | ⟨rfl, hL⟩ | ⟨rfl, hR⟩ | ⟨rfl, hL, hR⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨rfl, by rw [map_invL f, hL, hL]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨invL_invR X x₂, by rw [map_invL f, ← invL_invR, hR]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by rw [invL_invR],
      by rw [map_invL f, hL, hL], by rw [map_invL f, ← invL_invR, hR]⟩))

lemma setoid2_invR_compat {X Y : Psh2} (f : X ⟶ Y) :
    ∀ x₁ x₂, (setoid2 f).r x₁ x₂ → (setoid2 f).r (invR X x₁) (invR X x₂) := by
  rintro x₁ x₂ (rfl | ⟨rfl, hL⟩ | ⟨rfl, hR⟩ | ⟨rfl, hL, hR⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨(invL_invR X x₂).symm, by rw [map_invR f, invL_invR, hL]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, by rw [map_invR f, hR, hR]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by rw [← invL_invR],
      by rw [map_invR f, invL_invR, hL], by rw [map_invR f, hR, hR]⟩))

abbrev quotObj2 {X Y : Psh2} (f : X ⟶ Y) : Psh2 :=
  mkPsh2 (Quotient (setoid2 f))
    (Quotient.lift (fun x => Quotient.mk (setoid2 f) (invL X x))
      (fun _ _ h => Quotient.sound (setoid2_invL_compat f _ _ h)))
    (Quotient.lift (fun x => Quotient.mk (setoid2 f) (invR X x))
      (fun _ _ h => Quotient.sound (setoid2_invR_compat f _ _ h)))
    (fun q => Quotient.inductionOn q (fun x => congrArg (Quotient.mk (setoid2 f)) (invL_invL X x)))
    (fun q => Quotient.inductionOn q (fun x => congrArg (Quotient.mk (setoid2 f)) (invR_invR X x)))
    (fun q => Quotient.inductionOn q (fun x => congrArg (Quotient.mk (setoid2 f)) (invL_invR X x)))

abbrev quotE2 {X Y : Psh2} (f : X ⟶ Y) : X ⟶ quotObj2 f :=
  mkPsh2Hom (Quotient.mk (setoid2 f)) (fun _ => rfl) (fun _ => rfl)

abbrev quotM2 {X Y : Psh2} (f : X ⟶ Y) : quotObj2 f ⟶ Y :=
  mkPsh2Hom
    (Quotient.lift (f.app (op (BZ2.star, BZ2.star))) (by
      rintro x₁ x₂ (rfl | ⟨rfl, hL⟩ | ⟨rfl, hR⟩ | ⟨rfl, hL, hR⟩)
      · rfl
      · rw [map_invL f, hL]
      · rw [map_invR f, hR]
      · rw [map_invL f, map_invR f, hR, hL]))
    (fun q => Quotient.inductionOn q (fun x => map_invL f x))
    (fun q => Quotient.inductionOn q (fun x => map_invR f x))

lemma F_Z22_factor_spec {X Y : Psh2} (f : X ⟶ Y) :
    leftOrth F_Z22_right (quotE2 f) ∧ F_Z22_right (quotM2 f) ∧ quotE2 f ≫ quotM2 f = f ∧
      Function.Surjective ((quotE2 f).app (op (BZ2.star, BZ2.star))) := by
  let S := setoid2 f
  refine ⟨?_, ?_, psh2_hom_ext (fun _ => rfl), Quotient.mk_surjective⟩
  · intro A B p hp u v huv
    have hwd : ∀ x₁ x₂, S.r x₁ x₂ →
        u.app (op (BZ2.star, BZ2.star)) x₁ = u.app (op (BZ2.star, BZ2.star)) x₂ := by
      have hfixL : ∀ x, invL Y (f.app (op (BZ2.star, BZ2.star)) x) =
          f.app (op (BZ2.star, BZ2.star)) x →
          invL A (u.app (op (BZ2.star, BZ2.star)) x) = u.app (op (BZ2.star, BZ2.star)) x := by
        intro x hL
        apply (hp (u.app (op (BZ2.star, BZ2.star)) x)).1
        have h1 := congrArg (fun g => g.app (op (BZ2.star, BZ2.star)) x) huv
        have h2 := congrArg (fun g => g.app (op (BZ2.star, BZ2.star)) (invL X x)) huv
        change p.app (op (BZ2.star, BZ2.star)) (u.app (op (BZ2.star, BZ2.star)) x) =
            v.app (op (BZ2.star, BZ2.star)) (Quotient.mk S x) at h1
        change p.app (op (BZ2.star, BZ2.star)) (u.app (op (BZ2.star, BZ2.star)) (invL X x)) =
            v.app (op (BZ2.star, BZ2.star)) (Quotient.mk S (invL X x)) at h2
        rw [map_invL u, map_invL p] at h2
        have hq : Quotient.mk S (invL X x) = Quotient.mk S x :=
          Quotient.sound (Or.inr (Or.inl ⟨rfl, hL⟩))
        rw [h2, hq, ← h1]
      have hfixR : ∀ x, invR Y (f.app (op (BZ2.star, BZ2.star)) x) =
          f.app (op (BZ2.star, BZ2.star)) x →
          invR A (u.app (op (BZ2.star, BZ2.star)) x) = u.app (op (BZ2.star, BZ2.star)) x := by
        intro x hR
        apply (hp (u.app (op (BZ2.star, BZ2.star)) x)).2
        have h1 := congrArg (fun g => g.app (op (BZ2.star, BZ2.star)) x) huv
        have h2 := congrArg (fun g => g.app (op (BZ2.star, BZ2.star)) (invR X x)) huv
        change p.app (op (BZ2.star, BZ2.star)) (u.app (op (BZ2.star, BZ2.star)) x) =
            v.app (op (BZ2.star, BZ2.star)) (Quotient.mk S x) at h1
        change p.app (op (BZ2.star, BZ2.star)) (u.app (op (BZ2.star, BZ2.star)) (invR X x)) =
            v.app (op (BZ2.star, BZ2.star)) (Quotient.mk S (invR X x)) at h2
        rw [map_invR u, map_invR p] at h2
        have hq : Quotient.mk S (invR X x) = Quotient.mk S x :=
          Quotient.sound (Or.inr (Or.inr (Or.inl ⟨rfl, hR⟩)))
        rw [h2, hq, ← h1]
      rintro x₁ x₂ (rfl | ⟨rfl, hL⟩ | ⟨rfl, hR⟩ | ⟨rfl, hL, hR⟩)
      · rfl
      · rw [map_invL u, hfixL x₂ hL]
      · rw [map_invR u, hfixR x₂ hR]
      · rw [map_invL u, map_invR u, hfixR x₂ hR, hfixL x₂ hL]
    let d : quotObj2 f ⟶ A := mkPsh2Hom (Quotient.lift (u.app (op (BZ2.star, BZ2.star))) hwd)
      (fun q => Quotient.inductionOn q (fun x => map_invL u x))
      (fun q => Quotient.inductionOn q (fun x => map_invR u x))
    refine ⟨d, ⟨psh2_hom_ext (fun _ => rfl), psh2_hom_ext (fun q =>
      Quotient.inductionOn q (fun x =>
        congrArg (fun g => g.app (op (BZ2.star, BZ2.star)) x) huv))⟩, ?_⟩
    rintro d' ⟨hd'l, _⟩
    exact psh2_hom_ext (fun q => Quotient.inductionOn q (fun x =>
      congrArg (fun g => g.app (op (BZ2.star, BZ2.star)) x) hd'l))
  · intro q
    refine Quotient.inductionOn q (fun x => ⟨fun hL => ?_, fun hR => ?_⟩)
    · exact Quotient.sound (Or.inr (Or.inl ⟨rfl, hL⟩))
    · exact Quotient.sound (Or.inr (Or.inr (Or.inl ⟨rfl, hR⟩)))

lemma F_Z22_factor {X Y : Psh2} (f : X ⟶ Y) :
    ∃ (Z : Psh2) (e : X ⟶ Z) (m : Z ⟶ Y),
      leftOrth F_Z22_right e ∧ F_Z22_right m ∧ e ≫ m = f ∧
        Function.Surjective (e.app (op (BZ2.star, BZ2.star))) :=
  ⟨quotObj2 f, quotE2 f, quotM2 f, F_Z22_factor_spec f⟩

def F_Z22 : OrthogonalFactorizationSystem Psh2 where
  left := leftOrth F_Z22_right
  right := F_Z22_right
  right_eq := by
    ext X Y m
    constructor
    · exact fun hm _ _ e he => he m hm
    · intro hm
      obtain ⟨Z, e, m', he, hm', hfac, hsurj⟩ := F_Z22_factor m
      obtain ⟨d, ⟨hdl, hdr⟩, _⟩ := hm e he (𝟙 X) m' (by rw [Category.id_comp, hfac])
      intro x
      have hed : d.app (op (BZ2.star, BZ2.star)) (e.app (op (BZ2.star, BZ2.star)) x) = x :=
        congrArg (fun g => g.app (op (BZ2.star, BZ2.star)) x) hdl
      have hmx : m'.app (op (BZ2.star, BZ2.star)) (e.app (op (BZ2.star, BZ2.star)) x) =
          m.app (op (BZ2.star, BZ2.star)) x :=
        congrArg (fun g => g.app (op (BZ2.star, BZ2.star)) x) hfac
      constructor
      · intro hL
        have h1 := (hm' (e.app (op (BZ2.star, BZ2.star)) x)).1 (by rw [hmx]; exact hL)
        rw [← hed, ← map_invL d, h1]
      · intro hR
        have h1 := (hm' (e.app (op (BZ2.star, BZ2.star)) x)).2 (by rw [hmx]; exact hR)
        rw [← hed, ← map_invR d, h1]
  left_eq := rfl
  factor := fun _ _ f => by
    obtain ⟨Z, e, m, he, hm, hfac, _⟩ := F_Z22_factor f
    exact ⟨Z, e, m, he, hm, hfac⟩

lemma F_Z22_right_eq_tensor :
    F_Z22.right = rightOrth (tensorImage P_Z2 F_Z2.left F_Z2.left) := by
  ext X Y m
  constructor
  · intro hm A B i ⟨a, a', b, b', e, u, he, hu, ⟨hiso⟩⟩
    apply isOrthogonal_of_arrowIso_left hiso
    intro u₀ v₀ huv
    have hsurj : Function.Surjective
        ((tensorZ2.map (X := (a, b)) (Y := (a', b')) (e, u)).app (op (BZ2.star, BZ2.star))) := by
      rintro ⟨x', y'⟩
      obtain ⟨x, rfl⟩ := he.1 x'
      obtain ⟨y, rfl⟩ := hu.1 y'
      exact ⟨(x, y), rfl⟩
    have hwd : ∀ p₁ p₂ : a.obj (op BZ2.star) × b.obj (op BZ2.star),
        (e.app (op BZ2.star) p₁.1, u.app (op BZ2.star) p₁.2) =
          (e.app (op BZ2.star) p₂.1, u.app (op BZ2.star) p₂.2) →
        u₀.app (op (BZ2.star, BZ2.star)) p₁ = u₀.app (op (BZ2.star, BZ2.star)) p₂ := by
      rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hp
      have hx : e.app (op BZ2.star) x₁ = e.app (op BZ2.star) x₂ := congrArg Prod.fst hp
      have hy : u.app (op BZ2.star) y₁ = u.app (op BZ2.star) y₂ := congrArg Prod.snd hp
      have hstepL : ∀ x y, e.app (op BZ2.star) (inv1 a x) = e.app (op BZ2.star) x →
          u₀.app (op (BZ2.star, BZ2.star)) (inv1 a x, y) =
            u₀.app (op (BZ2.star, BZ2.star)) (x, y) := by
        intro x y hxe
        have hfix : invL Y (m.app (op (BZ2.star, BZ2.star))
            (u₀.app (op (BZ2.star, BZ2.star)) (x, y))) =
            m.app (op (BZ2.star, BZ2.star)) (u₀.app (op (BZ2.star, BZ2.star)) (x, y)) := by
          have h1 := congrArg (fun g => g.app (op (BZ2.star, BZ2.star)) (x, y)) huv
          have h2 := congrArg (fun g => g.app (op (BZ2.star, BZ2.star)) (inv1 a x, y)) huv
          change m.app (op (BZ2.star, BZ2.star)) (u₀.app (op (BZ2.star, BZ2.star)) (x, y)) =
              v₀.app (op (BZ2.star, BZ2.star)) (e.app (op BZ2.star) x, u.app (op BZ2.star) y) at h1
          change m.app (op (BZ2.star, BZ2.star)) (u₀.app (op (BZ2.star, BZ2.star)) (inv1 a x, y)) =
              v₀.app (op (BZ2.star, BZ2.star))
                (e.app (op BZ2.star) (inv1 a x), u.app (op BZ2.star) y) at h2
          rw [show (inv1 a x, y) = invL (tensorZ2.obj (a, b)) (x, y) from rfl,
            map_invL u₀, map_invL m] at h2
          rw [h2, hxe, ← h1]
        rw [show (inv1 a x, y) = invL (tensorZ2.obj (a, b)) (x, y) from rfl,
          map_invL u₀, (hm _).1 hfix]
      have hstepR : ∀ x y, u.app (op BZ2.star) (inv1 b y) = u.app (op BZ2.star) y →
          u₀.app (op (BZ2.star, BZ2.star)) (x, inv1 b y) =
            u₀.app (op (BZ2.star, BZ2.star)) (x, y) := by
        intro x y hyu
        have hfix : invR Y (m.app (op (BZ2.star, BZ2.star))
            (u₀.app (op (BZ2.star, BZ2.star)) (x, y))) =
            m.app (op (BZ2.star, BZ2.star)) (u₀.app (op (BZ2.star, BZ2.star)) (x, y)) := by
          have h1 := congrArg (fun g => g.app (op (BZ2.star, BZ2.star)) (x, y)) huv
          have h2 := congrArg (fun g => g.app (op (BZ2.star, BZ2.star)) (x, inv1 b y)) huv
          change m.app (op (BZ2.star, BZ2.star)) (u₀.app (op (BZ2.star, BZ2.star)) (x, y)) =
              v₀.app (op (BZ2.star, BZ2.star)) (e.app (op BZ2.star) x, u.app (op BZ2.star) y) at h1
          change m.app (op (BZ2.star, BZ2.star)) (u₀.app (op (BZ2.star, BZ2.star)) (x, inv1 b y)) =
              v₀.app (op (BZ2.star, BZ2.star))
                (e.app (op BZ2.star) x, u.app (op BZ2.star) (inv1 b y)) at h2
          rw [show (x, inv1 b y) = invR (tensorZ2.obj (a, b)) (x, y) from rfl,
            map_invR u₀, map_invR m] at h2
          rw [h2, hyu, ← h1]
        rw [show (x, inv1 b y) = invR (tensorZ2.obj (a, b)) (x, y) from rfl,
          map_invR u₀, (hm _).2 hfix]
      rcases he.2 x₁ x₂ hx with rfl | rfl <;> rcases hu.2 y₁ y₂ hy with rfl | rfl
      · rfl
      · exact hstepR x₁ y₂ hy
      · exact hstepL x₂ y₁ hx
      · rw [hstepL x₂ (inv1 b y₂) hx, hstepR x₂ y₂ hy]
    let dFun : a'.obj (op BZ2.star) × b'.obj (op BZ2.star) → X.obj (op (BZ2.star, BZ2.star)) :=
      fun q => u₀.app (op (BZ2.star, BZ2.star)) (hsurj q).choose
    have hd_spec : ∀ p, dFun (e.app (op BZ2.star) p.1, u.app (op BZ2.star) p.2) =
        u₀.app (op (BZ2.star, BZ2.star)) p :=
      fun p => hwd _ p (hsurj (e.app (op BZ2.star) p.1, u.app (op BZ2.star) p.2)).choose_spec
    let d : tensorZ2.obj (a', b') ⟶ X := mkPsh2Hom dFun
      (fun q => by
        obtain ⟨⟨x, y⟩, rfl⟩ := hsurj q
        change dFun (inv1 a' (e.app (op BZ2.star) x), u.app (op BZ2.star) y) =
          invL X (dFun (e.app (op BZ2.star) x, u.app (op BZ2.star) y))
        rw [← map_inv1 e, hd_spec (inv1 a x, y), hd_spec (x, y)]
        exact map_invL u₀ (x, y))
      (fun q => by
        obtain ⟨⟨x, y⟩, rfl⟩ := hsurj q
        change dFun (e.app (op BZ2.star) x, inv1 b' (u.app (op BZ2.star) y)) =
          invR X (dFun (e.app (op BZ2.star) x, u.app (op BZ2.star) y))
        rw [← map_inv1 u, hd_spec (x, inv1 b y), hd_spec (x, y)]
        exact map_invR u₀ (x, y))
    refine ⟨d, ⟨psh2_hom_ext hd_spec, psh2_hom_ext (fun q => by
      obtain ⟨p, rfl⟩ := hsurj q
      change m.app (op (BZ2.star, BZ2.star))
        (dFun (e.app (op BZ2.star) p.1, u.app (op BZ2.star) p.2)) = _
      rw [hd_spec p]
      exact congrArg (fun g => g.app (op (BZ2.star, BZ2.star)) p) huv)⟩, ?_⟩
    rintro d' ⟨hd'l, _⟩
    apply psh2_hom_ext
    intro q
    obtain ⟨p, rfl⟩ := hsurj q
    have h1 := congrArg (fun g => g.app (op (BZ2.star, BZ2.star)) p) hd'l
    change d'.app (op (BZ2.star, BZ2.star))
      (e.app (op BZ2.star) p.1, u.app (op BZ2.star) p.2) =
      u₀.app (op (BZ2.star, BZ2.star)) p at h1
    change d'.app (op (BZ2.star, BZ2.star))
      (e.app (op BZ2.star) p.1, u.app (op BZ2.star) p.2) =
      dFun (e.app (op BZ2.star) p.1, u.app (op BZ2.star) p.2)
    rw [h1, hd_spec p]
  · intro hm x
    have hgenL : F_Z2.left gen1 :=
      ⟨fun _ => ⟨false, rfl⟩, fun a b _ => by cases a <;> cases b <;> decide⟩
    constructor
    · intro hL
      let iL := tensorZ2.map (X := (y1, y1)) (Y := (t1, y1)) (gen1, 𝟙 y1)
      have hiL : tensorImage P_Z2 F_Z2.left F_Z2.left iL :=
        ⟨y1, t1, y1, y1, gen1, 𝟙 y1, hgenL, ofs_left_id F_Z2 y1, ⟨Iso.refl _⟩⟩
      let u₀ : tensorZ2.obj (y1, y1) ⟶ X := mkPsh2Hom
        (fun p => match p with
          | (false, false) => x
          | (true, false) => invL X x
          | (false, true) => invR X x
          | (true, true) => invL X (invR X x))
        (fun p => by
          rcases p with ⟨a, b⟩
          cases a <;> cases b
          · rfl
          · rfl
          · exact (invL_invL X x).symm
          · exact (invL_invL X (invR X x)).symm)
        (fun p => by
          rcases p with ⟨a, b⟩
          cases a <;> cases b
          · rfl
          · exact (invR_invR X x).symm
          · exact invL_invR X x
          · change invL X x = invR X (invL X (invR X x)); rw [← invL_invR, invR_invR])
      let v₀ : tensorZ2.obj (t1, y1) ⟶ Y := mkPsh2Hom
        (fun p => if p.2 then invR Y (m.app (op (BZ2.star, BZ2.star)) x)
          else m.app (op (BZ2.star, BZ2.star)) x)
        (fun p => by
          rcases p with ⟨⟨⟩, b⟩
          cases b
          · exact hL.symm
          · change invR Y (m.app (op (BZ2.star, BZ2.star)) x) =
              invL Y (invR Y (m.app (op (BZ2.star, BZ2.star)) x))
            rw [invL_invR, hL])
        (fun p => by
          rcases p with ⟨⟨⟩, b⟩
          cases b
          · rfl
          · exact (invR_invR Y _).symm)
      have huv : u₀ ≫ m = iL ≫ v₀ := psh2_hom_ext (fun p => by
        rcases p with ⟨a, b⟩
        cases a <;> cases b
        · rfl
        · exact map_invR m x
        · change m.app (op (BZ2.star, BZ2.star)) (invL X x) =
            m.app (op (BZ2.star, BZ2.star)) x
          rw [map_invL m x, hL]
        · change m.app (op (BZ2.star, BZ2.star)) (invL X (invR X x)) =
            invR Y (m.app (op (BZ2.star, BZ2.star)) x)
          rw [map_invL m, map_invR m, invL_invR, hL])
      obtain ⟨d, ⟨hdl, _⟩, _⟩ := hm iL hiL u₀ v₀ huv
      have h0 := congrArg (fun g => g.app (op (BZ2.star, BZ2.star)) (false, false)) hdl
      have h1 := congrArg (fun g => g.app (op (BZ2.star, BZ2.star)) (true, false)) hdl
      change d.app (op (BZ2.star, BZ2.star)) (PUnit.unit, false) = x at h0
      change d.app (op (BZ2.star, BZ2.star)) (PUnit.unit, false) = invL X x at h1
      rw [← h1, h0]
    · intro hR
      let iR := tensorZ2.map (X := (y1, y1)) (Y := (y1, t1)) (𝟙 y1, gen1)
      have hiR : tensorImage P_Z2 F_Z2.left F_Z2.left iR :=
        ⟨y1, y1, y1, t1, 𝟙 y1, gen1, ofs_left_id F_Z2 y1, hgenL, ⟨Iso.refl _⟩⟩
      let u₀ : tensorZ2.obj (y1, y1) ⟶ X := mkPsh2Hom
        (fun p => match p with
          | (false, false) => x
          | (true, false) => invL X x
          | (false, true) => invR X x
          | (true, true) => invL X (invR X x))
        (fun p => by
          rcases p with ⟨a, b⟩
          cases a <;> cases b
          · rfl
          · rfl
          · exact (invL_invL X x).symm
          · exact (invL_invL X (invR X x)).symm)
        (fun p => by
          rcases p with ⟨a, b⟩
          cases a <;> cases b
          · rfl
          · exact (invR_invR X x).symm
          · exact invL_invR X x
          · change invL X x = invR X (invL X (invR X x)); rw [← invL_invR, invR_invR])
      let v₀ : tensorZ2.obj (y1, t1) ⟶ Y := mkPsh2Hom
        (fun p => if p.1 then invL Y (m.app (op (BZ2.star, BZ2.star)) x)
          else m.app (op (BZ2.star, BZ2.star)) x)
        (fun p => by
          rcases p with ⟨a, ⟨⟩⟩
          cases a
          · rfl
          · exact (invL_invL Y _).symm)
        (fun p => by
          rcases p with ⟨a, ⟨⟩⟩
          cases a
          · exact hR.symm
          · change invL Y (m.app (op (BZ2.star, BZ2.star)) x) =
              invR Y (invL Y (m.app (op (BZ2.star, BZ2.star)) x))
            rw [← invL_invR, hR])
      have huv : u₀ ≫ m = iR ≫ v₀ := psh2_hom_ext (fun p => by
        rcases p with ⟨a, b⟩
        cases a <;> cases b
        · rfl
        · change m.app (op (BZ2.star, BZ2.star)) (invR X x) =
            m.app (op (BZ2.star, BZ2.star)) x
          rw [map_invR m x, hR]
        · exact map_invL m x
        · change m.app (op (BZ2.star, BZ2.star)) (invL X (invR X x)) =
            invL Y (m.app (op (BZ2.star, BZ2.star)) x)
          rw [map_invL m, map_invR m, hR])
      obtain ⟨d, ⟨hdl, _⟩, _⟩ := hm iR hiR u₀ v₀ huv
      have h0 := congrArg (fun g => g.app (op (BZ2.star, BZ2.star)) (false, false)) hdl
      have h1 := congrArg (fun g => g.app (op (BZ2.star, BZ2.star)) (false, true)) hdl
      change d.app (op (BZ2.star, BZ2.star)) (false, PUnit.unit) = x at h0
      change d.app (op (BZ2.star, BZ2.star)) (false, PUnit.unit) = invR X x at h1
      rw [← h1, h0]

lemma F_Z22_left_eq_saturation :
    F_Z22.left = saturation (tensorImage P_Z2 F_Z2.left F_Z2.left) := by
  apply le_antisymm
  · intro X Y f hf S hS hSat
    obtain ⟨hMult, hRetr, hCob, _⟩ := hSat
    let Z : Psh2 := quotObj2 f
    let e : X ⟶ Z := quotE2 f
    let m : Z ⟶ Y := quotM2 f
    obtain ⟨_, hm, hfac, hsurj⟩ := F_Z22_factor_spec f
    -- First show `m` is an isomorphism, hence in `S`.
    obtain ⟨d, ⟨hdl, hdr⟩, _⟩ := hf m hm e (𝟙 Y) (by rw [hfac, Category.comp_id])
    have hmd : m ≫ d = 𝟙 Z := by
      apply psh2_hom_ext
      intro z
      obtain ⟨x, rfl⟩ := hsurj z
      have h1 := congrArg (fun g => g.app (op (BZ2.star, BZ2.star)) x) hdl
      have h2 := congrArg (fun g => g.app (op (BZ2.star, BZ2.star)) x) hfac
      change d.app (op (BZ2.star, BZ2.star)) (f.app (op (BZ2.star, BZ2.star)) x) =
        e.app (op (BZ2.star, BZ2.star)) x at h1
      change m.app (op (BZ2.star, BZ2.star)) (e.app (op (BZ2.star, BZ2.star)) x) =
        f.app (op (BZ2.star, BZ2.star)) x at h2
      change d.app (op (BZ2.star, BZ2.star))
        (m.app (op (BZ2.star, BZ2.star)) (e.app (op (BZ2.star, BZ2.star)) x)) =
        e.app (op (BZ2.star, BZ2.star)) x
      rw [h2, h1]
    have hmS : S m := by
      have hr : RetractArrow m (𝟙 Z) :=
        { i := Arrow.homMk (𝟙 Z) d (by simp [hmd])
          r := Arrow.homMk (𝟙 Z) m (by simp)
          retract := by ext <;> simp [hdr] }
      exact hRetr.of_retract hr (hMult.id_mem Z)
    -- Now factor `e : X ⟶ Z` as `qL ≫ qR` where each is a single pushout of a map in `Σ`.
    let setL : Setoid (X.obj (op (BZ2.star, BZ2.star))) :=
      { r := fun x₁ x₂ => x₁ = x₂ ∨
          (x₁ = invL X x₂ ∧ invL Y (f.app (op (BZ2.star, BZ2.star)) x₂) =
            f.app (op (BZ2.star, BZ2.star)) x₂)
        iseqv :=
          { refl := fun _ => Or.inl rfl
            symm := by
              rintro x₁ x₂ (rfl | ⟨rfl, hL⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨(invL_invL X x₂).symm, by rw [map_invL f, hL, hL]⟩
            trans := by
              rintro x₁ x₂ x₃ (rfl | ⟨rfl, h1⟩) (rfl | ⟨rfl, h2⟩)
              · exact Or.inl rfl
              · exact Or.inr ⟨rfl, h2⟩
              · exact Or.inr ⟨rfl, h1⟩
              · exact Or.inl (invL_invL X x₃) } }
    let XL : Psh2 := mkPsh2 (Quotient setL)
      (Quotient.lift (fun x => Quotient.mk setL (invL X x)) (by
        rintro x₁ x₂ (rfl | ⟨rfl, hL⟩)
        · rfl
        · exact Quotient.sound (Or.inr ⟨rfl, by rw [map_invL f, hL, hL]⟩)))
      (Quotient.lift (fun x => Quotient.mk setL (invR X x)) (by
        rintro x₁ x₂ (rfl | ⟨rfl, hL⟩)
        · rfl
        · exact Quotient.sound (Or.inr ⟨(invL_invR X x₂).symm,
            by rw [map_invR f, invL_invR, hL]⟩)))
      (fun q => Quotient.inductionOn q (fun x => congrArg (Quotient.mk setL) (invL_invL X x)))
      (fun q => Quotient.inductionOn q (fun x => congrArg (Quotient.mk setL) (invR_invR X x)))
      (fun q => Quotient.inductionOn q (fun x => congrArg (Quotient.mk setL) (invL_invR X x)))
    let qL : X ⟶ XL := mkPsh2Hom (Quotient.mk setL) (fun _ => rfl) (fun _ => rfl)
    let qR : XL ⟶ Z := mkPsh2Hom
      (Quotient.lift (e.app (op (BZ2.star, BZ2.star))) (by
        rintro x₁ x₂ (rfl | ⟨rfl, hL⟩)
        · rfl
        · exact Quotient.sound (Or.inr (Or.inl ⟨rfl, hL⟩))))
      (fun q => Quotient.inductionOn q (fun x => map_invL e x))
      (fun q => Quotient.inductionOn q (fun x => map_invR e x))
    have hqLR : qL ≫ qR = e := psh2_hom_ext (fun _ => rfl)
    have hgenL : F_Z2.left gen1 :=
      ⟨fun _ => ⟨false, rfl⟩, fun a b _ => by
        cases a <;> cases b
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl rfl⟩
    -- Pushout witness for `qL`.
    let YL : Psh1 := mkPsh1
      { x : X.obj (op (BZ2.star, BZ2.star)) //
        invL Y (f.app (op (BZ2.star, BZ2.star)) x) = f.app (op (BZ2.star, BZ2.star)) x }
      (fun x => ⟨invR X x.1, by rw [map_invR f, invL_invR, x.2]⟩)
      (fun x => Subtype.ext (invR_invR X x.1))
    let topL : tensorZ2.obj (y1, YL) ⟶ X := mkPsh2Hom
      (fun p => if p.1 then invL X p.2.1 else p.2.1)
      (fun p => by
        rcases p with ⟨a, x⟩
        cases a
        · rfl
        · exact (invL_invL X x.1).symm)
      (fun p => by
        rcases p with ⟨a, x⟩
        cases a
        · rfl
        · exact invL_invR X x.1)
    let botL : tensorZ2.obj (t1, YL) ⟶ XL := mkPsh2Hom
      (fun p => Quotient.mk setL p.2.1)
      (fun p => by
        rcases p with ⟨⟨⟩, x⟩
        exact (Quotient.sound (Or.inr ⟨rfl, x.2⟩)).symm)
      (fun _ => rfl)
    let iL := tensorZ2.map (X := (y1, YL)) (Y := (t1, YL)) (gen1, 𝟙 YL)
    have hpoL : IsPushout topL iL qL botL :=
      { w := psh2_hom_ext (fun p => by
          rcases p with ⟨a, x⟩
          cases a
          · rfl
          · exact Quotient.sound (Or.inr ⟨rfl, x.2⟩))
        isColimit' := ⟨PushoutCocone.IsColimit.mk _
          (fun s => mkPsh2Hom
            (Quotient.lift (s.inl.app (op (BZ2.star, BZ2.star))) (by
              rintro x₁ x₂ (rfl | ⟨rfl, hL⟩)
              · rfl
              · have h0 := congrArg (fun g => g.app (op (BZ2.star, BZ2.star)) (false, ⟨x₂, hL⟩))
                  s.condition
                have h1 := congrArg (fun g => g.app (op (BZ2.star, BZ2.star)) (true, ⟨x₂, hL⟩))
                  s.condition
                change s.inl.app (op (BZ2.star, BZ2.star)) x₂ =
                    s.inr.app (op (BZ2.star, BZ2.star)) (PUnit.unit, ⟨x₂, hL⟩) at h0
                change s.inl.app (op (BZ2.star, BZ2.star)) (invL X x₂) =
                    s.inr.app (op (BZ2.star, BZ2.star)) (PUnit.unit, ⟨x₂, hL⟩) at h1
                rw [h1, ← h0]))
            (fun q => Quotient.inductionOn q (fun x => map_invL s.inl x))
            (fun q => Quotient.inductionOn q (fun x => map_invR s.inl x)))
          (fun _ => psh2_hom_ext (fun _ => rfl))
          (fun s => psh2_hom_ext (fun p => by
            rcases p with ⟨⟨⟩, x⟩
            exact congrArg (fun g => g.app (op (BZ2.star, BZ2.star)) (false, x)) s.condition))
          (fun s k hk _ => psh2_hom_ext (fun q => Quotient.inductionOn q (fun x =>
            congrArg (fun g => g.app (op (BZ2.star, BZ2.star)) x) hk)))⟩ }
    have hqLS : S qL := hCob.of_isPushout hpoL
      (hS iL ⟨y1, t1, YL, YL, gen1, 𝟙 YL, hgenL, ofs_left_id F_Z2 YL, ⟨Iso.refl _⟩⟩)
    -- Pushout witness for `qR`.
    let mL : XL ⟶ Y := qR ≫ m
    let YR : Psh1 := mkPsh1
      { q : XL.obj (op (BZ2.star, BZ2.star)) //
        invR Y (mL.app (op (BZ2.star, BZ2.star)) q) = mL.app (op (BZ2.star, BZ2.star)) q }
      (fun q => ⟨invL XL q.1, by rw [map_invL mL, ← invL_invR, q.2]⟩)
      (fun q => Subtype.ext (invL_invL XL q.1))
    let topR : tensorZ2.obj (YR, y1) ⟶ XL := mkPsh2Hom
      (fun p => if p.2 then invR XL p.1.1 else p.1.1)
      (fun p => by
        rcases p with ⟨q, b⟩
        cases b
        · rfl
        · exact (invL_invR XL q.1).symm)
      (fun p => by
        rcases p with ⟨q, b⟩
        cases b
        · rfl
        · exact (invR_invR XL q.1).symm)
    let botR : tensorZ2.obj (YR, t1) ⟶ Z := mkPsh2Hom
      (fun p => qR.app (op (BZ2.star, BZ2.star)) p.1.1)
      (fun p => map_invL qR p.1.1)
      (fun p => by
        rcases p with ⟨⟨q, hq⟩, ⟨⟩⟩
        refine Quotient.inductionOn q (fun x hx => ?_) hq
        exact (Quotient.sound (Or.inr (Or.inr (Or.inl ⟨rfl, hx⟩)))).symm)
    let iR := tensorZ2.map (X := (YR, y1)) (Y := (YR, t1)) (𝟙 YR, gen1)
    have hpoR : IsPushout topR iR qR botR :=
      { w := psh2_hom_ext (fun p => by
          rcases p with ⟨⟨q, hq⟩, b⟩
          cases b
          · rfl
          · refine Quotient.inductionOn q (fun x hx => ?_) hq
            exact Quotient.sound (Or.inr (Or.inr (Or.inl ⟨rfl, hx⟩))))
        isColimit' := ⟨PushoutCocone.IsColimit.mk _
          (fun s => mkPsh2Hom
            (Quotient.lift (fun x => s.inl.app (op (BZ2.star, BZ2.star)) (Quotient.mk setL x)) (by
              have hRstep : ∀ x, invR Y (f.app (op (BZ2.star, BZ2.star)) x) =
                  f.app (op (BZ2.star, BZ2.star)) x →
                  s.inl.app (op (BZ2.star, BZ2.star)) (Quotient.mk setL (invR X x)) =
                    s.inl.app (op (BZ2.star, BZ2.star)) (Quotient.mk setL x) := by
                intro x hR
                have hq : invR Y (mL.app (op (BZ2.star, BZ2.star)) (Quotient.mk setL x)) =
                    mL.app (op (BZ2.star, BZ2.star)) (Quotient.mk setL x) := hR
                have h0 := congrArg (fun g => g.app (op (BZ2.star, BZ2.star))
                  (⟨Quotient.mk setL x, hq⟩, false)) s.condition
                have h1 := congrArg (fun g => g.app (op (BZ2.star, BZ2.star))
                  (⟨Quotient.mk setL x, hq⟩, true)) s.condition
                change s.inl.app (op (BZ2.star, BZ2.star)) (Quotient.mk setL x) =
                    s.inr.app (op (BZ2.star, BZ2.star)) (⟨Quotient.mk setL x, hq⟩, PUnit.unit) at h0
                change s.inl.app (op (BZ2.star, BZ2.star)) (Quotient.mk setL (invR X x)) =
                    s.inr.app (op (BZ2.star, BZ2.star)) (⟨Quotient.mk setL x, hq⟩, PUnit.unit) at h1
                rw [h1, ← h0]
              rintro x₁ x₂ (rfl | ⟨rfl, hL⟩ | ⟨rfl, hR⟩ | ⟨rfl, hL, hR⟩)
              · rfl
              · exact congrArg (s.inl.app (op (BZ2.star, BZ2.star)))
                  (Quotient.sound (Or.inr ⟨rfl, hL⟩))
              · exact hRstep x₂ hR
              · have h1 : Quotient.mk setL (invL X (invR X x₂)) = Quotient.mk setL (invR X x₂) :=
                  Quotient.sound (Or.inr ⟨rfl, by rw [map_invR f, invL_invR, hL]⟩)
                rw [h1, hRstep x₂ hR]))
            (fun q => Quotient.inductionOn q (fun x => map_invL s.inl (Quotient.mk setL x)))
            (fun q => Quotient.inductionOn q (fun x => map_invR s.inl (Quotient.mk setL x))))
          (fun _ => psh2_hom_ext (fun q => Quotient.inductionOn q (fun _ => rfl)))
          (fun s => psh2_hom_ext (fun p => by
            rcases p with ⟨⟨q, hq⟩, ⟨⟩⟩
            refine Quotient.inductionOn q (fun x hx => ?_) hq
            exact congrArg (fun g => g.app (op (BZ2.star, BZ2.star))
              (⟨Quotient.mk setL x, hx⟩, false)) s.condition))
          (fun s k hk _ => psh2_hom_ext (fun q => Quotient.inductionOn q (fun x =>
            congrArg (fun g => g.app (op (BZ2.star, BZ2.star)) (Quotient.mk setL x)) hk)))⟩ }
    have hqRS : S qR := hCob.of_isPushout hpoR
      (hS iR ⟨YR, YR, y1, t1, 𝟙 YR, gen1, ofs_left_id F_Z2 YR, hgenL, ⟨Iso.refl _⟩⟩)
    rw [← hfac]
    change S (e ≫ m)
    rw [← hqLR]
    exact hMult.comp_mem _ _ (hMult.comp_mem _ _ hqLS hqRS) hmS
  · rw [F_Z22.left_eq, F_Z22_right_eq_tensor]
    exact saturation_le_leftOrth_rightOrth _

lemma not_isReflective_F_Z22 : ¬ IsReflective F_Z22 := by
  intro hRefl
  let G2 : Psh2 := mkPsh2 (Bool × Bool)
    (fun p => (!p.1, p.2)) (fun p => (p.1, !p.2))
    (fun p => Prod.ext (Bool.not_not p.1) rfl)
    (fun p => Prod.ext rfl (Bool.not_not p.2))
    (fun _ => rfl)
  let D2 : Psh2 := mkPsh2 Bool (! ·) (! ·) Bool.not_not Bool.not_not (fun _ => rfl)
  let T2 : Psh2 := mkPsh2 PUnit (fun _ => PUnit.unit) (fun _ => PUnit.unit)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  let fGD : G2 ⟶ D2 := mkPsh2Hom (fun p => xor p.1 p.2)
    (fun p => by rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl)
    (fun p => by rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl)
  let gDT : D2 ⟶ T2 := mkPsh2Hom (fun _ => PUnit.unit) (fun _ => rfl) (fun _ => rfl)
  have hfR : F_Z22.right fGD := fun p => by
    rcases p with ⟨a, b⟩
    cases a <;> cases b <;> exact ⟨by decide, by decide⟩
  have hgL : F_Z22.left gDT := by
    intro A B m hm u v huv
    have hfixL : invL A (u.app (op (BZ2.star, BZ2.star)) false) =
        u.app (op (BZ2.star, BZ2.star)) false := by
      apply (hm _).1
      have h0 := congrArg (fun k => k.app (op (BZ2.star, BZ2.star)) false) huv
      have h1 := congrArg (fun k => k.app (op (BZ2.star, BZ2.star)) true) huv
      change m.app (op (BZ2.star, BZ2.star)) (u.app (op (BZ2.star, BZ2.star)) false) =
          v.app (op (BZ2.star, BZ2.star)) PUnit.unit at h0
      change m.app (op (BZ2.star, BZ2.star)) (u.app (op (BZ2.star, BZ2.star)) true) =
          v.app (op (BZ2.star, BZ2.star)) PUnit.unit at h1
      have hL := map_invL u false
      change u.app (op (BZ2.star, BZ2.star)) true =
          invL A (u.app (op (BZ2.star, BZ2.star)) false) at hL
      rw [← map_invL m, ← hL, h1, h0]
    have hfixR : invR A (u.app (op (BZ2.star, BZ2.star)) false) =
        u.app (op (BZ2.star, BZ2.star)) false := by
      apply (hm _).2
      have h0 := congrArg (fun k => k.app (op (BZ2.star, BZ2.star)) false) huv
      have h1 := congrArg (fun k => k.app (op (BZ2.star, BZ2.star)) true) huv
      change m.app (op (BZ2.star, BZ2.star)) (u.app (op (BZ2.star, BZ2.star)) false) =
          v.app (op (BZ2.star, BZ2.star)) PUnit.unit at h0
      change m.app (op (BZ2.star, BZ2.star)) (u.app (op (BZ2.star, BZ2.star)) true) =
          v.app (op (BZ2.star, BZ2.star)) PUnit.unit at h1
      have hR := map_invR u false
      change u.app (op (BZ2.star, BZ2.star)) true =
          invR A (u.app (op (BZ2.star, BZ2.star)) false) at hR
      rw [← map_invR m, ← hR, h1, h0]
    let d : T2 ⟶ A := mkPsh2Hom (fun _ => u.app (op (BZ2.star, BZ2.star)) false)
      (fun _ => hfixL.symm) (fun _ => hfixR.symm)
    refine ⟨d, ⟨psh2_hom_ext (fun b => by
      cases b
      · rfl
      · have hL := map_invL u false
        change u.app (op (BZ2.star, BZ2.star)) true =
            invL A (u.app (op (BZ2.star, BZ2.star)) false) at hL
        change u.app (op (BZ2.star, BZ2.star)) false = u.app (op (BZ2.star, BZ2.star)) true
        rw [hL, hfixL]),
      psh2_hom_ext (fun ⟨⟩ => congrArg (fun k => k.app (op (BZ2.star, BZ2.star)) false) huv)⟩, ?_⟩
    rintro d' ⟨hd'l, _⟩
    exact psh2_hom_ext (fun ⟨⟩ => congrArg (fun k => k.app (op (BZ2.star, BZ2.star)) false) hd'l)
  have hfgL : F_Z22.left (fGD ≫ gDT) := by
    intro A B m hm u v huv
    have hfixL : invL A (u.app (op (BZ2.star, BZ2.star)) (false, false)) =
        u.app (op (BZ2.star, BZ2.star)) (false, false) := by
      apply (hm _).1
      have h0 := congrArg (fun k => k.app (op (BZ2.star, BZ2.star)) (false, false)) huv
      have h1 := congrArg (fun k => k.app (op (BZ2.star, BZ2.star)) (true, false)) huv
      change m.app (op (BZ2.star, BZ2.star)) (u.app (op (BZ2.star, BZ2.star)) (false, false)) =
          v.app (op (BZ2.star, BZ2.star)) PUnit.unit at h0
      change m.app (op (BZ2.star, BZ2.star)) (u.app (op (BZ2.star, BZ2.star)) (true, false)) =
          v.app (op (BZ2.star, BZ2.star)) PUnit.unit at h1
      have hL := map_invL u (false, false)
      change u.app (op (BZ2.star, BZ2.star)) (true, false) =
          invL A (u.app (op (BZ2.star, BZ2.star)) (false, false)) at hL
      rw [← map_invL m, ← hL, h1, h0]
    have hfixR : invR A (u.app (op (BZ2.star, BZ2.star)) (false, false)) =
        u.app (op (BZ2.star, BZ2.star)) (false, false) := by
      apply (hm _).2
      have h0 := congrArg (fun k => k.app (op (BZ2.star, BZ2.star)) (false, false)) huv
      have h1 := congrArg (fun k => k.app (op (BZ2.star, BZ2.star)) (false, true)) huv
      change m.app (op (BZ2.star, BZ2.star)) (u.app (op (BZ2.star, BZ2.star)) (false, false)) =
          v.app (op (BZ2.star, BZ2.star)) PUnit.unit at h0
      change m.app (op (BZ2.star, BZ2.star)) (u.app (op (BZ2.star, BZ2.star)) (false, true)) =
          v.app (op (BZ2.star, BZ2.star)) PUnit.unit at h1
      have hR := map_invR u (false, false)
      change u.app (op (BZ2.star, BZ2.star)) (false, true) =
          invR A (u.app (op (BZ2.star, BZ2.star)) (false, false)) at hR
      rw [← map_invR m, ← hR, h1, h0]
    let d : T2 ⟶ A := mkPsh2Hom (fun _ => u.app (op (BZ2.star, BZ2.star)) (false, false))
      (fun _ => hfixL.symm) (fun _ => hfixR.symm)
    refine ⟨d, ⟨psh2_hom_ext (fun p => by
      rcases p with ⟨a, b⟩
      cases a <;> cases b
      · rfl
      · have hR := map_invR u (false, false)
        change u.app (op (BZ2.star, BZ2.star)) (false, true) =
            invR A (u.app (op (BZ2.star, BZ2.star)) (false, false)) at hR
        change u.app (op (BZ2.star, BZ2.star)) (false, false) =
            u.app (op (BZ2.star, BZ2.star)) (false, true)
        rw [hR, hfixR]
      · have hL := map_invL u (false, false)
        change u.app (op (BZ2.star, BZ2.star)) (true, false) =
            invL A (u.app (op (BZ2.star, BZ2.star)) (false, false)) at hL
        change u.app (op (BZ2.star, BZ2.star)) (false, false) =
            u.app (op (BZ2.star, BZ2.star)) (true, false)
        rw [hL, hfixL]
      · have hL := map_invL u (false, true)
        have hR := map_invR u (false, false)
        change u.app (op (BZ2.star, BZ2.star)) (true, true) =
            invL A (u.app (op (BZ2.star, BZ2.star)) (false, true)) at hL
        change u.app (op (BZ2.star, BZ2.star)) (false, true) =
            invR A (u.app (op (BZ2.star, BZ2.star)) (false, false)) at hR
        change u.app (op (BZ2.star, BZ2.star)) (false, false) =
            u.app (op (BZ2.star, BZ2.star)) (true, true)
        rw [hL, hR, hfixR, hfixL]),
      psh2_hom_ext (fun ⟨⟩ =>
        congrArg (fun k => k.app (op (BZ2.star, BZ2.star)) (false, false)) huv)⟩, ?_⟩
    rintro d' ⟨hd'l, _⟩
    exact psh2_hom_ext (fun ⟨⟩ =>
      congrArg (fun k => k.app (op (BZ2.star, BZ2.star)) (false, false)) hd'l)
  have hfL : F_Z22.left fGD :=
    @MorphismProperty.HasOfPostcompProperty.of_postcomp _ _ _ _
      hRefl.toHasOfPostcompProperty _ _ _ fGD gDT hgL hfgL
  obtain ⟨d, ⟨hdl, _⟩, _⟩ := hfL fGD hfR (𝟙 G2) (𝟙 D2) (by simp)
  have h0 := congrArg (fun k => k.app (op (BZ2.star, BZ2.star)) (false, false)) hdl
  have h1 := congrArg (fun k => k.app (op (BZ2.star, BZ2.star)) (true, true)) hdl
  change d.app (op (BZ2.star, BZ2.star)) false = (false, false) at h0
  change d.app (op (BZ2.star, BZ2.star)) false = (true, true) at h1
  have hcontr : (false, false) = (true, true) := h0.symm.trans h1
  exact Bool.false_ne_true (congrArg Prod.fst hcontr)

end Counterexample

end OMA.P_mo_233747

theorem OMA.solution : type_of% @OMA.S_mo_233747.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B T _ _ _ _ P F_A F_B F_T hR hpA hpB
    exact OMA.P_mo_233747.proper_preserved P F_A F_B F_T hR hpA hpB
  · intro A B T _ _ _ P F_A F_B F_T hR hcA hcB
    exact OMA.P_mo_233747.coreflective_preserved P F_A F_B F_T hR hcA hcB
  · intro A B T _ _ _ _ _ _ P F_A F_B F_T hR hsA hsB
    exact OMA.P_mo_233747.smallGenerated_preserved P F_A F_B F_T hR hsA hsB
  · refine ⟨OMA.P_mo_233747.Psh1, OMA.P_mo_233747.Psh1, OMA.P_mo_233747.Psh2,
      inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance,
      OMA.P_mo_233747.P_Z2, OMA.P_mo_233747.F_Z2, OMA.P_mo_233747.F_Z2, OMA.P_mo_233747.F_Z22,
      ⟨OMA.P_mo_233747.F_Z22_right_eq_tensor, OMA.P_mo_233747.F_Z22_left_eq_saturation⟩,
      OMA.P_mo_233747.isReflective_F_Z2, OMA.P_mo_233747.isReflective_F_Z2,
      OMA.P_mo_233747.isSemiLeftExact_F_Z2, OMA.P_mo_233747.isSemiLeftExact_F_Z2,
      OMA.P_mo_233747.isSimple_F_Z2, OMA.P_mo_233747.isSimple_F_Z2,
      OMA.P_mo_233747.isSmallGeneratedByFinitelyPresentable_F_Z2,
      OMA.P_mo_233747.isSmallGeneratedByFinitelyPresentable_F_Z2,
      OMA.P_mo_233747.F_Z2_left_epi, OMA.P_mo_233747.F_Z2_left_epi,
      OMA.P_mo_233747.not_isReflective_F_Z22,
      fun h => OMA.P_mo_233747.not_isReflective_F_Z22 h.1,
      fun h => OMA.P_mo_233747.not_isReflective_F_Z22 h.1⟩
