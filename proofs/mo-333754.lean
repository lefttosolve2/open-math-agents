import OMAStatements.S_mo_333754

/-!
# Disproof of MO 333754: the diagonal edge of `St_id^+((Δ^2)^♯)(2) ≅ (Δ^1)^2` is unmarked

We disprove the claim that for every quasicategory `X` and `φ = id : ℭ[X] → ℭ[X]`, every edge of
`St_φ^+(X^♯)(x)` is marked for every `x ∈ ℭ[X]_0`.

Explicit counterexample: `X = Δ[2]`, which is a quasicategory via `Δ[2] ≅ nerve (ULift (Fin 3))`.
1. Its simplicial rigidification is `C2 = SimplicialThickening (ULift (Fin 3))` with universal
   unit `η2 : Δ[2] ⟶ SimplicialNerve C2` corresponding by Yoneda to `id_C2`.
2. We construct the marked straightening `St2 : MarkedSimplicialFunctor C2` explicitly:
   - `St2.obj i` has underlying simplicial set `coneHom 2 i.as = Map_{ℭ[(Δ^2)^◁]}(⊥, i)`
     (`Δ^0` at `i = 0`, `Δ^1` at `i = 1`, `(Δ^1)^2` at `i = 2`),
   - marked edges are all edges except the diagonal edge `{⊥, 2} ⊆ {⊥, 0, 1, 2}` at `i = 2`
     (so all 4 boundary edges of `(Δ^1)^2` and all degenerate edges are marked, while the diagonal
     edge is not).
3. We prove `St2` is a `Map^♯`-enriched `MarkedSimplicialFunctor C2`, build the unit
   `u2 : UnPlusHom C2 η2 (sharpSelf Δ[2]) St2`, and prove `IsStraightening` by exhibiting an
   explicit two-sided inverse to `τ ↦ u2.postcomp τ` (evaluating at the identity 2-simplex of
   `Δ[2]` and showing all 4 boundary edges at `i = 2` are forced marked by `e_{02}`, `e_{12}`,
   `e_{01}`, and `Map^♯`-action of `sHom 0 2` on `i = 0`).
4. Finally, the diagonal edge `{⊥, 2} ⊆ {⊥, 0, 1, 2}` is not in `(St2.obj ⟨⟨2⟩⟩).marked`, so
   `¬ (St2.obj ⟨⟨2⟩⟩).IsSharp`.
-/

namespace MO333754Disproof

open CategoryTheory Simplicial MonoidalCategory SimplicialCategory OMA.S_mo_333754

/-! ### Part 1: `Δ[2]` is a quasicategory and `C2 = ℭ[Δ^2]` is its rigidification -/

private abbrev C2 : Type := SimplicialThickening (ULift.{0} (Fin 3))

private lemma quasicategory_of_iso {A B : SSet.{0}} [SSet.Quasicategory B] (e : A ≅ B) :
    SSet.Quasicategory A where
  hornFilling' {n i} σ₀ h0 hn := by
    obtain ⟨σ, hσ⟩ := SSet.Quasicategory.hornFilling h0 hn (σ₀ ≫ e.hom)
    refine ⟨σ ≫ e.inv, ?_⟩
    rw [← Category.assoc, ← hσ, Category.assoc, e.hom_inv_id, Category.comp_id]

private lemma quasicategory_Δ2 : SSet.Quasicategory (Δ[2] : SSet.{0}) :=
  quasicategory_of_iso (SSet.stdSimplex.isoNerve 2)

private noncomputable def η2 : (Δ[2] : SSet.{0}) ⟶ SimplicialNerve C2 :=
  SSet.yonedaEquiv.symm (EnrichedFunctor.id SSet C2)

private def id2 : (Δ[2] : SSet.{0}) _⦋2⦌ :=
  SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)

private lemma id_comp_enriched {C D : Type} [Category.{0} C] [SimplicialCategory C]
    [Category.{0} D] [SimplicialCategory D] (G : EnrichedFunctor SSet C D) :
    (EnrichedFunctor.id SSet C).comp SSet G = G := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun _ _ => ?_)
  simp [EnrichedFunctor.comp, EnrichedFunctor.id]

private lemma comp_id_enriched {C D : Type} [Category.{0} C] [SimplicialCategory C]
    [Category.{0} D] [SimplicialCategory D] (G : EnrichedFunctor SSet C D) :
    G.comp SSet (EnrichedFunctor.id SSet D) = G := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun _ _ => ?_)
  simp [EnrichedFunctor.comp, EnrichedFunctor.id]

private lemma yonedaEquiv_η2_comp {D : Type} [Category.{0} D] [SimplicialCategory D]
    (G : EnrichedFunctor SSet C2 D) :
    SSet.yonedaEquiv (η2 ≫ simplicialNerveMap G) = G := by
  rw [SSet.yonedaEquiv_comp]
  have h : SSet.yonedaEquiv η2 = EnrichedFunctor.id SSet C2 :=
    (@SSet.yonedaEquiv (SimplicialNerve C2) ⦋2⦌).apply_symm_apply (EnrichedFunctor.id SSet C2)
  change (simplicialNerveMap G).app (Opposite.op ⦋2⦌) (SSet.yonedaEquiv η2) = G
  rw [h]
  exact id_comp_enriched G

private lemma isRigidification_Δ2 : IsRigidification (Δ[2] : SSet.{0}) C2 η2 := by
  intro D _ _
  constructor
  · intro G₁ G₂ h
    have h1 := congrArg SSet.yonedaEquiv h
    rw [yonedaEquiv_η2_comp, yonedaEquiv_η2_comp] at h1
    exact h1
  · intro f
    refine ⟨SSet.yonedaEquiv f, ?_⟩
    apply SSet.yonedaEquiv.injective
    exact yonedaEquiv_η2_comp (SSet.yonedaEquiv f)

private lemma η2_app_eq {n : ℕ} (σ : (Δ[2] : SSet.{0}) _⦋n⦌) :
    η2.app (Opposite.op ⦋n⦌) σ =
      SimplicialThickening.functor (SSet.stdSimplex.objEquiv σ).toOrderHom.uliftMap := by
  change (SimplicialNerve C2).map (SSet.stdSimplex.objEquiv σ).op (EnrichedFunctor.id SSet C2) = _
  change (SimplicialThickening.functor (SSet.stdSimplex.objEquiv σ).toOrderHom.uliftMap).comp
    SSet (EnrichedFunctor.id SSet C2) = _
  exact comp_id_enriched _

private lemma η2_app_obj {n : ℕ} (σ : (Δ[2] : SSet.{0}) _⦋n⦌) (i : ULift.{0} (Fin (n + 1))) :
    (η2.app (Opposite.op ⦋n⦌) σ).obj ⟨i⟩ =
      ⟨(SSet.stdSimplex.objEquiv σ).toOrderHom.uliftMap i⟩ := by
  rw [η2_app_eq]
  rfl

private lemma η2_app_id2 : η2.app (Opposite.op ⦋2⦌) id2 = EnrichedFunctor.id SSet C2 := by
  rw [η2_app_eq]
  unfold id2
  rw [Equiv.apply_symm_apply]
  change SimplicialThickening.functor (OrderHom.id (α := ULift.{0} (Fin 3))) = _
  exact SimplicialThickening.functor_id (ULift.{0} (Fin 3))

/-! ### Part 2: Explicit marked straightening `St2` of `(Δ^2)^♯` -/

private def v0 : ConePoset 2 := WithBot.some (ULift.up (0 : Fin 3))
private def v1 : ConePoset 2 := WithBot.some (ULift.up (1 : Fin 3))
private def v2 : ConePoset 2 := WithBot.some (ULift.up (2 : Fin 3))

/-- The sole unmarked edge of `St2`: the diagonal `{⊥, 2} ⊆ {⊥, 0, 1, 2}` at object `2`. -/
private def IsDiagEdgeAt (i : C2) (e : (coneHom 2 i.as) _⦋1⦌) : Prop :=
  i.as.down = 2 ∧ v0 ∉ (e.obj 0).I ∧ v1 ∉ (e.obj 0).I ∧ v0 ∈ (e.obj 1).I ∧ v1 ∈ (e.obj 1).I

private def stObj (i : C2) : MarkedSSet where
  base := coneHom 2 i.as
  marked := {e | ¬ IsDiagEdgeAt i e}
  degen_mem x := by
    intro ⟨_, h0n, _, h0m, _⟩
    have heq : (((coneHom 2 i.as).σ 0 x).obj 0) = (((coneHom 2 i.as).σ 0 x).obj 1) := rfl
    exact h0n (heq ▸ h0m)

private lemma coneAct_app_obj {n : ℕ} {i j : ULift.{0} (Fin (n + 1))}
    {k : SimplexCategoryᵒᵖ} (x : (coneHom n i).obj k)
    (γ : (sHom (SimplicialThickening.mk i) (SimplicialThickening.mk j)).obj k)
    (t : Fin (k.unop.len + 1)) :
    (((coneAct n i j).app k (x, γ)).obj t).I =
      (x.obj t).I ∪ (WithBot.some '' (γ.obj t).I) := by
  rfl

private lemma path_hom_ext {J : Type} [LinearOrder J] {a b : J}
    {p q : SimplicialThickening.Path a b} (f g : p ⟶ q) : f = g := by
  rcases f with ⟨⟨⟨_⟩⟩⟩
  rcases g with ⟨⟨⟨_⟩⟩⟩
  rfl

private lemma coneAct_id (i : C2) :
    (ρ_ (coneHom 2 i.as)).inv ≫ ((coneHom 2 i.as) ◁ eId SSet i) ≫ coneAct 2 i.as i.as =
      𝟙 (coneHom 2 i.as) := by
  ext Δ x
  refine CategoryTheory.Functor.ext (fun t => ?_) (fun _ _ _ => path_hom_ext _ _)
  apply SimplicialThickening.hom_ext
  intro z
  change z ∈ (x.obj t).I ∪ (WithBot.some '' {i.as}) ↔ z ∈ (x.obj t).I
  simp only [Set.image_singleton, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro (h | rfl)
    · exact h
    · exact (x.obj t).right
  · exact Or.inl

private lemma coneAct_comp (i j k : C2) :
    (α_ (coneHom 2 i.as) (sHom i j) (sHom j k)).hom ≫
      ((coneHom 2 i.as) ◁ sHomComp i j k) ≫ coneAct 2 i.as k.as =
      (coneAct 2 i.as j.as ▷ sHom j k) ≫ coneAct 2 j.as k.as := by
  ext Δ p
  obtain ⟨⟨x, γ1⟩, γ2⟩ := p
  refine CategoryTheory.Functor.ext (fun t => ?_) (fun _ _ _ => path_hom_ext _ _)
  apply SimplicialThickening.hom_ext
  intro z
  change z ∈ (x.obj t).I ∪ (WithBot.some '' ((γ1.obj t).I ∪ (γ2.obj t).I)) ↔
    z ∈ ((x.obj t).I ∪ (WithBot.some '' (γ1.obj t).I)) ∪ (WithBot.some '' (γ2.obj t).I)
  simp [Set.image_union, Set.union_assoc]

private def St2 : MarkedSimplicialFunctor C2 where
  obj := stObj
  act {i j} := coneAct 2 i.as j.as
  act_marked {i j} e γ he := by
    dsimp only [stObj] at e he ⊢
    intro ⟨hj2, h0n, h1n, h0m, h1m⟩
    have hi_cases : i.as.down = 0 ∨ i.as.down = 1 ∨ i.as.down = 2 := by omega
    rcases hi_cases with hi0 | hi1 | hi2
    · apply h0n
      change v0 ∈ (e.obj 0).I ∪ (WithBot.some '' (γ.obj 0).I)
      left
      have hr : WithBot.some i.as ∈ (e.obj 0).I := (e.obj 0).right
      have hvi : WithBot.some i.as = v0 := congrArg WithBot.some (ULift.ext _ _ hi0)
      exact hvi ▸ hr
    · apply h1n
      change v1 ∈ (e.obj 0).I ∪ (WithBot.some '' (γ.obj 0).I)
      left
      have hr : WithBot.some i.as ∈ (e.obj 0).I := (e.obj 0).right
      have hvi : WithBot.some i.as = v1 := congrArg WithBot.some (ULift.ext _ _ hi1)
      exact hvi ▸ hr
    · apply he
      refine ⟨hi2, ?_, ?_, ?_, ?_⟩
      · intro h
        exact h0n (Or.inl h : v0 ∈ (e.obj 0).I ∪ (WithBot.some '' (γ.obj 0).I))
      · intro h
        exact h1n (Or.inl h : v1 ∈ (e.obj 0).I ∪ (WithBot.some '' (γ.obj 0).I))
      · change v0 ∈ (e.obj 1).I ∪ (WithBot.some '' (γ.obj 1).I) at h0m
        rcases h0m with h | ⟨u, hu, hvu⟩
        · exact h
        · exfalso
          have hle : i.as.down ≤ u.down := (γ.obj 1).left_le u hu
          have hu0 : u.down = 0 := congrArg ULift.down (WithBot.coe_eq_coe.mp hvu)
          rw [hi2, hu0] at hle
          omega
      · change v1 ∈ (e.obj 1).I ∪ (WithBot.some '' (γ.obj 1).I) at h1m
        rcases h1m with h | ⟨u, hu, hvu⟩
        · exact h
        · exfalso
          have hle : i.as.down ≤ u.down := (γ.obj 1).left_le u hu
          have hu1 : u.down = 1 := congrArg ULift.down (WithBot.coe_eq_coe.mp hvu)
          rw [hi2, hu1] at hle
          omega
  act_id := coneAct_id
  act_comp := coneAct_comp

/-! ### Part 3: The unit `u2 : sharpSelf Δ[2] ⟶ Un_η2^+(St2)` -/

private lemma coneHomMap_id (n : ℕ) (i : ULift.{0} (Fin (n + 1))) :
    coneHomMap (𝟙 ⦋n⦌) i = 𝟙 (coneHom n i) := by
  ext Δ x
  refine CategoryTheory.Functor.ext (fun t => ?_) (fun _ _ _ => path_hom_ext _ _)
  apply SimplicialThickening.hom_ext
  intro z
  change z ∈ withBotMap (𝟙 ⦋n⦌) '' (x.obj t).I ↔ z ∈ (x.obj t).I
  have hfun : (withBotMap (𝟙 ⦋n⦌) : ConePoset n → ConePoset n) = id := by
    funext a; cases a <;> rfl
  rw [hfun, Set.image_id]

private lemma coneHomMap_comp {k m n : ℕ} (f : ⦋k⦌ ⟶ ⦋m⦌) (g : ⦋m⦌ ⟶ ⦋n⦌)
    (i : ULift.{0} (Fin (k + 1))) :
    coneHomMap (f ≫ g) i = coneHomMap f i ≫ coneHomMap g (f.toOrderHom.uliftMap i) := by
  ext Δ x
  refine CategoryTheory.Functor.ext (fun t => ?_) (fun _ _ _ => path_hom_ext _ _)
  apply SimplicialThickening.hom_ext
  intro z
  change z ∈ withBotMap (f ≫ g) '' (x.obj t).I ↔
    z ∈ withBotMap g '' (withBotMap f '' (x.obj t).I)
  rw [Set.image_image]
  have hfun : (withBotMap (f ≫ g) : ConePoset k → ConePoset n) =
      fun a => withBotMap g (withBotMap f a) := by
    funext a; cases a <;> rfl
  rw [hfun]

private lemma coneHomMap_act {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (i j : ULift.{0} (Fin (m + 1))) :
    coneAct m i j ≫ coneHomMap f j =
      (coneHomMap f i ⊗ₘ (SimplicialThickening.functor f.toOrderHom.uliftMap).map ⟨i⟩ ⟨j⟩) ≫
        coneAct n (f.toOrderHom.uliftMap i) (f.toOrderHom.uliftMap j) := by
  ext Δ p
  obtain ⟨x, γ⟩ := p
  refine CategoryTheory.Functor.ext (fun t => ?_) (fun _ _ _ => path_hom_ext _ _)
  apply SimplicialThickening.hom_ext
  intro z
  change z ∈ withBotMap f '' ((x.obj t).I ∪ (WithBot.some '' (γ.obj t).I)) ↔
    z ∈ (withBotMap f '' (x.obj t).I) ∪
      (WithBot.some '' (f.toOrderHom.uliftMap '' (γ.obj t).I))
  simp only [Set.image_union, Set.image_image, Set.mem_union]
  rfl

private noncomputable def u2Comp (n : ℕ) (σ : (Δ[2] : SSet.{0}) _⦋n⦌)
    (i : ULift.{0} (Fin (n + 1))) :
    coneHom n i ⟶ (St2.obj ((η2.app (Opposite.op ⦋n⦌) σ).obj ⟨i⟩)).base :=
  coneHomMap (SSet.stdSimplex.objEquiv σ) i

private lemma objEquiv_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (σ : (Δ[2] : SSet.{0}) _⦋n⦌) :
    SSet.stdSimplex.objEquiv ((Δ[2] : SSet.{0}).map f.op σ) =
      f ≫ SSet.stdSimplex.objEquiv σ := by
  rfl

private noncomputable def u2 :
    UnPlusHom C2 η2 (MarkedSSetOver.sharpSelf (Δ[2] : SSet.{0})) St2 where
  comp := u2Comp
  act_compat n σ i j := by
    change coneAct n i j ≫ coneHomMap (SSet.stdSimplex.objEquiv σ) j =
      (coneHomMap (SSet.stdSimplex.objEquiv σ) i ⊗ₘ
        (η2.app (Opposite.op ⦋n⦌) σ).map ⟨i⟩ ⟨j⟩) ≫
        coneAct 2 ((SSet.stdSimplex.objEquiv σ).toOrderHom.uliftMap i)
          ((SSet.stdSimplex.objEquiv σ).toOrderHom.uliftMap j)
    have hmap :
        (η2.app (Opposite.op ⦋n⦌) σ).map ⟨i⟩ ⟨j⟩ =
          (SimplicialThickening.functor (SSet.stdSimplex.objEquiv σ).toOrderHom.uliftMap).map
            ⟨i⟩ ⟨j⟩ :=
      Category.comp_id _
    rw [hmap]
    exact coneHomMap_act (SSet.stdSimplex.objEquiv σ) i j
  naturality {m n} f σ i k x := by
    change HEq
      ((coneHomMap (SSet.stdSimplex.objEquiv ((Δ[2] : SSet.{0}).map f.op σ)) i).app k x)
      ((coneHomMap f i ≫ coneHomMap (SSet.stdSimplex.objEquiv σ) (f.toOrderHom.uliftMap i)).app
        k x)
    have hobj :
        SSet.stdSimplex.objEquiv ((Δ[2] : SSet.{0}).map f.op σ) =
          f ≫ SSet.stdSimplex.objEquiv σ := rfl
    rw [hobj, coneHomMap_comp]
    exact HEq.rfl
  marked_compat e _ := by
    change (coneHomMap (SSet.stdSimplex.objEquiv e) (ULift.up.{0} (1 : Fin 2))).app
        (Opposite.op ⦋1⦌) canonicalEdge ∈
      (stObj ⟨(SSet.stdSimplex.objEquiv e).toOrderHom.uliftMap (ULift.up.{0} (1 : Fin 2))⟩).marked
    intro ⟨h2, _, _, h0m, h1m⟩
    change v0 ∈ withBotMap (SSet.stdSimplex.objEquiv e) '' canonicalPath₁.I at h0m
    change v1 ∈ withBotMap (SSet.stdSimplex.objEquiv e) '' canonicalPath₁.I at h1m
    rcases h0m with ⟨a, ha, ha0⟩
    rcases h1m with ⟨b, hb, hb1⟩
    simp only [canonicalPath₁, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    have hfe0 : (SSet.stdSimplex.objEquiv e).toOrderHom 0 = (0 : Fin 3) := by
      rcases ha with rfl | rfl | rfl
      · cases ha0
      · change WithBot.some
          ((SSet.stdSimplex.objEquiv e).toOrderHom.uliftMap (ULift.up.{0} (0 : Fin 2))) = v0 at ha0
        exact congrArg ULift.down (WithBot.coe_eq_coe.mp ha0)
      · change WithBot.some
          ((SSet.stdSimplex.objEquiv e).toOrderHom.uliftMap (ULift.up.{0} (1 : Fin 2))) = v0 at ha0
        have h0 : (SSet.stdSimplex.objEquiv e).toOrderHom 1 = (0 : Fin 3) :=
          congrArg ULift.down (WithBot.coe_eq_coe.mp ha0)
        have h2' : (SSet.stdSimplex.objEquiv e).toOrderHom 1 = (2 : Fin 3) := h2
        exact absurd (h0.symm.trans h2') (by decide)
    have hfe1 : (SSet.stdSimplex.objEquiv e).toOrderHom 0 = (1 : Fin 3) := by
      rcases hb with rfl | rfl | rfl
      · cases hb1
      · change WithBot.some
          ((SSet.stdSimplex.objEquiv e).toOrderHom.uliftMap (ULift.up.{0} (0 : Fin 2))) = v1 at hb1
        exact congrArg ULift.down (WithBot.coe_eq_coe.mp hb1)
      · change WithBot.some
          ((SSet.stdSimplex.objEquiv e).toOrderHom.uliftMap (ULift.up.{0} (1 : Fin 2))) = v1 at hb1
        have h1 : (SSet.stdSimplex.objEquiv e).toOrderHom 1 = (1 : Fin 3) :=
          congrArg ULift.down (WithBot.coe_eq_coe.mp hb1)
        have h2' : (SSet.stdSimplex.objEquiv e).toOrderHom 1 = (2 : Fin 3) := h2
        exact absurd (h1.symm.trans h2') (by decide)
    exact absurd (hfe0.symm.trans hfe1) (by decide)

/-! ### Part 4: Proof of `IsStraightening` for `(St2, u2)` -/

private lemma marked_natTrans_ext {F G : MarkedSimplicialFunctor C2}
    {τ₁ τ₂ : MarkedNatTrans F G} (h : ∀ c, τ₁.app c = τ₂.app c) : τ₁ = τ₂ := by
  cases τ₁; cases τ₂; congr; funext c; exact h c

private lemma unPlusHom_ext {F : MarkedSimplicialFunctor C2}
    {g₁ g₂ : UnPlusHom C2 η2 (MarkedSSetOver.sharpSelf (Δ[2] : SSet.{0})) F}
    (h : ∀ n σ i, g₁.comp n σ i = g₂.comp n σ i) : g₁ = g₂ := by
  cases g₁; cases g₂; congr; funext n σ i; exact h n σ i

private def mkSimplexHom (a b : Fin 3) (hab : a ≤ b) : ⦋1⦌ ⟶ ⦋2⦌ :=
  SimplexCategory.Hom.mk ⟨fun t => if t = 0 then a else b, by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all⟩

private def mkSimplexEdge (a b : Fin 3) (hab : a ≤ b) : (Δ[2] : SSet.{0}) _⦋1⦌ :=
  SSet.stdSimplex.objEquiv.symm (mkSimplexHom a b hab)

private lemma path_subset_of_arrow {J : Type} [LinearOrder J] {a b : J}
    (e : (nerve (SimplicialThickening.Path a b)) _⦋1⦌) :
    (e.obj 0).I ⊆ (e.obj 1).I :=
  (e.map (homOfLE (Fin.zero_le (1 : Fin 2)))).1.1.1

private lemma path_mem_cases (z : ConePoset 2) :
    z = ⊥ ∨ z = v0 ∨ z = v1 ∨ z = v2 := by
  cases z with
  | none => exact Or.inl rfl
  | some u =>
    rcases u with ⟨u⟩
    fin_cases u
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

private lemma not_mem_of_lt {i : ULift.{0} (Fin 3)}
    (p : SimplicialThickening.Path (⊥ : ConePoset 2) (WithBot.some i))
    {k : Fin 3} (hk : i.down < k) : WithBot.some (ULift.up k) ∉ p.I := by
  intro hz
  have hle : (ULift.up k : ULift.{0} (Fin 3)) ≤ i := WithBot.coe_le_coe.mp (p.le_right _ hz)
  have hle' : k ≤ i.down := hle
  omega

private lemma edge_eq_of_obj_eq {i : ULift.{0} (Fin 3)}
    {e₁ e₂ : (coneHom 2 i) _⦋1⦌}
    (h0 : (e₁.obj 0).I = (e₂.obj 0).I) (h1 : (e₁.obj 1).I = (e₂.obj 1).I) :
    e₁ = e₂ := by
  refine CategoryTheory.Functor.ext (fun t => ?_) (fun _ _ _ => path_hom_ext _ _)
  fin_cases t
  · exact SimplicialThickening.Path.ext h0
  · exact SimplicialThickening.Path.ext h1

private lemma edge_degen_of_eq {i : ULift.{0} (Fin 3)}
    (e : (coneHom 2 i) _⦋1⦌) (h : (e.obj 0).I = (e.obj 1).I) :
    e = (coneHom 2 i).σ 0 (ComposableArrows.mk₀ (e.obj 0)) := by
  apply edge_eq_of_obj_eq
  · rfl
  · exact h.symm

private def path02₀ : SimplicialThickening.Path (ULift.up (0 : Fin 3)) (ULift.up (2 : Fin 3)) where
  I := {ULift.up (0 : Fin 3), ULift.up (2 : Fin 3)}
  left := Or.inl rfl
  right := Or.inr rfl
  left_le _ _ := Fin.zero_le _
  le_right _ _ := Fin.le_last _

private def path02₁ : SimplicialThickening.Path (ULift.up (0 : Fin 3)) (ULift.up (2 : Fin 3)) where
  I := {ULift.up (0 : Fin 3), ULift.up (1 : Fin 3), ULift.up (2 : Fin 3)}
  left := Or.inl rfl
  right := Or.inr (Or.inr rfl)
  left_le _ _ := Fin.zero_le _
  le_right _ _ := Fin.le_last _

private def γ02 : (sHom (⟨⟨0⟩⟩ : C2) (⟨⟨2⟩⟩ : C2)) _⦋1⦌ :=
  ComposableArrows.mk₁
    (⟨⟨⟨fun _ h => Or.elim h Or.inl (fun h2 => Or.inr (Or.inr h2))⟩⟩⟩ :
      (path02₀ : (⟨⟨0⟩⟩ : C2) ⟶ ⟨⟨2⟩⟩) ⟶ path02₁)

private def path12 : SimplicialThickening.Path (ULift.up (1 : Fin 3)) (ULift.up (2 : Fin 3)) where
  I := {ULift.up (1 : Fin 3), ULift.up (2 : Fin 3)}
  left := Or.inl rfl
  right := Or.inr rfl
  left_le _ h := by
    rcases h with rfl | rfl
    · exact le_rfl
    · change (1 : Fin 3) ≤ 2; decide
  le_right _ _ := Fin.le_last _

private def γ12 : (sHom (⟨⟨1⟩⟩ : C2) (⟨⟨2⟩⟩ : C2)) _⦋1⦌ :=
  ComposableArrows.mk₁ (𝟙 (path12 : (⟨⟨1⟩⟩ : C2) ⟶ ⟨⟨2⟩⟩))

private def path00 : SimplicialThickening.Path (⊥ : ConePoset 2) v0 where
  I := {⊥, v0}
  left := Or.inl rfl
  right := Or.inr rfl
  left_le _ _ := bot_le
  le_right _ h := Or.elim h (fun h1 => h1.symm ▸ bot_le) (fun h2 => h2.symm ▸ le_rfl)

private def e0Degen : (coneHom 2 ⟨0⟩) _⦋1⦌ :=
  (coneHom 2 ⟨0⟩).σ 0 (ComposableArrows.mk₀ path00)

private lemma g_comp_edge_marked {F : MarkedSimplicialFunctor C2}
    (g : UnPlusHom C2 η2 (MarkedSSetOver.sharpSelf (Δ[2] : SSet.{0})) F)
    (a b : Fin 3) (hab : a ≤ b) :
    ((g.comp 2 id2 ⟨b⟩).app (Opposite.op ⦋1⦌)
      ((coneHomMap (mkSimplexHom a b hab) ⟨1⟩).app (Opposite.op ⦋1⦌) canonicalEdge)) ∈
      (F.obj ⟨⟨b⟩⟩).marked := by
  let f : ⦋1⦌ ⟶ ⦋2⦌ := mkSimplexHom a b hab
  have hmap : (Δ[2] : SSet.{0}).map f.op id2 = mkSimplexEdge a b hab := by
    apply SSet.stdSimplex.objEquiv.injective
    rw [objEquiv_map]
    unfold id2 mkSimplexEdge
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.comp_id]
  have hnat := g.naturality f id2 ⟨1⟩ (Opposite.op ⦋1⦌) canonicalEdge
  have hm := g.marked_compat (mkSimplexEdge a b hab) trivial
  change (g.comp 1 (mkSimplexEdge a b hab) ⟨1⟩).app (Opposite.op ⦋1⦌) canonicalEdge ∈
    (F.obj ((η2.app (Opposite.op ⦋1⦌) (mkSimplexEdge a b hab)).obj ⟨⟨1⟩⟩)).marked at hm
  rw [← hmap] at hm
  have hnat' :
      ((g.comp 1 ((Δ[2] : SSet.{0}).map f.op id2) ⟨1⟩).app (Opposite.op ⦋1⦌) canonicalEdge) =
        ((g.comp 2 id2 ⟨b⟩).app (Opposite.op ⦋1⦌)
          ((coneHomMap f ⟨1⟩).app (Opposite.op ⦋1⦌) canonicalEdge)) :=
    eq_of_heq hnat
  rw [← hnat']
  exact hm

private lemma app_degen_marked {F : MarkedSimplicialFunctor C2} {c : C2}
    {A : SSet.{0}} (α : A ⟶ (F.obj c).base) (x : A _⦋0⦌) :
    α.app (Opposite.op ⦋1⦌) (A.σ 0 x) ∈ (F.obj c).marked := by
  have h := ConcreteCategory.congr_hom (α.naturality (SimplexCategory.σ (0 : Fin 1)).op) x
  change α.app (Opposite.op ⦋1⦌) (A.σ 0 x) = (F.obj c).base.σ 0 (α.app (Opposite.op ⦋0⦌) x) at h
  rw [h]
  exact (F.obj c).degen_mem _

private lemma g_comp_act_marked {F : MarkedSimplicialFunctor C2}
    (g : UnPlusHom C2 η2 (MarkedSSetOver.sharpSelf (Δ[2] : SSet.{0})) F)
    {i j : ULift.{0} (Fin 3)} (e : (coneHom 2 i) _⦋1⦌)
    (γ : (sHom (SimplicialThickening.mk i) (SimplicialThickening.mk j)) _⦋1⦌)
    (he : (g.comp 2 id2 i).app (Opposite.op ⦋1⦌) e ∈
      (F.obj ((η2.app (Opposite.op ⦋2⦌) id2).obj ⟨i⟩)).marked) :
    (g.comp 2 id2 j).app (Opposite.op ⦋1⦌) ((coneAct 2 i j).app (Opposite.op ⦋1⦌) (e, γ)) ∈
      (F.obj ((η2.app (Opposite.op ⦋2⦌) id2).obj ⟨j⟩)).marked := by
  have hact := congrArg (fun α => α.app (Opposite.op ⦋1⦌) (e, γ)) (g.act_compat 2 id2 i j)
  dsimp only [MarkedSSetOver.sharpSelf, MarkedSSet.sharp, CategoryStruct.id] at hact
  change (g.comp 2 id2 j).app (Opposite.op ⦋1⦌) ((coneAct 2 i j).app (Opposite.op ⦋1⦌) (e, γ)) =
    F.act.app (Opposite.op ⦋1⦌)
      ((g.comp 2 id2 i).app (Opposite.op ⦋1⦌) e,
        ((η2.app (Opposite.op ⦋2⦌) id2).map ⟨i⟩ ⟨j⟩).app (Opposite.op ⦋1⦌) γ) at hact
  rw [hact]
  exact F.act_marked _ _ he

private noncomputable def invNatTrans {F : MarkedSimplicialFunctor C2}
    (g : UnPlusHom C2 η2 (MarkedSSetOver.sharpSelf (Δ[2] : SSet.{0})) F) :
    MarkedNatTrans St2 F where
  app c := g.comp 2 id2 c.as
  app_marked c e he := by
    dsimp only [St2, stObj] at e he
    rcases c with ⟨⟨cd⟩⟩
    fin_cases cd
    · -- c = 0: every edge in coneHom 2 0 is degenerate
      have hsub : (e.obj 0).I = (e.obj 1).I := by
        ext z; constructor
        · exact fun hz => path_subset_of_arrow e hz
        · intro hz
          rcases path_mem_cases z with rfl | rfl | rfl | rfl
          · exact (e.obj 0).left
          · exact (e.obj 0).right
          · exact absurd hz (not_mem_of_lt (e.obj 1) (by decide : (0 : Fin 3) < 1))
          · exact absurd hz (not_mem_of_lt (e.obj 1) (by decide : (0 : Fin 3) < 2))
      rw [edge_degen_of_eq e hsub]
      exact app_degen_marked (g.comp 2 id2 ⟨0⟩) _
    · -- c = 1: edge is degenerate or {⊥, 1} ⊆ {⊥, 0, 1} (from e_{01})
      by_cases h00 : v0 ∈ (e.obj 0).I
      · have hsub : (e.obj 0).I = (e.obj 1).I := by
          ext z; constructor
          · exact fun hz => path_subset_of_arrow e hz
          · intro hz
            rcases path_mem_cases z with rfl | rfl | rfl | rfl
            · exact (e.obj 0).left
            · exact h00
            · exact (e.obj 0).right
            · exact absurd hz (not_mem_of_lt (e.obj 1) (by decide : (1 : Fin 3) < 2))
        rw [edge_degen_of_eq e hsub]
        exact app_degen_marked (g.comp 2 id2 ⟨1⟩) _
      · by_cases h01 : v0 ∈ (e.obj 1).I
        · have heq : e =
              (coneHomMap (mkSimplexHom 0 1 (by decide)) ⟨1⟩).app
                (Opposite.op ⦋1⦌) canonicalEdge := by
            apply edge_eq_of_obj_eq
            · ext z
              change z ∈ (e.obj 0).I ↔
                z ∈ withBotMap (mkSimplexHom 0 1 (by decide)) '' canonicalPath₀.I
              constructor
              · intro hz
                rcases path_mem_cases z with rfl | rfl | rfl | rfl
                · exact ⟨⊥, Or.inl rfl, rfl⟩
                · exact absurd hz h00
                · exact ⟨WithBot.some ⟨1⟩, Or.inr rfl, rfl⟩
                · exact absurd hz (not_mem_of_lt (e.obj 0) (by decide : (1 : Fin 3) < 2))
              · rintro ⟨a, ha, rfl⟩
                rcases ha with rfl | rfl
                · exact (e.obj 0).left
                · exact (e.obj 0).right
            · ext z
              change z ∈ (e.obj 1).I ↔
                z ∈ withBotMap (mkSimplexHom 0 1 (by decide)) '' canonicalPath₁.I
              constructor
              · intro hz
                rcases path_mem_cases z with rfl | rfl | rfl | rfl
                · exact ⟨⊥, Or.inl rfl, rfl⟩
                · exact ⟨WithBot.some ⟨0⟩, Or.inr (Or.inl rfl), rfl⟩
                · exact ⟨WithBot.some ⟨1⟩, Or.inr (Or.inr rfl), rfl⟩
                · exact absurd hz (not_mem_of_lt (e.obj 1) (by decide : (1 : Fin 3) < 2))
              · rintro ⟨a, ha, rfl⟩
                rcases ha with rfl | rfl | rfl
                · exact (e.obj 1).left
                · exact h01
                · exact (e.obj 1).right
          rw [heq]
          exact g_comp_edge_marked g 0 1 (by decide)
        · have hsub : (e.obj 0).I = (e.obj 1).I := by
            ext z; constructor
            · exact fun hz => path_subset_of_arrow e hz
            · intro hz
              rcases path_mem_cases z with rfl | rfl | rfl | rfl
              · exact (e.obj 0).left
              · exact absurd hz h01
              · exact (e.obj 0).right
              · exact absurd hz (not_mem_of_lt (e.obj 1) (by decide : (1 : Fin 3) < 2))
          rw [edge_degen_of_eq e hsub]
          exact app_degen_marked (g.comp 2 id2 ⟨1⟩) _
    · -- c = 2: 9-case split on membership of v0, v1 in (e.obj 0).I and (e.obj 1).I
      by_cases h00 : v0 ∈ (e.obj 0).I <;> by_cases h10 : v1 ∈ (e.obj 0).I
      · -- (T, T): (D, D) degenerate
        have hsub : (e.obj 0).I = (e.obj 1).I := by
          ext z; constructor
          · exact fun hz => path_subset_of_arrow e hz
          · intro hz
            rcases path_mem_cases z with rfl | rfl | rfl | rfl
            · exact (e.obj 0).left
            · exact h00
            · exact h10
            · exact (e.obj 0).right
        rw [edge_degen_of_eq e hsub]
        exact app_degen_marked (g.comp 2 id2 ⟨2⟩) _
      · -- (T, F): (B, B) degenerate or (B, D) = coneAct (e0Degen, γ02)
        by_cases h11 : v1 ∈ (e.obj 1).I
        · have heq : e = (coneAct 2 ⟨0⟩ ⟨2⟩).app (Opposite.op ⦋1⦌) (e0Degen, γ02) := by
            apply edge_eq_of_obj_eq
            · ext z
              change z ∈ (e.obj 0).I ↔ z ∈ path00.I ∪ (WithBot.some '' path02₀.I)
              constructor
              · intro hz
                rcases path_mem_cases z with rfl | rfl | rfl | rfl
                · exact Or.inl (Or.inl rfl)
                · exact Or.inl (Or.inr rfl)
                · exact absurd hz h10
                · exact Or.inr ⟨⟨2⟩, Or.inr rfl, rfl⟩
              · rintro (h | ⟨u, hu, rfl⟩)
                · rcases h with rfl | rfl
                  · exact (e.obj 0).left
                  · exact h00
                · rcases hu with rfl | rfl
                  · exact h00
                  · exact (e.obj 0).right
            · ext z
              change z ∈ (e.obj 1).I ↔ z ∈ path00.I ∪ (WithBot.some '' path02₁.I)
              constructor
              · intro hz
                rcases path_mem_cases z with rfl | rfl | rfl | rfl
                · exact Or.inl (Or.inl rfl)
                · exact Or.inl (Or.inr rfl)
                · exact Or.inr ⟨⟨1⟩, Or.inr (Or.inl rfl), rfl⟩
                · exact Or.inr ⟨⟨2⟩, Or.inr (Or.inr rfl), rfl⟩
              · rintro (h | ⟨u, hu, rfl⟩)
                · rcases h with rfl | rfl
                  · exact (e.obj 1).left
                  · exact path_subset_of_arrow e h00
                · rcases hu with rfl | rfl | rfl
                  · exact path_subset_of_arrow e h00
                  · exact h11
                  · exact (e.obj 1).right
          rw [heq]
          exact g_comp_act_marked g e0Degen γ02 (app_degen_marked (g.comp 2 id2 ⟨0⟩) _)
        · have hsub : (e.obj 0).I = (e.obj 1).I := by
            ext z; constructor
            · exact fun hz => path_subset_of_arrow e hz
            · intro hz
              rcases path_mem_cases z with rfl | rfl | rfl | rfl
              · exact (e.obj 0).left
              · exact h00
              · exact absurd hz h11
              · exact (e.obj 0).right
          rw [edge_degen_of_eq e hsub]
          exact app_degen_marked (g.comp 2 id2 ⟨2⟩) _
      · -- (F, T): (C, C) degenerate or (C, D) = coneAct (e1, γ12)
        by_cases h01 : v0 ∈ (e.obj 1).I
        · let e1 : (coneHom 2 ⟨1⟩) _⦋1⦌ :=
            (coneHomMap (mkSimplexHom 0 1 (by decide)) ⟨1⟩).app (Opposite.op ⦋1⦌) canonicalEdge
          have heq : e = (coneAct 2 ⟨1⟩ ⟨2⟩).app (Opposite.op ⦋1⦌) (e1, γ12) := by
            apply edge_eq_of_obj_eq
            · ext z
              change z ∈ (e.obj 0).I ↔
                z ∈ (withBotMap (mkSimplexHom 0 1 (by decide)) '' canonicalPath₀.I) ∪
                  (WithBot.some '' path12.I)
              constructor
              · intro hz
                rcases path_mem_cases z with rfl | rfl | rfl | rfl
                · exact Or.inl ⟨⊥, Or.inl rfl, rfl⟩
                · exact absurd hz h00
                · exact Or.inl ⟨WithBot.some ⟨1⟩, Or.inr rfl, rfl⟩
                · exact Or.inr ⟨⟨2⟩, Or.inr rfl, rfl⟩
              · rintro (⟨a, ha, rfl⟩ | ⟨u, hu, rfl⟩)
                · rcases ha with rfl | rfl
                  · exact (e.obj 0).left
                  · exact h10
                · rcases hu with rfl | rfl
                  · exact h10
                  · exact (e.obj 0).right
            · ext z
              change z ∈ (e.obj 1).I ↔
                z ∈ (withBotMap (mkSimplexHom 0 1 (by decide)) '' canonicalPath₁.I) ∪
                  (WithBot.some '' path12.I)
              constructor
              · intro hz
                rcases path_mem_cases z with rfl | rfl | rfl | rfl
                · exact Or.inl ⟨⊥, Or.inl rfl, rfl⟩
                · exact Or.inl ⟨WithBot.some ⟨0⟩, Or.inr (Or.inl rfl), rfl⟩
                · exact Or.inl ⟨WithBot.some ⟨1⟩, Or.inr (Or.inr rfl), rfl⟩
                · exact Or.inr ⟨⟨2⟩, Or.inr rfl, rfl⟩
              · rintro (⟨a, ha, rfl⟩ | ⟨u, hu, rfl⟩)
                · rcases ha with rfl | rfl | rfl
                  · exact (e.obj 1).left
                  · exact h01
                  · exact path_subset_of_arrow e h10
                · rcases hu with rfl | rfl
                  · exact path_subset_of_arrow e h10
                  · exact (e.obj 1).right
          rw [heq]
          exact g_comp_act_marked g e1 γ12 (g_comp_edge_marked g 0 1 (by decide))
        · have hsub : (e.obj 0).I = (e.obj 1).I := by
            ext z; constructor
            · exact fun hz => path_subset_of_arrow e hz
            · intro hz
              rcases path_mem_cases z with rfl | rfl | rfl | rfl
              · exact (e.obj 0).left
              · exact absurd hz h01
              · exact h10
              · exact (e.obj 0).right
          rw [edge_degen_of_eq e hsub]
          exact app_degen_marked (g.comp 2 id2 ⟨2⟩) _
      · -- (F, F): (A, A) degen, (A, B) from e02, (A, C) from e12, (A, D) contradicts he
        by_cases h01 : v0 ∈ (e.obj 1).I <;> by_cases h11 : v1 ∈ (e.obj 1).I
        · exact absurd ⟨rfl, h00, h10, h01, h11⟩ he
        · have heq : e =
              (coneHomMap (mkSimplexHom 0 2 (by decide)) ⟨1⟩).app
                (Opposite.op ⦋1⦌) canonicalEdge := by
            apply edge_eq_of_obj_eq
            · ext z
              change z ∈ (e.obj 0).I ↔
                z ∈ withBotMap (mkSimplexHom 0 2 (by decide)) '' canonicalPath₀.I
              constructor
              · intro hz
                rcases path_mem_cases z with rfl | rfl | rfl | rfl
                · exact ⟨⊥, Or.inl rfl, rfl⟩
                · exact absurd hz h00
                · exact absurd hz h10
                · exact ⟨WithBot.some ⟨1⟩, Or.inr rfl, rfl⟩
              · rintro ⟨a, ha, rfl⟩
                rcases ha with rfl | rfl
                · exact (e.obj 0).left
                · exact (e.obj 0).right
            · ext z
              change z ∈ (e.obj 1).I ↔
                z ∈ withBotMap (mkSimplexHom 0 2 (by decide)) '' canonicalPath₁.I
              constructor
              · intro hz
                rcases path_mem_cases z with rfl | rfl | rfl | rfl
                · exact ⟨⊥, Or.inl rfl, rfl⟩
                · exact ⟨WithBot.some ⟨0⟩, Or.inr (Or.inl rfl), rfl⟩
                · exact absurd hz h11
                · exact ⟨WithBot.some ⟨1⟩, Or.inr (Or.inr rfl), rfl⟩
              · rintro ⟨a, ha, rfl⟩
                rcases ha with rfl | rfl | rfl
                · exact (e.obj 1).left
                · exact h01
                · exact (e.obj 1).right
          rw [heq]
          exact g_comp_edge_marked g 0 2 (by decide)
        · have heq : e =
              (coneHomMap (mkSimplexHom 1 2 (by decide)) ⟨1⟩).app
                (Opposite.op ⦋1⦌) canonicalEdge := by
            apply edge_eq_of_obj_eq
            · ext z
              change z ∈ (e.obj 0).I ↔
                z ∈ withBotMap (mkSimplexHom 1 2 (by decide)) '' canonicalPath₀.I
              constructor
              · intro hz
                rcases path_mem_cases z with rfl | rfl | rfl | rfl
                · exact ⟨⊥, Or.inl rfl, rfl⟩
                · exact absurd hz h00
                · exact absurd hz h10
                · exact ⟨WithBot.some ⟨1⟩, Or.inr rfl, rfl⟩
              · rintro ⟨a, ha, rfl⟩
                rcases ha with rfl | rfl
                · exact (e.obj 0).left
                · exact (e.obj 0).right
            · ext z
              change z ∈ (e.obj 1).I ↔
                z ∈ withBotMap (mkSimplexHom 1 2 (by decide)) '' canonicalPath₁.I
              constructor
              · intro hz
                rcases path_mem_cases z with rfl | rfl | rfl | rfl
                · exact ⟨⊥, Or.inl rfl, rfl⟩
                · exact absurd hz h01
                · exact ⟨WithBot.some ⟨0⟩, Or.inr (Or.inl rfl), rfl⟩
                · exact ⟨WithBot.some ⟨1⟩, Or.inr (Or.inr rfl), rfl⟩
              · rintro ⟨a, ha, rfl⟩
                rcases ha with rfl | rfl | rfl
                · exact (e.obj 1).left
                · exact h11
                · exact (e.obj 1).right
          rw [heq]
          exact g_comp_edge_marked g 1 2 (by decide)
        · have hsub : (e.obj 0).I = (e.obj 1).I := by
            ext z; constructor
            · exact fun hz => path_subset_of_arrow e hz
            · intro hz
              rcases path_mem_cases z with rfl | rfl | rfl | rfl
              · exact (e.obj 0).left
              · exact absurd hz h01
              · exact absurd hz h11
              · exact (e.obj 0).right
          rw [edge_degen_of_eq e hsub]
          exact app_degen_marked (g.comp 2 id2 ⟨2⟩) _
  naturality {c d} := by
    have hact := g.act_compat 2 id2 c.as d.as
    have hmap : (η2.app (Opposite.op ⦋2⦌) id2).map c d = 𝟙 (sHom c d) := by
      ext Δ γ
      refine CategoryTheory.Functor.ext (fun t => ?_) (fun _ _ _ => path_hom_ext _ _)
      apply SimplicialThickening.hom_ext
      intro z
      change z ∈ (SSet.stdSimplex.objEquiv id2).toOrderHom.uliftMap '' (γ.obj t).I ↔
        z ∈ (γ.obj t).I
      have hfun :
          ((SSet.stdSimplex.objEquiv id2).toOrderHom.uliftMap :
            ULift.{0} (Fin 3) → ULift.{0} (Fin 3)) = id := by
        funext a; rfl
      rw [hfun, Set.image_id]
    change coneAct 2 c.as d.as ≫ g.comp 2 id2 d.as =
      (g.comp 2 id2 c.as ⊗ₘ (η2.app (Opposite.op ⦋2⦌) id2).map c d) ≫ F.act at hact
    rw [hmap] at hact
    refine hact.trans ?_
    exact congrArg (· ≫ F.act) (MonoidalCategory.tensorHom_id (g.comp 2 id2 c.as) (sHom c d))

private lemma isStraightening_Δ2 :
    IsStraightening C2 η2 (MarkedSSetOver.sharpSelf (Δ[2] : SSet.{0})) St2 u2 := by
  intro F
  constructor
  · intro τ₁ τ₂ h
    have hinv := congrArg invNatTrans h
    have hleft : ∀ τ : MarkedNatTrans St2 F, invNatTrans (u2.postcomp τ) = τ := by
      intro τ
      apply marked_natTrans_ext
      intro c
      change coneHomMap (SSet.stdSimplex.objEquiv id2) c.as ≫ τ.app c = τ.app c
      have hid : coneHomMap (SSet.stdSimplex.objEquiv id2) c.as = 𝟙 (coneHom 2 c.as) := by
        exact coneHomMap_id 2 c.as
      rw [hid]
      exact Category.id_comp (τ.app c)
    rw [hleft τ₁, hleft τ₂] at hinv
    exact hinv
  · intro g
    refine ⟨invNatTrans g, ?_⟩
    apply unPlusHom_ext
    intro n σ i
    ext k x
    let f : ⦋n⦌ ⟶ ⦋2⦌ := SSet.stdSimplex.objEquiv σ
    have hmap : (MarkedSSetOver.sharpSelf (Δ[2] : SSet.{0})).base.map f.op id2 = σ := by
      apply SSet.stdSimplex.objEquiv.injective
      change SSet.stdSimplex.objEquiv ((Δ[2] : SSet.{0}).map f.op id2) = _
      rw [objEquiv_map]
      unfold id2
      rw [Equiv.apply_symm_apply, Category.comp_id]
    have hnat := g.naturality f id2 i k x
    rw [hmap] at hnat
    exact (eq_of_heq hnat).symm

/-! ### Part 5: The diagonal edge is unmarked in `St2.obj ⟨⟨2⟩⟩`, disproving `main` -/

private def pathA : SimplicialThickening.Path (⊥ : ConePoset 2) v2 where
  I := {⊥, v2}
  left := Or.inl rfl
  right := Or.inr rfl
  left_le _ _ := bot_le
  le_right _ h := Or.elim h (fun h1 => h1.symm ▸ bot_le) (fun h2 => h2.symm ▸ le_rfl)

private def pathD : SimplicialThickening.Path (⊥ : ConePoset 2) v2 where
  I := {⊥, v0, v1, v2}
  left := Or.inl rfl
  right := Or.inr (Or.inr (Or.inr rfl))
  left_le _ _ := bot_le
  le_right _ h := by
    rcases h with rfl | rfl | rfl | rfl
    · exact bot_le
    · exact WithBot.coe_le_coe.mpr (Fin.zero_le 2)
    · exact WithBot.coe_le_coe.mpr (by change (1 : Fin 3) ≤ 2; decide)
    · exact le_rfl

private def diagEdge : (coneHom 2 ⟨2⟩) _⦋1⦌ :=
  ComposableArrows.mk₁
    (⟨⟨⟨fun _ h => Or.elim h Or.inl (fun h2 => Or.inr (Or.inr (Or.inr h2)))⟩⟩⟩ :
      (pathA : coneVert 2 ⟶ coneObj ⟨2⟩) ⟶ pathD)

private lemma not_isSharp_St2 : ¬ (St2.obj (⟨⟨2⟩⟩ : C2)).IsSharp := by
  intro hsharp
  have hm := hsharp diagEdge
  apply hm
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · change v0 ∉ pathA.I
    simp [pathA, v0, v2]
  · change v1 ∉ pathA.I
    simp [pathA, v1, v2]
  · change v0 ∈ pathD.I
    exact Or.inr (Or.inl rfl)
  · change v1 ∈ pathD.I
    exact Or.inr (Or.inr (Or.inl rfl))

end MO333754Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333754.main) := by
  intro h
  exact MO333754Disproof.not_isSharp_St2
    (@h (SSet.stdSimplex.obj (SimplexCategory.mk 2)) MO333754Disproof.quasicategory_Δ2
      MO333754Disproof.C2 _ _ MO333754Disproof.η2 MO333754Disproof.isRigidification_Δ2
      MO333754Disproof.St2 MO333754Disproof.u2 MO333754Disproof.isStraightening_Δ2 ⟨⟨2⟩⟩)
