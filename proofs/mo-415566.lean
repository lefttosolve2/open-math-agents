import OMAStatements.S_mo_415566

open CategoryTheory Opposite
open CategoryTheory.Limits hiding pullback
open OMA.S_mo_415566

noncomputable section

private def siteUnit (k : ℤ) : 𝟭 Cell ≅ shiftSite k ⋙ shiftSite (-k) :=
  NatIso.ofComponents (fun c => eqToIso (by cases c <;> simp [shiftSite, move])) (by
    intros
    apply Subsingleton.elim)

private def siteEquiv (k : ℤ) : Cell ≌ Cell where
  functor := shiftSite k
  inverse := shiftSite (-k)
  unitIso := siteUnit k
  counitIso := (by simpa only [neg_neg] using (siteUnit (-k)).symm)

private lemma shiftEquivalence : (pullback 3).IsEquivalence := by
  let : (shiftSite 3).IsEquivalence := (siteEquiv 3).isEquivalence_functor
  unfold pullback
  infer_instance

private def terminalPresheaf : Presheaves := (Functor.const _).obj (PUnit : Type)
private def initialPresheaf : Presheaves := (Functor.const _).obj (PEmpty : Type)

private def typeTerminal : IsTerminal (PUnit : Type) := by
  letI (X : Type) : Unique (X ⟶ (PUnit : Type)) :=
    ⟨⟨TypeCat.ofHom (fun _ => PUnit.unit)⟩, fun _ => by ext⟩
  exact IsTerminal.ofUnique _

private def typeInitial : IsInitial (PEmpty : Type) := by
  letI (X : Type) : Unique ((PEmpty : Type) ⟶ X) :=
    ⟨⟨TypeCat.ofHom PEmpty.elim⟩, fun _ => by ext t; exact t.elim⟩
  exact IsInitial.ofUnique _

private def terminalWitness : IsTerminal terminalPresheaf :=
  Functor.isTerminalConst _ typeTerminal

private def initialWitness : IsInitial initialPresheaf :=
  Functor.isInitialConst _ typeInitial

private def yonedaTermCocone : Cocone (yoneda : Cell ⥤ Presheaves) where
  pt := terminalPresheaf
  ι := { app := fun _ => terminalWitness.from _, naturality := fun _ _ _ =>
    terminalWitness.hom_ext _ _ }

private def yonedaTermColimit : IsColimit yonedaTermCocone where
  desc s :=
    { app := fun x => TypeCat.ofHom fun _ => s.ι.app x.unop |>.app x |>.hom (𝟙 x.unop)
      naturality := by
        intro x y f
        ext u
        have h₁ := ConcreteCategory.congr_hom ((s.ι.app x.unop).naturality f) (𝟙 x.unop)
        have h₂ := congrArg (fun g : yoneda.obj y.unop ⟶ s.pt => g.app y (𝟙 y.unop))
          (s.w f.unop)
        change (s.ι.app y.unop).app y (𝟙 y.unop) =
          s.pt.map f ((s.ι.app x.unop).app x (𝟙 x.unop))
        exact (h₁.symm.trans (by simpa [yoneda] using h₂)).symm }
  fac s c := by
    ext x f
    have hh := congrArg (fun g : yoneda.obj x.unop ⟶ s.pt => g.app x (𝟙 x.unop)) (s.w f)
    simpa [yoneda] using hh.symm
  uniq s m hm := by
    ext x u
    cases u
    have hh := congrArg (fun g : yoneda.obj x.unop ⟶ s.pt => g.app x (𝟙 x.unop))
      (hm x.unop)
    change m.app x PUnit.unit = (s.ι.app x.unop).app x (𝟙 x.unop)
    change m.app x (((yonedaTermCocone.ι.app x.unop).app x) (𝟙 x.unop)) = _ at hh
    exact hh

private lemma disjoint_support (c x : Cell) (h₁ : x ≤ c) (h₂ : move 3 x ≤ c) : False := by
  cases c <;> cases x <;> change incidence _ _ at h₁ h₂
  all_goals simp only [move, incidence] at h₁ h₂
  all_goals omega

private def productToEmpty (c : Cell) :
    (yoneda.obj c ⨯ (pullback 3).obj (yoneda.obj c)) ⟶ initialPresheaf where
  app x := TypeCat.ofHom fun t =>
    let f := (prod.fst (X := yoneda.obj c) (Y := (pullback 3).obj (yoneda.obj c))).app x t
    let g := (prod.snd (X := yoneda.obj c) (Y := (pullback 3).obj (yoneda.obj c))).app x t
    (disjoint_support c x.unop (leOfHom f) (leOfHom g)).elim
  naturality := by
    intro x y f
    ext t
    change (_ : PEmpty) = _
    apply Subsingleton.elim

private lemma geometricPoint :
    ∃ P : Presheaves ⥤ Type, P.IsLeftAdjoint ∧ PreservesFiniteLimits P :=
  ⟨(evaluation Cellᵒᵖ (Type)).obj (op (Cell.vertex 0)), inferInstance, inferInstance⟩

private lemma no_fixed_point (P : Presheaves ⥤ Type) (hP : P.IsLeftAdjoint)
    (hL : PreservesFiniteLimits P) : IsEmpty (P ≅ pullback 3 ⋙ P) := by
  let := hP
  let := hL
  refine ⟨fun α => ?_⟩
  let pt : P.obj terminalPresheaf :=
    (IsTerminal.isTerminalObj P _ terminalWitness).from (PUnit : Type) PUnit.unit
  have hc := isColimitOfPreserves P yonedaTermColimit
  obtain ⟨c, w, _⟩ := Types.jointly_surjective_of_isColimit hc pt
  let y := yoneda.obj c
  let y' := (pullback 3).obj y
  let w' : P.obj y' := α.hom.app y w
  let b : P.obj (y ⨯ y') :=
    (PreservesLimitPair.iso P y y').inv
      (prod.lift (TypeCat.ofHom fun _ : PUnit => w) (TypeCat.ofHom fun _ : PUnit => w') PUnit.unit)
  exact (IsInitial.isInitialObj P _ initialWitness).to (PEmpty : Type)
    (P.map (productToEmpty c) b) |>.elim

private lemma low_left (i : ℤ) : Cell.vertex i ≤ Cell.edge i := Or.inl rfl
private lemma low_right (i : ℤ) : Cell.vertex (i+1) ≤ Cell.edge i := Or.inr rfl

private lemma evalOne_bijective (F : QPresheaves) : Function.Bijective (evalOne F) := by
  constructor
  · intro f g he
    apply NatTrans.ext
    funext x
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    change ℚ at q
    let fₓ : ℚ →ₗ[ℚ] F.obj x := (f.app x).hom
    let gₓ : ℚ →ₗ[ℚ] F.obj x := (g.app x).hom
    have h₁ : fₓ 1 = gₓ 1 := congrArg (fun s : GlobalSections F => s.val x) he
    change fₓ q = gₓ q
    calc
      fₓ q = q • fₓ 1 := by simpa using fₓ.map_smul q (1 : ℚ)
      _ = q • gₓ 1 := by rw [h₁]
      _ = gₓ q := by simpa using (gₓ.map_smul q (1 : ℚ)).symm
  · intro s
    let f : rationalUnit ⟶ F :=
      { app := fun x => ModuleCat.ofHom ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (s.val x))
        naturality := by
          intro x y u
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro q
          change ℚ at q
          change q • s.val y = F.map u (q • s.val x)
          rw [map_smul, s.property u] }
    refine ⟨f, Subtype.ext ?_⟩
    funext x
    change (1 : ℚ) • s.val x = s.val x
    exact one_smul _ _

private lemma const_app (f : rationalUnit ⟶ rationalUnit) {x y : Cell} (hxy : x ≤ y) (q : ℚ) :
    f.app (op x) q = f.app (op y) q := by
  have h := ConcreteCategory.congr_hom (f.naturality (homOfLE hxy).op) q
  simpa only [rationalUnit, Functor.const_obj_obj, Functor.const_obj_map,
    Category.id_comp, Category.comp_id] using h

private lemma const_value (f : rationalUnit ⟶ rationalUnit) (c : Cell) (q : ℚ) :
    f.app (op c) q = f.app (op (Cell.vertex 0)) q := by
  let v (i : ℤ) := f.app (op (Cell.vertex i)) q
  have hv : Function.Periodic v 1 := fun i =>
    (const_app f (low_right i) q).trans (const_app f (low_left i) q).symm
  have h₀ (i : ℤ) : v i = v 0 := by
    have hi := (hv.int_mul i) 0
    change v (0 + i * 1) = v 0 at hi
    rwa [zero_add, mul_one] at hi
  cases c with
  | vertex i => exact h₀ i
  | edge i => exact (const_app f (low_left i) q).symm.trans (h₀ i)

private lemma scalar_bij : Function.Bijective scalarMap := by
  constructor
  · intro a b h
    have hh := ConcreteCategory.congr_hom (congrArg (fun f : rationalUnit ⟶ rationalUnit =>
      f.app (op (Cell.vertex 0))) h) (1 : ℚ)
    simpa [scalarMap, rationalUnit, LinearMap.smul_apply, smul_eq_mul] using hh
  · intro f
    refine ⟨f.app (op (Cell.vertex 0)) (1 : ℚ), ?_⟩
    apply NatTrans.ext
    funext c
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    change ℚ at q
    let g : ℚ →ₗ[ℚ] ℚ := (f.app (op (Cell.vertex 0))).hom
    change g 1 * q = f.app c q
    rw [← op_unop c, const_value f c.unop q, mul_comm]
    exact (by simpa using (g.map_smul q (1 : ℚ)).symm)

private def scalarLinear : ℚ →ₗ[ℚ] (rationalUnit ⟶ rationalUnit) where
  toFun := scalarMap
  map_add' a b := by
    apply NatTrans.ext
    funext x
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    change ℚ at q
    change (a + b) * q = a * q + b * q
    exact add_mul _ _ _
  map_smul' a b := by
    apply NatTrans.ext
    funext x
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    change ℚ at q
    change (a * b) * q = a * (b * q)
    exact mul_assoc _ _ _

private lemma const_shift (f : rationalUnit ⟶ rationalUnit) : (shiftRational 3).map f = f := by
  apply NatTrans.ext
  funext x
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  change f.app (op (move 3 x.unop)) q = f.app x q
  exact (const_value f (move 3 x.unop) q).trans (const_value f x.unop q).symm

private abbrev Below {ι : Type} (tag : ι → Cell) (x : Cellᵒᵖ) :=
  {i : ι // tag i ≤ x.unop}

private def cofree {ι : Type} (tag : ι → Cell) (M : ι → ModuleCat.{0} ℚ) : QPresheaves where
  obj x := ModuleCat.of ℚ ((i : Below tag x) → M i.val)
  map {x y} f := ModuleCat.ofHom
    { toFun := fun a i => a ⟨i.val, le_trans i.property (leOfHom f.unop)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_id := by intros; rfl
  map_comp := by intros; rfl

private def intoCofree {ι : Type} (tag : ι → Cell) (M : ι → ModuleCat.{0} ℚ)
    (F : QPresheaves) (h : ∀ i, F.obj (op (tag i)) ⟶ M i) : F ⟶ cofree tag M where
  app x := ModuleCat.ofHom
    { toFun := fun a i => h i.val (F.map (homOfLE i.property).op a)
      map_add' := by
        intro a b
        funext i
        simp only [Pi.add_apply, map_add]
      map_smul' := by
        intro r a
        funext i
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply] }
  naturality := by
    intro x y f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    funext i
    change h i.val (F.map (homOfLE i.property).op (F.map f a)) =
      h i.val (F.map (homOfLE (le_trans i.property (leOfHom f.unop))).op a)
    have hc : f ≫ (homOfLE i.property).op =
        (homOfLE (le_trans i.property (leOfHom f.unop))).op := Subsingleton.elim _ _
    have hm := F.map_comp f (homOfLE i.property).op
    rw [hc] at hm
    exact congrArg (fun g : F.obj x ⟶ F.obj (op (tag i.val)) => h i.val (g a)) hm.symm

private def cofreeEvaluate {ι : Type} {tag : ι → Cell} {M : ι → ModuleCat.{0} ℚ}
    (i : ι) : (cofree tag M).obj (op (tag i)) ⟶ M i :=
  ModuleCat.ofHom
    { toFun := fun a => a ⟨i, le_rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private lemma cof_reconstruct {ι : Type} {tag : ι → Cell} {M : ι → ModuleCat.{0} ℚ}
    (F : QPresheaves) (g : F ⟶ cofree tag M) :
    intoCofree tag M F (fun i => g.app (op (tag i)) ≫ cofreeEvaluate i) = g := by
  apply NatTrans.ext
  funext x
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  funext i
  have hh := ConcreteCategory.congr_hom (g.naturality (homOfLE i.property).op) a
  exact congrFun hh ⟨i.val, le_rfl⟩

private lemma cofree_injective {ι : Type} (tag : ι → Cell) (M : ι → ModuleCat.{0} ℚ) :
    Injective (cofree tag M) := by
  constructor
  intro A B g f hf
  have hm (i : ι) : Mono (f.app (op (tag i))) := (NatTrans.mono_iff_mono_app f).mp hf _
  have hsplit (i : ι) : ∃ k : B.obj (op (tag i)) ⟶ A.obj (op (tag i)),
      f.app (op (tag i)) ≫ k = 𝟙 _ := by
    obtain ⟨k, hk⟩ := (f.app (op (tag i))).hom.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective _).mp (hm i)))
    exact ⟨ModuleCat.ofHom k, ModuleCat.hom_ext hk⟩
  choose k hk using hsplit
  refine ⟨intoCofree tag M B (fun i => k i ≫ g.app _ ≫ cofreeEvaluate i), ?_⟩
  apply NatTrans.ext
  funext x
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  funext i
  have h₁ := ConcreteCategory.congr_hom (f.naturality (homOfLE i.property).op) a
  have h₂ := ConcreteCategory.congr_hom (hk i.val) (A.map (homOfLE i.property).op a)
  have h₃ := ConcreteCategory.congr_hom (g.naturality (homOfLE i.property).op) a
  change (g.app (op (tag i.val)) (k i.val (B.map (homOfLE i.property).op (f.app x a)))) ⟨i.val, le_rfl⟩ =
    g.app x a i
  change f.app (op (tag i.val)) (A.map (homOfLE i.property).op a) =
    B.map (homOfLE i.property).op (f.app x a) at h₁
  rw [← h₁]
  change k i.val (f.app (op (tag i.val)) (A.map (homOfLE i.property).op a)) = _ at h₂
  rw [h₂]
  exact congrFun h₃ ⟨i.val, le_rfl⟩

private lemma presheaf_enoughInjectives : EnoughInjectives QPresheaves := by
  constructor
  intro F
  let M (i : Cell) := F.obj (op i)
  let u := intoCofree id M F (fun i => 𝟙 _)
  have hmono : Mono u := (NatTrans.mono_iff_mono_app u).mpr fun x =>
    (ModuleCat.mono_iff_injective _).mpr fun a b hab => by
      have hh := congrFun hab ⟨x.unop, le_rfl⟩
      change F.map (homOfLE (le_rfl : x.unop ≤ x.unop)).op a =
        F.map (homOfLE (le_rfl : x.unop ≤ x.unop)).op b at hh
      simpa using hh
  exact ⟨⟨cofree id M, cofree_injective id M, u, hmono⟩⟩

private abbrev coefficients (_ : ℤ) := ModuleCat.of ℚ ℚ
private abbrev I₀ := cofree Cell.vertex coefficients
private abbrev I₁ := cofree Cell.edge coefficients

private def augment : rationalUnit ⟶ I₀ :=
  intoCofree Cell.vertex coefficients rationalUnit (fun _ => 𝟙 _)

private def endpointL {x : Cellᵒᵖ} (i : Below Cell.edge x) : Below Cell.vertex x :=
  ⟨i.val, (low_left i.val).trans i.property⟩

private def endpointR {x : Cellᵒᵖ} (i : Below Cell.edge x) : Below Cell.vertex x :=
  ⟨i.val + 1, (low_right i.val).trans i.property⟩

private def difference : I₀ ⟶ I₁ where
  app x := ModuleCat.ofHom
    { toFun := fun a i => a (endpointR i) - a (endpointL i)
      map_add' := by
        intro a b
        funext i
        change (a (endpointR i) : ℚ) + b (endpointR i) - (a (endpointL i) + b (endpointL i)) =
          a (endpointR i) - a (endpointL i) + (b (endpointR i) - b (endpointL i))
        ring
      map_smul' := by
        intro a b
        funext i
        change a * (b (endpointR i) : ℚ) - a * b (endpointL i) =
          a * (b (endpointR i) - b (endpointL i))
        ring }
  naturality := by intros; rfl

private abbrev resolution : ShortComplex QPresheaves :=
  ShortComplex.mk augment difference (by
    apply NatTrans.ext
    funext x
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    funext i
    change (q : ℚ) - q = 0
    exact sub_self q)

private def chosenVertex : (c : Cell) → Below Cell.vertex (op c)
  | .vertex i => ⟨i, le_rfl⟩
  | .edge i => ⟨i, low_left i⟩

private lemma augment_mono : Mono augment := (NatTrans.mono_iff_mono_app _).mpr fun x => by
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  exact congrFun h (chosenVertex x.unop)

private lemma difference_epi : Epi difference := (NatTrans.epi_iff_epi_app _).mpr fun x => by
  apply (ModuleCat.epi_iff_surjective _).mpr
  rw [← op_unop x]
  cases c : x.unop with
  | vertex j =>
      intro b
      refine ⟨0, ?_⟩
      funext i
      exact False.elim i.property
  | edge j =>
      intro b
      refine ⟨fun i => if i.val = j+1 then b ⟨j, le_rfl⟩ else 0, ?_⟩
      funext i
      have h : i = ⟨j, le_rfl⟩ := Subtype.ext i.property
      subst i
      change (if j+1 = j+1 then (b ⟨j, le_rfl⟩ : ℚ) else 0) -
        (if j = j+1 then (b ⟨j, le_rfl⟩ : ℚ) else 0) = b ⟨j, le_rfl⟩
      simp [show j ≠ j+1 by omega]

private lemma pointwise_kernel (c : Cell) (v : (I₀.obj (op c)))
    (hv : difference.app (op c) v = 0) :
    ∃ q : ℚ, augment.app (op c) q = v := by
  refine ⟨v (chosenVertex c), ?_⟩
  funext i
  change v (chosenVertex c) = v i
  cases c with
  | vertex j =>
      exact congrArg v (Subtype.ext i.property.symm)
  | edge j =>
      rcases (show i.val = j ∨ i.val = j+1 from i.property) with hi | hi
      · exact congrArg v (Subtype.ext hi.symm)
      · have hh := congrFun hv ⟨j, le_rfl⟩
        change (v ⟨j+1, low_right j⟩ : ℚ) - v ⟨j, low_left j⟩ = 0 at hh
        exact (sub_eq_zero.mp hh).symm.trans (congrArg v (Subtype.ext hi.symm))

private lemma resolution_exact : resolution.ShortExact where
  mono_f := augment_mono
  epi_g := difference_epi
  exact := by
    apply (ShortComplex.exact_iff_isZero_homology _).mpr
    apply (IsZero.iff_id_eq_zero _).mpr
    apply NatTrans.ext
    funext x
    let E := (evaluation Cellᵒᵖ (ModuleCat.{0} ℚ)).obj x
    have hp : (resolution.map E).Exact := by
      apply (ShortComplex.moduleCat_exact_iff _).mpr
      intro v hv
      exact pointwise_kernel x.unop v hv
    have hz := (ShortComplex.exact_iff_isZero_homology _).mp hp
    have he : IsZero (E.obj resolution.homology) := hz.of_iso (resolution.mapHomologyIso E).symm
    exact he.eq_of_src _ _

private def integrate (b : ℤ → ℚ) : ℤ → ℚ
  | .ofNat n => ∑ j ∈ Finset.range n, b (j : ℤ)
  | .negSucc n => -(∑ j ∈ Finset.range (n+1), b (-(j : ℤ)-1))

private lemma integrate_step (b : ℤ → ℚ) (i : ℤ) : integrate b (i+1) - integrate b i = b i := by
  cases i with
  | ofNat n =>
      change (∑ j ∈ Finset.range (n+1), b (j : ℤ)) - ∑ j ∈ Finset.range n, b (j : ℤ) = b (n : ℤ)
      rw [Finset.sum_range_succ, add_sub_cancel_left]
  | negSucc n =>
      cases n with
      | zero => simp [integrate, Int.negSucc_eq]
      | succ n =>
          change -(∑ j ∈ Finset.range (n+1), b (-(j : ℤ)-1)) -
            (-(∑ j ∈ Finset.range (n+1+1), b (-(j : ℤ)-1))) = b (Int.negSucc (n+1))
          rw [Finset.sum_range_succ (fun j : ℕ => b (-(j : ℤ)-1)) (n+1), Int.negSucc_eq]
          rw [sub_neg_eq_add, neg_add_cancel_left]
          congr 1

private lemma difference_surj_sections (f : rationalUnit ⟶ I₁) :
    ∃ g : rationalUnit ⟶ I₀, g ≫ difference = f := by
  let F (i : ℤ) : ℚ →ₗ[ℚ] ℚ := (f.app (op (Cell.edge i)) ≫ cofreeEvaluate i).hom
  let b (i : ℤ) : ℚ := F i 1
  let g : rationalUnit ⟶ I₀ := intoCofree Cell.vertex coefficients rationalUnit
    (fun i => ModuleCat.ofHom (integrate b i • LinearMap.id))
  refine ⟨g, ?_⟩
  refine Eq.trans ?_ (cof_reconstruct rationalUnit f)
  apply NatTrans.ext
  funext x
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  funext i
  change ℚ at q
  change integrate b (i.val + 1) * q - integrate b i.val * q = F i.val q
  rw [← sub_mul, integrate_step, mul_comm, ← smul_eq_mul]
  simpa [b] using ((F i.val).map_smul q (1 : ℚ)).symm

private lemma positive_cohomology [HasExt.{0} QPresheaves] (n : ℕ) :
    Subsingleton (Abelian.Ext.{0} rationalUnit rationalUnit (n+1)) := by
  let : Injective I₀ := cofree_injective Cell.vertex coefficients
  let : Injective I₁ := cofree_injective Cell.edge coefficients
  have hz (e : Abelian.Ext.{0} rationalUnit rationalUnit (n+1)) : e = 0 := by
    open Abelian.Ext in
    have hf : e.comp (mk₀ resolution.f) (Nat.add_zero _) = 0 :=
      eq_zero_of_injective (I := I₀) _
    obtain ⟨y, hy⟩ := covariant_sequence_exact₁ rationalUnit resolution_exact e hf (n₀ := n) rfl
    rw [← hy]
    cases n with
    | zero =>
        let f := homEquiv₀ y
        have hy₀ : y = mk₀ f := homEquiv₀.symm_apply_apply y |>.symm
        obtain ⟨g, hg⟩ := difference_surj_sections f
        have h : (mk₀ g).comp (mk₀ resolution.g) (rfl : 0+0=0) = y := by
          rw [mk₀_comp_mk₀]
          exact congrArg mk₀ hg |>.trans hy₀.symm
        rw [← h, comp_assoc _ _ _ rfl rfl rfl, resolution_exact.comp_extClass, Abelian.Ext.comp_zero]
    | succ n =>
        have h : y = 0 := eq_zero_of_injective (I := I₁) y
        rw [h, Abelian.Ext.zero_comp]
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_415566.main := by
  let : (pullback 3).IsEquivalence := shiftEquivalence
  refine ⟨shiftEquivalence, inferInstance, inferInstance, rfl,
    geometricPoint, no_fixed_point, evalOne_bijective, ?_, ?_, ?_⟩
  · intros
    rfl
  · let e := LinearEquiv.ofBijective scalarLinear scalar_bij
    refine ⟨e, fun _ => rfl, LinearMap.id, ?_, rfl, by simp⟩
    intro a
    simp only [const_shift, e.symm_apply_apply, LinearMap.id_apply]
  · let : EnoughInjectives QPresheaves := presheaf_enoughInjectives
    let : HasExt.{0} QPresheaves := hasExt_of_enoughInjectives QPresheaves
    exact ⟨inferInstance, positive_cohomology⟩
