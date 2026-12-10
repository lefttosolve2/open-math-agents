import OMAStatements.S_mo_471585


open CategoryTheory CategoryTheory.Limits ModuleCat OMA.S_mo_471585
open scoped TensorProduct ChangeOfRings

universe u

noncomputable section

private theorem qD {R : Type u} [CommRing R] [IsNoetherianRing R]
    (J : Ideal R) (k : ℕ) (M : ModuleCat.{u} R) [Module.Finite R M]
    (h : (J ^ k • ⊤ : Submodule R M) = ⊥) :
    IsIso ((ModuleCat.extendRestrictScalarsAdj (algebraMap R (AdicCompletion J R))).unit.app M) := by
  letI : IsAdicComplete J M := {
    haus' x hx := by simpa [h, SModEq.bot] using hx k
    prec' f hf := by
      refine ⟨f k, fun n => ?_⟩
      rcases le_total n k with hn | hn
      · exact hf hn
      · have he : f k = f n := by simpa [h, SModEq.bot] using hf hn
        rw [he] }
  rw [ConcreteCategory.isIso_iff_bijective]
  have hc := AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian J M
  have hu := AdicCompletion.of_bijective J M
  have hcomp :
      (AdicCompletion.ofTensorProduct J M) ∘
        ((ModuleCat.extendRestrictScalarsAdj (algebraMap R (AdicCompletion J R))).unit.app M) =
      AdicCompletion.of J M := by
    funext x
    change AdicCompletion.ofTensorProduct J M ((1 : AdicCompletion J R) ⊗ₜ[R] x) =
      AdicCompletion.of J M x
    simp
  exact (Function.Bijective.of_comp_iff' hc _).mp (hcomp ▸ hu)

private theorem qu {R : Type u} [CommRing R] [IsNoetherianRing R]
    (J : Ideal R) (k : ℕ) (C : CochainComplex (ModuleCat.{u} R) ℕ)
    (hfin : ∀ n, Module.Finite R (C.homology n))
    (h : ∀ n, (J ^ k • ⊤ : Submodule R (C.homology n)) = ⊥) :
    QuasiIso ((NatTrans.mapHomologicalComplex
      (ModuleCat.extendRestrictScalarsAdj (algebraMap R (AdicCompletion J R))).unit
      (ComplexShape.up ℕ)).app C) := by
  let g := algebraMap R (AdicCompletion J R)
  let F := ModuleCat.extendScalars.{u,u,u} g
  let G := ModuleCat.restrictScalars.{u,u,u} g
  have hg : g.Flat := by
    rw [RingHom.flat_algebraMap_iff]
    infer_instance
  letI : PreservesFiniteLimits F := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hg
  letI : G.PreservesHomology :=
    inferInstance
  letI : F.PreservesHomology :=
    inferInstance
  let η := (ModuleCat.extendRestrictScalarsAdj g).unit
  constructor
  intro n
  let S := C.sc n
  letI : Module.Finite R S.homology := hfin n
  have he : IsIso (η.app S.homology) := qD J k _ (h n)
  have eq := CategoryTheory.NatTrans.app_homology η S
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso (ShortComplex.homologyMap (S.mapNatTrans η))
  rw [← isIso_comp_left_iff (S.mapHomologyIso (𝟭 (ModuleCat.{u} R))).inv,
    ← isIso_comp_right_iff _ (S.mapHomologyIso (F ⋙ G)).hom, Category.assoc, ← eq]
  exact he

section FiniteResolution

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

private def qE (M : ModuleCat.{u} R) (h : Module.Finite R M) :
    Σ n : ℕ, { f : ModuleCat.of R (Fin n → R) ⟶ M // Epi f } := by
  classical
  let e := Module.Finite.exists_fin' R M
  exact ⟨e.choose, ⟨ModuleCat.ofHom e.choose_spec.choose,
    (ModuleCat.epi_iff_surjective _).mpr e.choose_spec.choose_spec⟩⟩

private abbrev qA (M : ModuleCat.{u} R) (h : Module.Finite R M) (n : ℕ) :
    { N : ModuleCat.{u} R // Module.Finite R N } :=
  Nat.rec ⟨M, h⟩ (fun _ N =>
    let p := (qE N.1 N.2).2.1
    ⟨kernel p, Module.Finite.of_surjective (kernelIsoKer p).inv.hom
      ((ModuleCat.epi_iff_surjective _).mp inferInstance)⟩) n

private abbrev q1 (M : ModuleCat.{u} R) (h : Module.Finite R M) (n : ℕ) :=
  qE (qA M h n).1 (qA M h n).2

private abbrev qy (M : ModuleCat.{u} R) (h : Module.Finite R M) (n : ℕ) :=
  (q1 M h (n + 1)).2.1 ≫ kernel.ι (q1 M h n).2.1

private abbrev q6 (M : ModuleCat.{u} R) (h : Module.Finite R M) :
    ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R (Fin (q1 M h n).1 → R))
    (qy M h) (fun n => by
        unfold qy
        rw [Category.assoc, ← Category.assoc (kernel.ι _)]
        erw [kernel.condition (q1 M h (n + 1)).2.1]
        simp)

private theorem q8 (M : ModuleCat.{u} R) (h : Module.Finite R M) (n : ℕ) :
    (q6 M h).d (n + 1) n =
      (q1 M h (n + 1)).2.1 ≫ kernel.ι (q1 M h n).2.1 :=
  ChainComplex.of_d (fun m => ModuleCat.of R (Fin (q1 M h m).1 → R))
    (qy M h) n

private theorem qh (M : ModuleCat.{u} R) (h : Module.Finite R M) (n : ℕ) :
    (ShortComplex.mk ((q6 M h).d (n + 1) n)
      (q1 M h n).2.1 (by rw [q8, Category.assoc, kernel.condition, comp_zero])).Exact := by
  let p := (q1 M h n).2.1
  let q := (q1 M h (n + 1)).2.1
  letI : Epi q := (q1 M h (n + 1)).2.2
  let α : ShortComplex.mk (q ≫ kernel.ι p) p (by simp) ⟶
      ShortComplex.mk (kernel.ι p) p (by simp) :=
    { τ₁ := q, τ₂ := 𝟙 _, τ₃ := 𝟙 _ }
  have e : ShortComplex.mk ((q6 M h).d (n + 1) n) p
      (by rw [q8, Category.assoc, kernel.condition, comp_zero]) ≅
      ShortComplex.mk (q ≫ kernel.ι p) p (by simp) :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by change 𝟙 _ ≫ (q ≫ kernel.ι p) = (q6 M h).d (n + 1) n ≫ 𝟙 _
          rw [Category.id_comp, Category.comp_id, q8]) (by simp)
  apply (ShortComplex.exact_iff_of_iso e).2
  rw [ShortComplex.exact_iff_of_epi_of_isIso_of_mono α]
  exact ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p)

private def qg (M : ModuleCat.{u} R) (h : Module.Finite R M) :
    ProjectiveResolution M where
  complex := q6 M h
  projective n := by
    change Projective (ModuleCat.of R (Fin (q1 M h n).1 → R))
    infer_instance
  π := (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨(q1 M h 0).2.1, by rw [q8, Category.assoc, kernel.condition, comp_zero]⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · let p := (q1 M h 0).2.1
        letI : Epi p := (q1 M h 0).2.2
        refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2
          ⟨qh M h 0, inferInstance⟩
        refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
        · exact (Category.id_comp _).trans (Category.comp_id _).symm
        · rfl
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
        let p := (q1 M h n).2.1
        let q := (q1 M h (n + 1)).2.1
        letI : Mono (kernel.ι p) := inferInstance
        let α : ShortComplex.mk ((q6 M h).d (n + 2) (n + 1)) q
            (by rw [q8, Category.assoc, kernel.condition, comp_zero]) ⟶
            (q6 M h).sc' (n + 2) (n + 1) n :=
          { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := kernel.ι p
            comm₁₂ := (Category.id_comp _).trans (Category.comp_id _).symm
            comm₂₃ := by
              change 𝟙 _ ≫ (q6 M h).d (n + 1) n = q ≫ kernel.ι p
              rw [Category.id_comp, q8] }
        letI : Epi α.τ₁ := by change Epi (𝟙 _); infer_instance
        letI : IsIso α.τ₂ := by change IsIso (𝟙 _); infer_instance
        letI : Mono α.τ₃ := by change Mono (kernel.ι p); infer_instance
        exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono α).mp
          (qh M h (n + 1))
      · apply ChainComplex.exactAt_succ_single_obj⟩

private theorem qt (M : ModuleCat.{u} R) (h : Module.Finite R M) (n : ℕ) :
    Module.Free R ((qg M h).complex.X n) := by
  change Module.Free R (Fin (q1 M h n).1 → R)
  infer_instance

private theorem qn (M : ModuleCat.{u} R) (h : Module.Finite R M) (n : ℕ) :
    Module.Finite R ((qg M h).complex.X n) := by
  change Module.Finite R (Fin (q1 M h n).1 → R)
  infer_instance

end FiniteResolution

variable {R S : Type u} [CommRing R] [CommRing S]

private abbrev dual {T : Type u} [CommRing T]
    (K : ChainComplex (ModuleCat.{u} T) ℕ) :=
  K.linearYonedaObj T (ModuleCat.of T T)

private def q7 {T D : Type*} [CommRing T] [Category D] [Abelian D] [Linear T D]
    {K L : ChainComplex D ℕ} (Y : D) (f : K ⟶ L) :
    L.linearYonedaObj T Y ⟶ K.linearYonedaObj T Y :=
  (HomologicalComplex.unopFunctor _ _).map
    ((((linearYoneda T D).obj Y).rightOp.mapHomologicalComplex _).map f).op

private theorem qr {T D : Type*} [CommRing T] [Category D] [Abelian D]
    [Linear T D] {K L : ChainComplex D ℕ} (Y : D) (f : K ⟶ L) (n : ℕ)
    (a : L.X n ⟶ Y) :
    (q7 (T := T) Y f).f n a = f.f n ≫ a := rfl

private def qp {T D : Type*} [CommRing T] [Category D] [Abelian D] [Linear T D]
    {K L : ChainComplex D ℕ} (Y : D) {f g : K ⟶ L} (h : Homotopy f g) :
    Homotopy (q7 (T := T) Y f) (q7 (T := T) Y g) :=
  (((linearYoneda T D).obj Y).rightOp.mapHomotopy h).unop

private theorem qC {T D : Type*} [CommRing T] [Category D] [Abelian D] [Linear T D]
    {K L M : ChainComplex D ℕ} (Y : D) (f : K ⟶ L) (g : L ⟶ M) :
    q7 (T := T) Y (f ≫ g) = q7 (T := T) Y g ≫ q7 (T := T) Y f := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (f.f n ≫ g.f n) ≫ a = f.f n ≫ (g.f n ≫ a)
  exact Category.assoc _ _ _

private theorem qF {T D : Type*} [CommRing T] [Category D] [Abelian D] [Linear T D]
    (K : ChainComplex D ℕ) (Y : D) :
    q7 (T := T) Y (𝟙 K) = 𝟙 (K.linearYonedaObj T Y) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change 𝟙 _ ≫ a = a
  exact Category.id_comp _

private def qe {T D : Type*} [CommRing T] [Category D] [Abelian D] [Linear T D]
    {K L : ChainComplex D ℕ} (Y : D) (e : HomotopyEquiv K L) :
    HomotopyEquiv (L.linearYonedaObj T Y) (K.linearYonedaObj T Y) where
  hom := q7 (T := T) Y e.hom
  inv := q7 (T := T) Y e.inv
  homotopyHomInvId := by
    rw [← qC, ← qF L Y]
    exact qp (T := T) Y e.homotopyInvHomId
  homotopyInvHomId := by
    rw [← qC, ← qF K Y]
    exact qp (T := T) Y e.homotopyHomInvId

private abbrev toInt (T : Type u) [CommRing T] :=
  ModuleCat.restrictScalars.{u,0,u} (Int.castRingHom T)

private def ql {T : Type u} [CommRing T] (K : ChainComplex (ModuleCat.{u} T) ℕ) :
    ((toInt T).mapHomologicalComplex (ComplexShape.up ℕ)).obj (dual K) ≅
      K.linearYonedaObj ℤ (ModuleCat.of T T) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (AddEquiv.refl (K.X n ⟶ ModuleCat.of T T)).toIntLinearEquiv.toModuleIso)
    (fun i j _ => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      rfl)

private theorem q9 (g : R →+* S) {M : ModuleCat.{u} R} {N : ModuleCat.{u} S}
    (f : M ⟶ (ModuleCat.restrictScalars g).obj N) (x : M) :
    ((ModuleCat.extendRestrictScalarsAdj g).homEquiv M N).symm f ((1 : S) ⊗ₜ[R,g] x) = f x :=
  congrArg (fun h : M ⟶ (ModuleCat.restrictScalars g).obj N => h x)
    (((ModuleCat.extendRestrictScalarsAdj g).homEquiv M N).apply_symm_apply f)

private def qa (g : R →+* S) (M : ModuleCat.{u} R) :
    ModuleCat.of R (M ⟶ ModuleCat.of R R) ⟶ (ModuleCat.restrictScalars g).obj
      (ModuleCat.of S ((ModuleCat.extendScalars.{u,u,u} g).obj M ⟶ ModuleCat.of S S)) := by
  let γ : ModuleCat.of R R ⟶ (ModuleCat.restrictScalars g).obj (ModuleCat.of S S) :=
    ModuleCat.ofHom (Y := (ModuleCat.restrictScalars g).obj (ModuleCat.of S S))
      { toFun := g
        map_add' := g.map_add
        map_smul' := g.map_mul }
  let adj := ModuleCat.extendRestrictScalarsAdj g
  let N := (ModuleCat.restrictScalars.{u,u,u} g).obj
    (ModuleCat.of S ((ModuleCat.extendScalars.{u,u,u} g).obj M ⟶ ModuleCat.of S S))
  refine ModuleCat.ofHom (X := ModuleCat.of R (M ⟶ ModuleCat.of R R)) (Y := N) {
    toFun := fun a => (adj.homEquiv M _).symm (a ≫ γ)
    map_add' := ?_
    map_smul' := ?_ }
  · intro a b
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change ((adj.homEquiv M _).symm ((a + b) ≫ γ)) ((1 : S) ⊗ₜ[R,g] x) =
      ((adj.homEquiv M _).symm (a ≫ γ)) ((1 : S) ⊗ₜ[R,g] x) +
        ((adj.homEquiv M _).symm (b ≫ γ)) ((1 : S) ⊗ₜ[R,g] x)
    rw [q9 g, q9 g, q9 g]
    exact g.map_add _ _
  · intro r a
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change ((adj.homEquiv M _).symm ((r • a) ≫ γ)) ((1 : S) ⊗ₜ[R,g] x) =
      g r * ((adj.homEquiv M _).symm (a ≫ γ)) ((1 : S) ⊗ₜ[R,g] x)
    rw [q9 g, q9 g]
    exact g.map_mul _ _

private abbrev q5 (g : R →+* S) (M : ModuleCat.{u} R)
    (a : M ⟶ ModuleCat.of R R) :
    (ModuleCat.extendScalars.{u,u,u} g).obj M ⟶ ModuleCat.of S S :=
  qa g M a

private theorem q2 (g : R →+* S) (M : ModuleCat.{u} R)
    (a : M ⟶ ModuleCat.of R R) (x : M) :
    (q5 g M a) ((1 : S) ⊗ₜ[R,g] x) = g (a x) := by
  exact q9 g _ x

private def q3 (g : R →+* S)
    (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    dual K ⟶ ((ModuleCat.restrictScalars g).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (dual (extendChain g K)) where
  f n := qa g (K.X n)
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change (q5 g (K.X j) (K.d j i ≫ a)) ((1 : S) ⊗ₜ[R,g] x) =
      (q5 g (K.X i) a) ((ModuleCat.extendScalars.{u,u,u} g).map (K.d j i)
        ((1 : S) ⊗ₜ[R,g] x))
    rw [ModuleCat.ExtendScalars.map_tmul]
    exact (q2 g (K.X j) (K.d j i ≫ a) x).trans
      (q2 g (K.X i) a ((K.d j i) x)).symm

private abbrev qc (g : R →+* S) (M : ModuleCat.{u} R) :
    (ModuleCat.extendScalars.{u,u,u} g).obj (ModuleCat.of R (M ⟶ ModuleCat.of R R)) ⟶
      ModuleCat.of S ((ModuleCat.extendScalars.{u,u,u} g).obj M ⟶ ModuleCat.of S S) :=
  ((ModuleCat.extendRestrictScalarsAdj g).homEquiv _ _).symm (qa g M)

private theorem qb (g : R →+* S) (M : ModuleCat.{u} R)
    (a : M ⟶ ModuleCat.of R R) :
    qc g M ((1 : S) ⊗ₜ[R,g] a) = q5 g M a :=
  q9 g (qa g M) a

private def q4 (g : R →+* S)
    (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    ((ModuleCat.extendScalars.{u,u,u} g).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (dual K) ⟶ dual (extendChain g K) where
  f n := qc g (K.X n)
  comm' i j _ := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro a
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change _ = _
    simp only [ModuleCat.comp_apply, ModuleCat.ExtendScalars.map_tmul]
    change (qc g (K.X j) ((1 : S) ⊗ₜ[R,g] (K.d j i ≫ a))) ((1 : S) ⊗ₜ[R,g] x) =
      (qc g (K.X i) ((1 : S) ⊗ₜ[R,g] a))
        ((ModuleCat.extendScalars.{u,u,u} g).map (K.d j i) ((1 : S) ⊗ₜ[R,g] x))
    have h₁ := congrArg (fun f : (ModuleCat.extendScalars g).obj (K.X j) ⟶
      ModuleCat.of S S => f ((1 : S) ⊗ₜ[R,g] x))
      (qb g (K.X j) (K.d j i ≫ a))
    have h₂ := congrArg (fun f : (ModuleCat.extendScalars g).obj (K.X i) ⟶
      ModuleCat.of S S => f ((1 : S) ⊗ₜ[R,g] (K.d j i) x))
      (qb g (K.X i) a)
    rw [ModuleCat.ExtendScalars.map_tmul]
    exact h₁.trans ((q2 g (K.X j) (K.d j i ≫ a) x).trans
      (h₂.trans (q2 g (K.X i) a ((K.d j i) x))).symm)

private theorem qi (g : R →+* S)
    (K : ChainComplex (ModuleCat.{u} R) ℕ)
    (hf : ∀ n, Module.Free R (K.X n)) (hfin : ∀ n, Module.Finite R (K.X n)) :
    IsIso (q4 g K) := by
  suffices ∀ n, IsIso ((q4 g K).f n) by
    letI := this
    exact HomologicalComplex.Hom.isIso_of_components _
  intro n
  letI := g.toAlgebra
  let M := K.X n
  letI : Module.Free R M := hf n
  letI : Module.Finite R M := hfin n
  let e := (ModuleCat.homLinearEquiv (R := R) (S := R) (M := M)
    (N := ModuleCat.of R R)).baseChange R S
  let bc := TensorProduct.isBaseChange R M S
  let E := (e.trans bc.toDualBaseChange).trans
    (ModuleCat.homLinearEquiv (R := S) (S := S)
      (M := (ModuleCat.extendScalars.{u,u,u} g).obj M) (N := ModuleCat.of S S)).symm
  let E' : (((ModuleCat.extendScalars.{u,u,u} g).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (dual K)).X n ≅ (dual (extendChain g K)).X n := E.toModuleIso
  have eq : (q4 g K).f n = E'.hom := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro a
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change (qc g M ((1 : S) ⊗ₜ[R,g] a)) ((1 : S) ⊗ₜ[R,g] x) =
      (bc.toDualBaseChange ((1 : S) ⊗ₜ[R] a.hom)) ((1 : S) ⊗ₜ[R] x)
    have h := congrArg (fun f : (ModuleCat.extendScalars g).obj M ⟶ ModuleCat.of S S =>
      f ((1 : S) ⊗ₜ[R,g] x)) (qb g M a)
    have hb := bc.toDualBaseChange_tmul (1 : S) a.hom x
    change (bc.toDualBaseChange ((1 : S) ⊗ₜ[R] a.hom)) ((1 : S) ⊗ₜ[R] x) =
      1 * algebraMap R S (a.hom x) at hb
    rw [one_mul, RingHom.algebraMap_toAlgebra] at hb
    exact h.trans ((q2 g M a x).trans hb.symm)
  rw [eq]
  infer_instance

private theorem qq (g : R →+* S)
    (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    q3 g K =
      (NatTrans.mapHomologicalComplex (ModuleCat.extendRestrictScalarsAdj g).unit
        (ComplexShape.up ℕ)).app (dual K) ≫
      ((ModuleCat.restrictScalars g).mapHomologicalComplex (ComplexShape.up ℕ)).map
        (q4 g K) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change q5 g (K.X n) a = qc g (K.X n) ((1 : S) ⊗ₜ[R,g] a)
  exact (qb g (K.X n) a).symm

private def qf (g : R →+* S) (K : ChainComplex (ModuleCat.{u} S) ℕ) :
    ((toInt R).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (((ModuleCat.restrictScalars.{u,u,u} g).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (dual K)) ≅ K.linearYonedaObj ℤ (ModuleCat.of S S) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (AddEquiv.refl (K.X n ⟶ ModuleCat.of S S)).toIntLinearEquiv.toModuleIso)
    (fun i j _ => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      rfl)

private theorem qm (g : R →+* S)
    (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    (ql K).hom ≫ homBaseChange g K (extendChain g K) (𝟙 _) =
      ((toInt R).mapHomologicalComplex (ComplexShape.up ℕ)).map (q3 g K) ≫
        (qf g (extendChain g K)).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (K.X n ⟶ ModuleCat.of R R) at a
  let F := ModuleCat.extendScalars.{u,u,u} g
  let γ : ModuleCat.of R R ⟶ (ModuleCat.restrictScalars g).obj (ModuleCat.of S S) :=
    ModuleCat.ofHom (Y := (ModuleCat.restrictScalars g).obj (ModuleCat.of S S))
      { toFun := g, map_add' := g.map_add, map_smul' := g.map_mul }
  let ε : F.obj (ModuleCat.of R R) ⟶ ModuleCat.of S S :=
    ((ModuleCat.extendRestrictScalarsAdj g).homEquiv _ _).symm γ
  change 𝟙 _ ≫ F.map a ≫ ε = q5 g (K.X n) a
  rw [Category.id_comp]
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change K.X n at x
  change ε (F.map a ((1 : S) ⊗ₜ[R,g] x)) =
    q5 g (K.X n) a ((1 : S) ⊗ₜ[R,g] x)
  have h := congrArg (fun t => ε t) (ModuleCat.ExtendScalars.map_tmul g a 1 x)
  exact h.trans ((q9 g γ (a x)).trans (q2 g (K.X n) a x).symm)

private theorem qj (g : R →+* S)
    (K : ChainComplex (ModuleCat.{u} R) ℕ)
    (hf : ∀ n, Module.Free R (K.X n)) (hfin : ∀ n, Module.Finite R (K.X n))
    (h : QuasiIso ((NatTrans.mapHomologicalComplex
      (ModuleCat.extendRestrictScalarsAdj g).unit (ComplexShape.up ℕ)).app (dual K))) :
    QuasiIso (homBaseChange g K (extendChain g K) (𝟙 _)) := by
  let G := (ModuleCat.restrictScalars.{u,u,u} g).mapHomologicalComplex (ComplexShape.up ℕ)
  let t := q4 g K
  let η := (NatTrans.mapHomologicalComplex (ModuleCat.extendRestrictScalarsAdj g).unit
    (ComplexShape.up ℕ)).app (dual K)
  letI : IsIso t := qi g K hf hfin
  letI : IsIso (G.map t) := Functor.map_isIso G t
  have hGt : QuasiIso (G.map t) := quasiIso_of_isIso _
  have hc : QuasiIso (q3 g K) := by
    rw [qq]
    exact quasiIso_comp η (G.map t) (hφ := h) (hφ' := hGt)
  let H := (toInt R).mapHomologicalComplex (ComplexShape.up ℕ)
  letI : (toInt R).PreservesHomology := inferInstance
  letI : QuasiIso (q3 g K) := hc
  letI : QuasiIso (H.map (q3 g K)) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology _ _
  suffices hcomp :
      QuasiIso ((ql K).hom ≫ homBaseChange g K (extendChain g K) (𝟙 _)) by
    letI := hcomp
    exact quasiIso_of_comp_left (ql K).hom _
  rw [qm]
  exact quasiIso_comp (H.map (q3 g K)) (qf g _).hom

private theorem qo (J : Ideal R)
    (P : ProjectiveResolution (ModuleCat.of R (R ⧸ J))) (b : R) (hb : b ∈ J) :
    (b • 𝟙 P.complex) ≫ P.π = 0 := by
  apply (ChainComplex.toSingle₀Equiv _ _).injective
  apply Subtype.ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change P.π.f 0 (b • x) = 0
  rw [map_smul]
  change (Ideal.Quotient.mk J b) * (show R ⧸ J from P.π.f 0 x) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb, zero_mul]

private theorem qw (g : R →+* S)
    (K : ChainComplex (ModuleCat.{u} R) ℕ) (b : R) :
    ((ModuleCat.extendScalars.{u,u,u} g).mapHomologicalComplex (ComplexShape.down ℕ)).map
      (b • 𝟙 K) = g b • 𝟙 (extendChain g K) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  letI := g.toAlgebra
  change ((ModuleCat.extendScalars.{u,u,u} g).map (b • 𝟙 (K.X n)))
    ((1 : S) ⊗ₜ[R,g] x) = g b • ((1 : S) ⊗ₜ[R,g] x)
  rw [ModuleCat.ExtendScalars.map_tmul]
  change ((1 : S) ⊗ₜ[R] (b • x)) = g b • ((1 : S) ⊗ₜ[R] x)
  rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
  rfl

private theorem qB (K : ChainComplex (ModuleCat.{u} R) ℕ) (r : R) :
    q7 (T := R) (ModuleCat.of R R) (r • 𝟙 K) = r • 𝟙 (dual K) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (K.X n ⟶ ModuleCat.of R R) at a
  change (q7 (T := R) (ModuleCat.of R R) (r • 𝟙 K)).f n a = r • a
  rw [qr, HomologicalComplex.smul_f_apply, HomologicalComplex.id_f,
    Linear.smul_comp, Category.id_comp]

private theorem qG (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    q7 (T := R) (ModuleCat.of R R) (0 : K ⟶ K) = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (K.X n ⟶ ModuleCat.of R R) at a
  change (q7 (T := R) (ModuleCat.of R R) (0 : K ⟶ K)).f n a = 0
  rw [qr, HomologicalComplex.zero_f_apply, zero_comp]
  rfl

private theorem qs (C : CochainComplex (ModuleCat.{u} R) ℕ)
    (r : R) (n : ℕ) :
    HomologicalComplex.homologyMap (r • 𝟙 C) n = r • 𝟙 (C.homology n) := by
  have e : (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) n).map
      (r • 𝟙 C) = r • 𝟙 (C.sc n) := rfl
  change ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ _ n).map
    (r • 𝟙 C)) = _
  rw [e, ShortComplex.homologyMap_smul, ShortComplex.homologyMap_id]
  rfl

private theorem qz (g : R →+* S) (I : Ideal R) (k : ℕ)
    (P : ProjectiveResolution (ModuleCat.of R (R ⧸ I ^ k))) (n : ℕ) :
    ((I.map g) ^ k • ⊤ : Submodule S ((dual (extendChain g P.complex)).homology n)) = ⊥ := by
  rw [← Submodule.le_annihilator_iff, ← Ideal.map_pow, Ideal.map_le_iff_le_comap]
  intro b hb
  apply Submodule.mem_annihilator.mpr
  intro x _
  let h := ProjectiveResolution.liftHomotopyZero (P := P) (Q := P) (b • 𝟙 P.complex)
    (qo (I ^ k) P b hb)
  have hg := (ModuleCat.extendScalars.{u,u,u} g).mapHomotopy h
  change Homotopy (g := ((ModuleCat.extendScalars.{u,u,u} g).mapHomologicalComplex
    (ComplexShape.down ℕ)).map 0) _ at hg
  rw [qw, Functor.map_zero] at hg
  have hd := qp (T := S) (ModuleCat.of S S) hg
  rw [qB, qG] at hd
  have he := hd.homologyMap_eq n
  rw [qs, HomologicalComplex.homologyMap_zero] at he
  exact congrArg (fun f => f x) he

private theorem qx [IsNoetherianRing R]
    (K : ChainComplex (ModuleCat.{u} R) ℕ)
    (hfin : ∀ n, Module.Finite R (K.X n)) (n : ℕ) :
    Module.Finite R ((dual K).homology n) := by
  let C := dual K
  letI : Module.Finite R (K.X n) := hfin n
  let hL : IsNoetherian R ((K.X n) →ₗ[R] (ModuleCat.of R R)) :=
    isNoetherian_linearMap R (ModuleCat.of R R) (K.X n)
  letI : Module.Finite R ((K.X n) →ₗ[R] (ModuleCat.of R R)) :=
    ⟨hL.noetherian ⊤⟩
  letI : Module.Finite R (K.X n ⟶ ModuleCat.of R R) :=
    Module.Finite.equiv
      (ModuleCat.homLinearEquiv (R := R) (S := R) (M := K.X n) (N := ModuleCat.of R R)).symm
  let T := C.sc n
  letI : IsNoetherian R T.X₂ := by
    change IsNoetherian R (K.X n ⟶ ModuleCat.of R R)
    exact isNoetherian_of_isNoetherianRing_of_finite R _
  letI : Module.Finite R T.moduleCatLeftHomologyData.H := by
    change Module.Finite R (LinearMap.ker T.g.hom ⧸ LinearMap.range T.moduleCatToCycles)
    infer_instance
  exact Module.Finite.equiv T.moduleCatHomologyIso.toLinearEquiv.symm

private abbrev q0 (g : R →+* S)
    (K : ChainComplex (ModuleCat.{u} R) ℕ) :=
  homBaseChange g K (extendChain g K) (𝟙 _)

private theorem qv (g : R →+* S)
    (K : ChainComplex (ModuleCat.{u} R) ℕ) (L : ChainComplex (ModuleCat.{u} S) ℕ)
    (e : L ⟶ extendChain g K) :
    homBaseChange g K L e = q0 g K ≫ q7 (T := ℤ) (ModuleCat.of S S) e := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  unfold homBaseChange
  dsimp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.comp_apply]
  rfl

private theorem qk (g : R →+* S)
    {K L : ChainComplex (ModuleCat.{u} R) ℕ} (f : K ⟶ L) :
    q7 (T := ℤ) (ModuleCat.of R R) f ≫ q0 g K =
      q0 g L ≫ q7 (T := ℤ) (ModuleCat.of S S)
        (((ModuleCat.extendScalars.{u,u,u} g).mapHomologicalComplex (ComplexShape.down ℕ)).map f) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (L.X n ⟶ ModuleCat.of R R) at a
  let F := ModuleCat.extendScalars.{u,u,u} g
  let γ : ModuleCat.of R R ⟶ (ModuleCat.restrictScalars g).obj (ModuleCat.of S S) :=
    ModuleCat.ofHom (Y := (ModuleCat.restrictScalars g).obj (ModuleCat.of S S))
      { toFun := g, map_add' := g.map_add, map_smul' := g.map_mul }
  let ε : F.obj (ModuleCat.of R R) ⟶ ModuleCat.of S S :=
    ((ModuleCat.extendRestrictScalarsAdj g).homEquiv _ _).symm γ
  change 𝟙 _ ≫ F.map (f.f n ≫ a) ≫ ε = F.map (f.f n) ≫ (𝟙 _ ≫ F.map a ≫ ε)
  rw [Category.id_comp, Category.id_comp, Functor.map_comp, Category.assoc]

private theorem qd (g : R →+* S)
    {K L : ChainComplex (ModuleCat.{u} R) ℕ} (e : HomotopyEquiv K L)
    (h : QuasiIso (q0 g K)) : QuasiIso (q0 g L) := by
  let p := (qe (T := ℤ) (ModuleCat.of R R) e).hom
  let q := (qe (T := ℤ) (ModuleCat.of S S)
    ((ModuleCat.extendScalars.{u,u,u} g).mapHomotopyEquiv e)).hom
  haveI : QuasiIso p := inferInstance
  haveI : QuasiIso q := inferInstance
  haveI : QuasiIso (q0 g K) := h
  have he : p ≫ q0 g K = q0 g L ≫ q :=
    qk g e.hom
  haveI : QuasiIso (q0 g L ≫ q) := he ▸ (inferInstance : QuasiIso (p ≫ q0 g K))
  exact quasiIso_of_comp_right (q0 g L) q

private theorem completionComparison_of_scalar
    {B A : Type u} [CommRing B] [CommRing A] [IsNoetherianRing B]
    (φ : B →+* A) (I : Ideal B) (k : ℕ)
    (P : ProjectiveResolution (ModuleCat.of B (B ⧸ I ^ k)))
    (h : QuasiIso (q0 (algebraMap A (AdicCompletion (I.map φ) A))
      (extendChain φ P.complex))) :
    QuasiIso (completionComparison φ I k P) := by
  let f := algebraMap B (AdicCompletion I B)
  let g := algebraMap A (AdicCompletion (I.map φ) A)
  let ψ := completedRingMap φ I
  let e : ModuleCat.extendScalars.{u,u,u} f ⋙ ModuleCat.extendScalars.{u,u,u} ψ ≅
      ModuleCat.extendScalars.{u,u,u} φ ⋙ ModuleCat.extendScalars.{u,u,u} g :=
    (ModuleCat.extendScalarsComp f ψ).symm ≪≫
      eqToIso (congrArg (fun m => ModuleCat.extendScalars.{u,u,u} m) (completionSquare φ I)) ≪≫
      ModuleCat.extendScalarsComp φ g
  let α := ((Functor.mapHomologicalComplexCompIso e (ComplexShape.down ℕ)).app P.complex)
  change QuasiIso (homBaseChange g (extendChain φ P.complex)
    (extendChain ψ (completedResolution I k P).complex) α.hom)
  rw [qv g (extendChain φ P.complex)
    (extendChain ψ (completedResolution I k P).complex) α.hom]
  let D := ModuleCat.of (AdicCompletion (I.map φ) A) (AdicCompletion (I.map φ) A)
  have hα := (qe (T := ℤ) D
    (HomotopyEquiv.ofIso α)).quasiIso_hom
  change QuasiIso (q0 g (extendChain φ P.complex) ≫
    q7 (T := ℤ) D α.hom)
  exact quasiIso_comp (q0 g (extendChain φ P.complex))
    (q7 (T := ℤ) D α.hom) (hφ := h) (hφ' := hα)

theorem OMA.solution : type_of% @OMA.S_mo_471585.main := by
  intro B A _ _ _ _ φ I k _
  let M := ModuleCat.of B (B ⧸ I ^ k)
  have hM : Module.Finite B M := by
    change Module.Finite B (B ⧸ I ^ k)
    infer_instance
  let Q := qg M hM
  let P := ProjectiveResolution.of M
  let K := extendChain φ Q.complex
  let J := I.map φ
  let g := algebraMap A (AdicCompletion J A)
  letI := φ.toAlgebra
  have hf (n : ℕ) : Module.Free A (K.X n) := by
    letI : Module.Free B (Q.complex.X n) := qt M hM n
    change Module.Free A (A ⊗[B] Q.complex.X n)
    infer_instance
  have hfin (n : ℕ) : Module.Finite A (K.X n) := by
    letI : Module.Finite B (Q.complex.X n) := qn M hM n
    change Module.Finite A (A ⊗[B] Q.complex.X n)
    infer_instance
  have hη := qu J k (dual K) (qx K hfin)
    (qz φ I k Q)
  have hQ : QuasiIso (q0 g K) := qj g K hf hfin hη
  let e := (ModuleCat.extendScalars φ).mapHomotopyEquiv (Q.homotopyEquiv P)
  exact completionComparison_of_scalar φ I k P (qd g e hQ)
