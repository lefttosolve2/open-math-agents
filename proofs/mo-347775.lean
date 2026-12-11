import OMAStatements.S_mo_347775
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Topology.Sheaves.Flasque

/-!
# Disproof of structure-sheaf cohomology vanishing on Schubert variety complements

For `k = AlgebraicClosure (ULift ℚ)` (algebraically closed of characteristic `0`), `d = 3`,
`n = 6`, and the codimension-`2` Schubert variety `X(w₀) ⊆ Gr(3, 6)` attached to
`w₀ = (1, 4, 5, 0, 2, 3) ∈ W_{(3, 6)}`, the complement `U = Gr(3, 6) \ X(w₀)` is covered by
the four affine Plucker charts `D_+(p_{345}), D_+(p_{245}), D_+(p_{235}), D_+(p_{234})` and
has `H^2(U, 𝒪_U) ≠ 0` at `i = 2 = codim(X(w₀))`.

1. Injective abelian sheaves on `Opens X` are flasque, `H^1(Spec R, 𝒪_{Spec R}) = 0` for every
   commutative ring `R`, and on a 4-open affine cover `U = ⋃_{a < 4} V_a` vanishing of
   `H^2(U, 𝒪_U)` forces every Cech `2`-cocycle to be a Cech `2`-coboundary.
2. The four-term Plucker syzygy `p_{345} p_{012} - p_{245} p_{013} + p_{235} p_{014} -
   p_{234} p_{015} = 0` yields an explicit Cech `2`-cocycle with `(0, 2, 3)`-component
   `p_{013}^3 / (p_{345} p_{235} p_{234})`. Evaluating on the standard `3 × 6` chart into
   `k[a_r, b_r, u_r][1/(u_2 u_3)]`, an explicit Cayley monomial linear functional vanishes on
   all three coboundary summands while sending the cocycle to `-12 ≠ 0`.
-/

section

open scoped BigOperators DirectSum
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite TopologicalSpace
open OMA.S_mo_347775

universe u

/-! ### Section 1: Injective sheaves are flasque, `H^1` of affine schemes, and 4-open Cech lemma -/

private noncomputable abbrev freeOpenSheaf (X : TopCat.{u}) (U : Opens X) :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
    (yoneda.obj U ⋙ AddCommGrpCat.free)

private noncomputable def freeOpenHomEquiv {X : TopCat.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (U : Opens X) :
    (freeOpenSheaf X U ⟶ F) ≃ F.obj.obj (op U) :=
  ((sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u}).homEquiv _ F).trans
    (((AddCommGrpCat.adj.whiskerRight (Opens X)ᵒᵖ).homEquiv (yoneda.obj U) F.obj).trans
      yonedaEquiv)

private lemma freeOpenHomEquiv_natural {X : TopCat.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    {V W : Opens X} (h : V ≤ W) (φ : freeOpenSheaf X W ⟶ F) :
    freeOpenHomEquiv F V
      ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map
        (Functor.whiskerRight (yoneda.map (homOfLE h)) AddCommGrpCat.free) ≫ φ) =
      F.obj.map (homOfLE h).op (freeOpenHomEquiv F W φ) := by
  let J := Opens.grothendieckTopology X
  let α : yoneda.obj V ⟶ yoneda.obj W := yoneda.map (homOfLE h)
  let adj₁ := sheafificationAdjunction J AddCommGrpCat.{u}
  let adj₂ := AddCommGrpCat.adj.whiskerRight (Opens X)ᵒᵖ
  have h1 : adj₁.homEquiv _ F ((presheafToSheaf J AddCommGrpCat.{u}).map
      (Functor.whiskerRight α AddCommGrpCat.free) ≫ φ) =
      Functor.whiskerRight α AddCommGrpCat.free ≫ adj₁.homEquiv _ F φ :=
    Adjunction.homEquiv_naturality_left adj₁ _ φ
  let ψ := adj₁.homEquiv _ F φ
  have h2 : adj₂.homEquiv (yoneda.obj V) F.obj
      (Functor.whiskerRight α AddCommGrpCat.free ≫ ψ) =
      α ≫ adj₂.homEquiv (yoneda.obj W) F.obj ψ :=
    Adjunction.homEquiv_naturality_left adj₂ α ψ
  dsimp only [freeOpenHomEquiv, Equiv.trans_apply]
  rw [h1, h2]
  exact (yonedaEquiv_naturality (adj₂.homEquiv (yoneda.obj W) F.obj ψ) (homOfLE h)).symm

private lemma mono_freeOpenMap {X : TopCat.{u}} {V W : Opens X} (h : V ≤ W) :
    Mono ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map
      (Functor.whiskerRight (yoneda.map (homOfLE h)) AddCommGrpCat.free)) := by
  have _ : Mono (Functor.whiskerRight (yoneda.map (homOfLE h)) AddCommGrpCat.free) :=
    @NatTrans.mono_of_mono_app _ _ _ _ _ _
      (Functor.whiskerRight (yoneda.map (homOfLE h)) AddCommGrpCat.free) fun T => by
        by_cases hne : Nonempty (T.unop ⟶ V)
        · obtain ⟨x₀⟩ := hne
          have _ : SplitMono ((yoneda.map (homOfLE h)).app T) :=
            ⟨TypeCat.ofHom fun _ => x₀, by
              ext a; exact @Subsingleton.elim (T.unop ⟶ V) inferInstance _ _⟩
          exact inferInstanceAs (Mono (AddCommGrpCat.free.map ((yoneda.map (homOfLE h)).app T)))
        · have hempty : IsEmpty (T.unop ⟶ V) := not_nonempty_iff.mp hne
          have h0 : 𝟙 (AddCommGrpCat.free.obj (T.unop ⟶ V)) = 0 :=
            (AddCommGrpCat.adj.homEquiv (T.unop ⟶ V)
              (AddCommGrpCat.free.obj (T.unop ⟶ V))).injective
              (by ext x; exact hempty.elim x)
          exact (AddCommGrpCat.mono_iff_injective _).mpr fun a b _ =>
            (ConcreteCategory.congr_hom h0 a).trans (ConcreteCategory.congr_hom h0 b).symm
  infer_instance

private lemma isFlasque_of_injective {X : TopCat.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) [Injective F] :
    TopCat.Sheaf.IsFlasque (X := X) F := by
  refine ⟨fun {W V} i => ?_⟩
  have h : V.unop ≤ W.unop := leOfHom i.unop
  have hi : i = (homOfLE h).op := Subsingleton.elim _ _
  rw [hi, AddCommGrpCat.epi_iff_surjective]
  intro s
  let g : freeOpenSheaf X V.unop ⟶ F := (freeOpenHomEquiv F V.unop).symm s
  let lift : freeOpenSheaf X W.unop ⟶ F :=
    @Injective.factorThru _ _ F _ _ _ g
      ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map
        (Functor.whiskerRight (yoneda.map (homOfLE h)) AddCommGrpCat.free))
      (mono_freeOpenMap h)
  refine ⟨freeOpenHomEquiv F W.unop lift, ?_⟩
  rw [← freeOpenHomEquiv_natural F h,
    @Injective.comp_factorThru _ _ F _ _ _ g _ (mono_freeOpenMap h)]
  exact (freeOpenHomEquiv F V.unop).apply_symm_apply s

private noncomputable abbrev injShortComplex {X : TopCat.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)

private lemma injShortComplex_shortExact {X : TopCat.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    (injShortComplex F).ShortExact :=
  ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (Injective.ι F)))
    (inferInstanceAs (Mono (Injective.ι F)))
    (inferInstanceAs (Epi (cokernel.π (Injective.ι F))))

private lemma shortComplex_comp_apply_zero {X : TopCat.{u}}
    (S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}))
    (U : Opens X) (x : S.X₁.obj.obj (op U)) :
    S.g.hom.app (op U) (S.f.hom.app (op U) x) = 0 := by
  have h1 : (S.f ≫ S.g).hom.app (op U) x = 0 := by
    rw [S.zero]; rfl
  exact h1

private lemma nat_app_res {X : TopCat.{u}}
    {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (φ : F ⟶ G) {V W : Opens X} (h : V ≤ W) (x : F.obj.obj (op W)) :
    φ.hom.app (op V) (F.obj.map (homOfLE h).op x) =
      G.obj.map (homOfLE h).op (φ.hom.app (op W) x) := by
  have h0 := ConcreteCategory.congr_hom (φ.hom.naturality (homOfLE h).op) x
  simp only [ConcreteCategory.comp_apply] at h0
  exact h0

private lemma res_res' {X : TopCat.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    {A B C : Opens X} (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj.obj (op C))
    (h13 : A ≤ C) :
    F.obj.map (homOfLE h1).op (F.obj.map (homOfLE h2).op x) =
      F.obj.map (homOfLE h13).op x := by
  have hc := ConcreteCategory.congr_hom (F.obj.map_comp (homOfLE h2).op (homOfLE h1).op) x
  simp only [ConcreteCategory.comp_apply] at hc
  exact hc.symm

private lemma res_res_eq {X : TopCat.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    {A B C : Opens X} {i : op B ⟶ op A} {j : op C ⟶ op B} (x : F.obj.obj (op C))
    (h13 : A ≤ C) :
    F.obj.map i (F.obj.map j x) = F.obj.map (homOfLE h13).op x := by
  have heq : j ≫ i = (homOfLE h13).op := Subsingleton.elim _ _
  have hc := ConcreteCategory.congr_hom (F.obj.map_comp j i) x
  simp only [ConcreteCategory.comp_apply] at hc
  rw [← hc, heq]

private lemma res_res {X : TopCat.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    {A B C : Opens X} (h1 : A ≤ B) (h2 : B ≤ C) (x : F.obj.obj (op C))
    (h13 : A ≤ C := h1.trans h2) :
    F.obj.map (homOfLE h1).op (F.obj.map (homOfLE h2).op x) =
      F.obj.map (homOfLE h13).op x :=
  res_res' F h1 h2 x h13

private noncomputable def opensTopIsTerminal (X : TopCat.{u}) : IsTerminal (⊤ : Opens X) :=
  IsTerminal.ofUniqueHom (fun _ => homOfLE le_top) (fun _ _ => Subsingleton.elim _ _)

private lemma subsingleton_H1_of_g_top_surjective {X : TopCat.{u}}
    {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
    (hS : S.ShortExact) [Subsingleton (Sheaf.H.{u} S.X₂ 1)]
    (hsurj : Function.Surjective (S.g.hom.app (op (⊤ : Opens X)))) :
    Subsingleton (Sheaf.H.{u} S.X₁ 1) := by
  let Z := (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))
  have hex3 := (ShortComplex.ab_exact_iff_function_exact _).mp
    (Ext.covariant_sequence_exact₃' Z hS 0 1 (zero_add 1))
  have hex1 := (ShortComplex.ab_exact_iff_function_exact _).mp
    (Ext.covariant_sequence_exact₁' Z hS 0 1 (zero_add 1))
  refine subsingleton_of_forall_eq 0 fun ξ => ?_
  have hzero : ((Ext.mk₀ S.f).postcomp Z (add_zero 1)) ξ = 0 := Subsingleton.elim _ _
  obtain ⟨y, rfl⟩ := (hex1 ξ).mp hzero
  have hT : IsTerminal (⊤ : Opens X) := opensTopIsTerminal X
  obtain ⟨x₀, hx₀⟩ := hsurj (Sheaf.H.equiv₀ S.X₃ hT y)
  let x : Sheaf.H.{u} S.X₂ 0 := (Sheaf.H.equiv₀ S.X₂ hT).symm x₀
  have hgx : ((Ext.mk₀ S.g).postcomp Z (add_zero 0)) x = y := by
    apply (Sheaf.H.equiv₀ S.X₃ hT).injective
    have hnat := Sheaf.H.equiv₀_naturality hT S.g x
    dsimp only [Sheaf.H.map] at hnat
    rw [← hnat, (Sheaf.H.equiv₀ S.X₂ hT).apply_symm_apply, hx₀]
  rw [← hgx]
  exact hex3.apply_apply_eq_zero x

private lemma g_top_surjective_of_subsingleton_H1 {X : TopCat.{u}}
    {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
    (hS : S.ShortExact) (hH1 : Subsingleton (Sheaf.H.{u} S.X₁ 1)) :
    Function.Surjective (S.g.hom.app (op (⊤ : Opens X))) := by
  let Z := (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))
  have hex3 := (ShortComplex.ab_exact_iff_function_exact _).mp
    (Ext.covariant_sequence_exact₃' Z hS 0 1 (zero_add 1))
  have hT : IsTerminal (⊤ : Opens X) := opensTopIsTerminal X
  intro s
  let y : Sheaf.H.{u} S.X₃ 0 := (Sheaf.H.equiv₀ S.X₃ hT).symm s
  have hdy : (hS.extClass.postcomp Z (zero_add 1)) y = 0 := hH1.elim _ _
  obtain ⟨x, hx⟩ := (hex3 y).mp hdy
  have hx' : ((Ext.mk₀ S.g).postcomp Z (add_zero 0)) x = y := hx
  refine ⟨Sheaf.H.equiv₀ S.X₂ hT x, ?_⟩
  have hnat := Sheaf.H.equiv₀_naturality hT S.g x
  dsimp only [Sheaf.H.map] at hnat
  rw [hnat, hx', (Sheaf.H.equiv₀ S.X₃ hT).apply_symm_apply]

private lemma subsingleton_H1_coker_of_subsingleton_H2 {X : TopCat.{u}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (hH2 : Subsingleton (Sheaf.H.{u} F 2)) :
    Subsingleton (Sheaf.H.{u} (injShortComplex F).X₃ 1) := by
  let S := injShortComplex F
  have hS := injShortComplex_shortExact F
  have _ : Injective S.X₂ := show Injective (Injective.under F) from inferInstance
  let Z := (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))
  have hex3 := (ShortComplex.ab_exact_iff_function_exact _).mp
    (Ext.covariant_sequence_exact₃' Z hS 1 2 rfl)
  refine subsingleton_of_forall_eq 0 fun y => ?_
  have hdy : (hS.extClass.postcomp Z (rfl : 1 + 1 = 2)) y = 0 := hH2.elim _ _
  obtain ⟨x, rfl⟩ := (hex3 y).mp hdy
  have hx : x = 0 := Subsingleton.elim x 0
  rw [hx, map_zero]

private noncomputable def restrictSheaf {X : TopCat.{u}} (V : Opens X) :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⥤
      Sheaf (Opens.grothendieckTopology (TopCat.of V)) AddCommGrpCat.{u} :=
  have hv : Topology.IsOpenEmbedding (TopCat.ofHom ⟨(Subtype.val : V → X), continuous_subtype_val⟩ :
      TopCat.of V ⟶ X) := V.isOpenEmbedding'
  hv.sheafPullback AddCommGrpCat.{u}

private lemma g_open_surjective_of_subsingleton_H1 {X : TopCat.{u}}
    {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
    (hS : S.ShortExact) (V : Opens X)
    (hH1 : Subsingleton (Sheaf.H.{u} ((restrictSheaf V).obj S.X₁) 1)) :
    Function.Surjective (S.g.hom.app (op V)) := by
  let ι : TopCat.of V ⟶ X := TopCat.ofHom ⟨(Subtype.val : V → X), continuous_subtype_val⟩
  have hv : Topology.IsOpenEmbedding ι := V.isOpenEmbedding'
  let natIso : TopCat.Sheaf.pullback AddCommGrpCat.{u} ι ≅ restrictSheaf V :=
    hv.sheafPullbackIso AddCommGrpCat.{u}
  have _ : PreservesFiniteLimits (restrictSheaf (X := X) V) :=
    ⟨fun J _ _ => ⟨fun {K} =>
      have _ : PreservesLimit K
          (restrictSheaf (X := X) V ⋙
            sheafToPresheaf (Opens.grothendieckTopology (TopCat.of V)) AddCommGrpCat.{u}) :=
        inferInstanceAs (PreservesLimit K
          (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
            (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj hv.functor.op))
      preservesLimit_of_reflects_of_preserves (restrictSheaf (X := X) V)
        (sheafToPresheaf (Opens.grothendieckTopology (TopCat.of V)) AddCommGrpCat.{u})⟩⟩
  have _ : PreservesColimitsOfSize.{0, 0} (TopCat.Sheaf.pullback AddCommGrpCat.{u} ι) :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} ι).leftAdjoint_preservesColimits
  have _ : PreservesFiniteColimits (TopCat.Sheaf.pullback AddCommGrpCat.{u} ι) :=
    ⟨fun _ _ _ => inferInstance⟩
  have _ : PreservesFiniteColimits (restrictSheaf (X := X) V) :=
    @preservesFiniteColimits_of_natIso _ _ _ _ _ _ natIso ‹_›
  let SV := S.map (restrictSheaf V)
  have hSV : SV.ShortExact := hS.map_of_exact (restrictSheaf V)
  have hsurj : Function.Surjective (S.g.hom.app (op (hv.functor.obj ⊤))) :=
    g_top_surjective_of_subsingleton_H1 hSV hH1
  have htopeq : hv.functor.obj (⊤ : Opens (TopCat.of V)) = V := by
    ext x
    change (∃ y : V, y ∈ (⊤ : Opens (TopCat.of V)) ∧ y.1 = x) ↔ x ∈ V
    exact ⟨fun ⟨y, _, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, trivial, rfl⟩⟩
  intro s
  obtain ⟨t', ht'⟩ := hsurj (S.X₃.obj.map (homOfLE htopeq.le).op s)
  refine ⟨S.X₂.obj.map (homOfLE htopeq.ge).op t', ?_⟩
  rw [nat_app_res S.g htopeq.ge t', ht', res_res S.X₃ htopeq.ge htopeq.le s le_rfl]
  change S.X₃.obj.map (𝟙 (op V)) s = s
  rw [S.X₃.obj.map_id]; rfl

/-! ### Partition-of-unity 1-cocycle trivialization and `H^1(Spec R, 𝒪_{Spec R}) = 0` -/

private lemma spec_cech1_trivial {R : Type u} [CommRing R] {m : ℕ} (f : Fin m → R)
    (hspan : Ideal.span (Set.range f) = ⊤)
    (F : Sheaf (Opens.grothendieckTopology (AlgebraicGeometry.Spec (.of R))) AddCommGrpCat.{u})
    (hF : F = structureSheafAb (AlgebraicGeometry.Spec (.of R)))
    (U : Fin m → Opens (AlgebraicGeometry.Spec (.of R) : TopCat.{u}))
    (hU : ∀ a, U a = PrimeSpectrum.basicOpen (f a))
    (g : ∀ a b : Fin m, F.obj.obj (op (U a ⊓ U b)))
    (hcoc : ∀ a b c : Fin m,
      F.obj.map (homOfLE (inf_le_left : U a ⊓ U b ⊓ U c ≤ U a ⊓ U b)).op (g a b) +
      F.obj.map (homOfLE (fun _ hx => ⟨hx.1.2, hx.2⟩ : U a ⊓ U b ⊓ U c ≤ U b ⊓ U c)).op (g b c) =
      F.obj.map (homOfLE (fun _ hx => ⟨hx.1.1, hx.2⟩ : U a ⊓ U b ⊓ U c ≤ U a ⊓ U c)).op (g a c)) :
    ∃ t : ∀ a : Fin m, F.obj.obj (op (U a)),
      ∀ a b : Fin m,
        F.obj.map (homOfLE inf_le_left).op (t a) -
        F.obj.map (homOfLE inf_le_right).op (t b) = g a b := by
  subst hF
  have hUeq : U = fun a => (PrimeSpectrum.basicOpen (f a) :
      Opens (AlgebraicGeometry.Spec (.of R) : TopCat.{u})) := funext hU
  subst hUeq
  let 𝒪 := (AlgebraicGeometry.Spec.structureSheaf R).obj
  let sec : Opens (TopCat.of (PrimeSpectrum R)) → Type u := fun W => ↑(𝒪.obj (op W))
  let res : ∀ {A B : Opens (TopCat.of (PrimeSpectrum R))}, A ≤ B → (sec B →+* sec A) :=
    fun h => (𝒪.map (homOfLE h).op).hom
  have res_comp : ∀ {A B C : Opens (TopCat.of (PrimeSpectrum R))}
      (h1 : A ≤ B) (h2 : B ≤ C) (x : sec C) (h13 : A ≤ C),
      res h1 (res h2 x) = res h13 x := fun h1 h2 x h13 => by
    have h0 := ConcreteCategory.congr_hom (𝒪.map_comp (homOfLE h2).op (homOfLE h1).op) x
    exact h0.symm
  have hbo : ∀ x y : R, PrimeSpectrum.basicOpen (x * y) =
      PrimeSpectrum.basicOpen x ⊓ PrimeSpectrum.basicOpen y := PrimeSpectrum.basicOpen_mul
  let algR : ∀ r : R, Algebra R (sec (PrimeSpectrum.basicOpen r)) :=
    fun r => AlgebraicGeometry.StructureSheaf.openAlgebra R (op (PrimeSpectrum.basicOpen r))
  have locR : ∀ r : R, @IsLocalization.Away R _ r (sec (PrimeSpectrum.basicOpen r)) _
      (algR r) := fun r => AlgebraicGeometry.StructureSheaf.IsLocalization.to_basicOpen R r
  let gsec : ∀ a b : Fin m,
      sec (PrimeSpectrum.basicOpen (f a) ⊓ PrimeSpectrum.basicOpen (f b)) := g
  have hsurj2 : ∀ a b : Fin m, ∃ (k : ℕ) (r : R),
      @algebraMap R _ _ _ (algR (f a * f b)) r =
        @algebraMap R _ _ _ (algR (f a * f b)) ((f a * f b) ^ k) *
          res (hbo (f a) (f b)).le (gsec a b) := by
    intro a b
    obtain ⟨⟨r, ⟨_, k, rfl⟩⟩, hr⟩ := @IsLocalization.surj R _ (Submonoid.powers (f a * f b))
      (sec (PrimeSpectrum.basicOpen (f a * f b))) _ (algR _) (locR _)
      (res (hbo (f a) (f b)).le (gsec a b))
    exact ⟨k, r, hr.symm.trans (mul_comm _ _)⟩
  choose kfun rfun hrfun using hsurj2
  let K : ℕ := Finset.univ.sup fun p : Fin m × Fin m => kfun p.1 p.2
  let hnum : Fin m → Fin m → R := fun a b =>
    (f a * f b) ^ (K - kfun a b) * rfun a b
  have hhnum : ∀ a b : Fin m,
      @algebraMap R _ _ _ (algR (f a * f b)) (hnum a b) =
        @algebraMap R _ _ _ (algR (f a * f b)) ((f a * f b) ^ K) *
          res (hbo (f a) (f b)).le (gsec a b) := by
    intro a b
    have hle : kfun a b ≤ K := Finset.le_sup (f := fun p : Fin m × Fin m => kfun p.1 p.2)
      (Finset.mem_univ (a, b))
    dsimp only [hnum]
    rw [map_mul, hrfun a b, ← mul_assoc, ← map_mul, ← pow_add, Nat.sub_add_cancel hle]
  have halg : ∀ (r₁ r₂ : R) (hle : PrimeSpectrum.basicOpen r₁ ≤ PrimeSpectrum.basicOpen r₂)
      (x : R),
      res hle (@algebraMap R _ _ _ (algR r₂) x) =
        @algebraMap R _ _ _ (algR r₁) x := fun r₁ r₂ hle x =>
    ConcreteCategory.congr_hom
      (AlgebraicGeometry.StructureSheaf.algebraMap_self_map R
        (op (PrimeSpectrum.basicOpen r₁)) (op (PrimeSpectrum.basicOpen r₂)) (homOfLE hle).op) x
  have htriple : ∀ a b c : Fin m, ∃ M : ℕ,
      (f a * f b * f c) ^ M *
        ((f c) ^ K * hnum a b + (f a) ^ K * hnum b c - (f b) ^ K * hnum a c) = 0 := by
    intro a b c
    let rabc : R := f a * f b * f c
    let Uabc : Opens (TopCat.of (PrimeSpectrum R)) := PrimeSpectrum.basicOpen rabc
    let W : Opens (TopCat.of (PrimeSpectrum R)) :=
      PrimeSpectrum.basicOpen (f a) ⊓ PrimeSpectrum.basicOpen (f b) ⊓
      PrimeSpectrum.basicOpen (f c)
    have hUW : Uabc ≤ W := by
      dsimp only [Uabc, rabc, W]
      rw [hbo, hbo]
    have heq : @algebraMap R _ _ _ (algR rabc)
        ((f c) ^ K * hnum a b + (f a) ^ K * hnum b c - (f b) ^ K * hnum a c) = 0 := by
      have hab : Uabc ≤ PrimeSpectrum.basicOpen (f a * f b) := fun _ hx => by
        rw [hbo]; exact ⟨(hUW hx).1.1, (hUW hx).1.2⟩
      have hbc : Uabc ≤ PrimeSpectrum.basicOpen (f b * f c) := fun _ hx => by
        rw [hbo]; exact ⟨(hUW hx).1.2, (hUW hx).2⟩
      have hac : Uabc ≤ PrimeSpectrum.basicOpen (f a * f c) := fun _ hx => by
        rw [hbo]; exact ⟨(hUW hx).1.1, (hUW hx).2⟩
      have h23 : W ≤ PrimeSpectrum.basicOpen (f b) ⊓ PrimeSpectrum.basicOpen (f c) :=
        fun _ hx => ⟨hx.1.2, hx.2⟩
      have h13 : W ≤ PrimeSpectrum.basicOpen (f a) ⊓ PrimeSpectrum.basicOpen (f c) :=
        fun _ hx => ⟨hx.1.1, hx.2⟩
      have h12 : W ≤ PrimeSpectrum.basicOpen (f a) ⊓ PrimeSpectrum.basicOpen (f b) := inf_le_left
      have e1 : @algebraMap R _ _ _ (algR rabc) (hnum a b) =
          @algebraMap R _ _ _ (algR rabc) ((f a * f b) ^ K) *
            res (hUW.trans h12) (gsec a b) := by
        rw [← halg rabc _ hab (hnum a b), hhnum a b, map_mul, halg,
          res_comp hab (hbo (f a) (f b)).le (gsec a b) (hUW.trans h12)]
      have e2 : @algebraMap R _ _ _ (algR rabc) (hnum b c) =
          @algebraMap R _ _ _ (algR rabc) ((f b * f c) ^ K) *
            res (hUW.trans h23) (gsec b c) := by
        rw [← halg rabc _ hbc (hnum b c), hhnum b c, map_mul, halg,
          res_comp hbc (hbo (f b) (f c)).le (gsec b c) (hUW.trans h23)]
      have e3 : @algebraMap R _ _ _ (algR rabc) (hnum a c) =
          @algebraMap R _ _ _ (algR rabc) ((f a * f c) ^ K) *
            res (hUW.trans h13) (gsec a c) := by
        rw [← halg rabc _ hac (hnum a c), hhnum a c, map_mul, halg,
          res_comp hac (hbo (f a) (f c)).le (gsec a c) (hUW.trans h13)]
      have hcc : res (hUW.trans h12) (gsec a b) +
          res (hUW.trans h23) (gsec b c) =
          res (hUW.trans h13) (gsec a c) := by
        have h0 : res hUW (res h12 (gsec a b) + res h23 (gsec b c)) =
            res hUW (res h13 (gsec a c)) :=
          congrArg (res hUW) (hcoc a b c)
        rw [map_add, res_comp hUW h12 (gsec a b) (hUW.trans h12),
          res_comp hUW h23 (gsec b c) (hUW.trans h23),
          res_comp hUW h13 (gsec a c) (hUW.trans h13)] at h0
        exact h0
      let α := @algebraMap R _ _ _ (algR rabc)
      change α (f c ^ K * hnum a b + f a ^ K * hnum b c - f b ^ K * hnum a c) = 0
      rw [map_sub, map_add, map_mul α (f c ^ K), map_mul α (f a ^ K), map_mul α (f b ^ K),
        e1, e2, e3, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul]
      have p1 : f c ^ K * (f a * f b) ^ K = (f a * f b * f c) ^ K := by ring
      have p2 : f a ^ K * (f b * f c) ^ K = (f a * f b * f c) ^ K := by ring
      have p3 : f b ^ K * (f a * f c) ^ K = (f a * f b * f c) ^ K := by ring
      rw [p1, p2, p3, ← mul_add, ← mul_sub]
      convert mul_zero (@algebraMap R _ _ _ (algR rabc) ((f a * f b * f c) ^ K))
      exact sub_eq_zero.mpr hcc
    obtain ⟨⟨_, M, rfl⟩, hM⟩ := (@IsLocalization.map_eq_zero_iff R _ (Submonoid.powers rabc)
      (sec Uabc) _ (algR rabc) (locR rabc) _).mp heq
    exact ⟨M, hM⟩
  choose Mfun hMfun using htriple
  let M : ℕ := Finset.univ.sup fun p : Fin m × Fin m × Fin m => Mfun p.1 p.2.1 p.2.2
  let N : ℕ := K + M
  let h' : Fin m → Fin m → R := fun a b => (f a * f b) ^ M * hnum a b
  have hcocR : ∀ a b c : Fin m,
      (f c) ^ N * h' a b + (f a) ^ N * h' b c = (f b) ^ N * h' a c := by
    intro a b c
    have hle : Mfun a b c ≤ M := Finset.le_sup
      (f := fun p : Fin m × Fin m × Fin m => Mfun p.1 p.2.1 p.2.2) (Finset.mem_univ (a, (b, c)))
    apply sub_eq_zero.mp
    have hid : (f c) ^ N * h' a b + (f a) ^ N * h' b c - (f b) ^ N * h' a c =
        (f a * f b * f c) ^ (M - Mfun a b c) *
          ((f a * f b * f c) ^ Mfun a b c *
            ((f c) ^ K * hnum a b + (f a) ^ K * hnum b c - (f b) ^ K * hnum a c)) := by
      dsimp only [N, h']
      have hMsplit : M = (M - Mfun a b c) + Mfun a b c := (Nat.sub_add_cancel hle).symm
      conv_lhs =>
        rw [pow_add, pow_add, pow_add, hMsplit]
      simp only [pow_add, mul_pow]
      ring
    rw [hid, hMfun a b c, mul_zero]
  have hspanN : Ideal.span (Set.range fun c : Fin m => (f c) ^ N) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have hrad : (1 : R) ∈ (Ideal.span (Set.range fun c : Fin m => (f c) ^ N)).radical := by
      have hle : Ideal.span (Set.range f) ≤
          (Ideal.span (Set.range fun c : Fin m => (f c) ^ N)).radical := by
        rw [Ideal.span_le]
        rintro _ ⟨c, rfl⟩
        exact ⟨N, Ideal.subset_span ⟨c, rfl⟩⟩
      rw [hspan] at hle
      exact hle Submodule.mem_top
    obtain ⟨k, hk⟩ := hrad
    simpa only [one_pow] using hk
  have hone : (1 : R) ∈ Submodule.span R (Set.range fun c : Fin m => (f c) ^ N) := by
    rw [← Ideal.eq_top_iff_one]; exact hspanN
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hone
  obtain ⟨d, hd⟩ := hone
  have hdsum : ∑ c : Fin m, d c * (f c) ^ N = 1 := by
    have h1 : (d.sum fun c a => a • (f c) ^ N) = ∑ c : Fin m, d c * (f c) ^ N := by
      simp only [smul_eq_mul]
      exact Finsupp.sum_fintype d _ (fun _ => zero_mul _)
    exact h1.symm.trans hd
  let t : ∀ a : Fin m, sec (PrimeSpectrum.basicOpen (f a)) := fun a =>
    @IsLocalization.mk' R _ (Submonoid.powers (f a))
      (sec (PrimeSpectrum.basicOpen (f a))) _ (algR (f a)) (locR (f a))
      (∑ c : Fin m, d c * h' a c) ⟨(f a) ^ N, N, rfl⟩
  refine ⟨t, fun a b => ?_⟩
  let rab : R := f a * f b
  let Uab := PrimeSpectrum.basicOpen rab
  have hinj : Function.Injective (res (hbo (f a) (f b)).le) := by
    intro x y hxy
    have hback := congrArg (res (hbo (f a) (f b)).ge) hxy
    rw [res_comp _ _ x le_rfl, res_comp _ _ y le_rfl] at hback
    have hid : ∀ z, res (le_rfl : PrimeSpectrum.basicOpen (f a) ⊓ PrimeSpectrum.basicOpen (f b) ≤ _)
        z = z := fun z => by
      change (𝒪.map (𝟙 _)).hom z = z; rw [𝒪.map_id]; rfl
    rw [hid, hid] at hback
    exact hback
  apply hinj
  have hu : IsUnit (@algebraMap R _ _ _ (algR rab) (rab ^ N)) :=
    @IsLocalization.map_units R _ (Submonoid.powers rab) (sec Uab) _
      (algR rab) (locR rab) ⟨rab ^ N, N, rfl⟩
  apply hu.mul_left_cancel
  have hta : @algebraMap R _ _ _ (algR rab) (rab ^ N) *
      res (hbo (f a) (f b)).le (res inf_le_left (t a)) =
      @algebraMap R _ _ _ (algR rab) ((f b) ^ N * ∑ c : Fin m, d c * h' a c) := by
    have hle : Uab ≤ PrimeSpectrum.basicOpen (f a) := (hbo (f a) (f b)).le.trans inf_le_left
    have hspec : @algebraMap R _ _ _ (algR (f a)) ((f a) ^ N) * t a =
        @algebraMap R _ _ _ (algR (f a)) (∑ c : Fin m, d c * h' a c) :=
      @IsLocalization.mk'_spec' R _ (Submonoid.powers (f a)) _ _ (algR (f a)) (locR (f a))
        (∑ c : Fin m, d c * h' a c) ⟨(f a) ^ N, N, rfl⟩
    rw [res_comp _ _ (t a) hle, show rab ^ N = (f b) ^ N * (f a) ^ N by dsimp [rab]; ring,
      map_mul, mul_assoc, ← halg rab (f a) hle ((f a) ^ N), ← map_mul, hspec, halg, ← map_mul]
  have htb : @algebraMap R _ _ _ (algR rab) (rab ^ N) *
      res (hbo (f a) (f b)).le (res inf_le_right (t b)) =
      @algebraMap R _ _ _ (algR rab) ((f a) ^ N * ∑ c : Fin m, d c * h' b c) := by
    have hle : Uab ≤ PrimeSpectrum.basicOpen (f b) := (hbo (f a) (f b)).le.trans inf_le_right
    have hspec : @algebraMap R _ _ _ (algR (f b)) ((f b) ^ N) * t b =
        @algebraMap R _ _ _ (algR (f b)) (∑ c : Fin m, d c * h' b c) :=
      @IsLocalization.mk'_spec' R _ (Submonoid.powers (f b)) _ _ (algR (f b)) (locR (f b))
        (∑ c : Fin m, d c * h' b c) ⟨(f b) ^ N, N, rfl⟩
    rw [res_comp _ _ (t b) hle, show rab ^ N = (f a) ^ N * (f b) ^ N from mul_pow (f a) (f b) N,
      map_mul, mul_assoc, ← halg rab (f b) hle ((f b) ^ N), ← map_mul, hspec, halg, ← map_mul]
  have hgab : @algebraMap R _ _ _ (algR rab) (rab ^ N) * res (hbo (f a) (f b)).le (gsec a b) =
      @algebraMap R _ _ _ (algR rab) (h' a b) := by
    dsimp only [h', N, rab]
    rw [map_mul, hhnum a b, ← mul_assoc, ← map_mul, ← pow_add, add_comm]
  have hsub : res (hbo (f a) (f b)).le (res inf_le_left (t a) - res inf_le_right (t b)) =
      res (hbo (f a) (f b)).le (res inf_le_left (t a)) -
        res (hbo (f a) (f b)).le (res inf_le_right (t b)) := map_sub _ _ _
  exact (congrArg _ hsub).trans (by
    rw [mul_sub, hta, htb, hgab, ← map_sub]
    congr 1
    calc
      (f b) ^ N * ∑ c : Fin m, d c * h' a c - (f a) ^ N * ∑ c : Fin m, d c * h' b c
          = ∑ c : Fin m, d c * ((f b) ^ N * h' a c - (f a) ^ N * h' b c) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ c : Fin m, d c * ((f c) ^ N * h' a b) :=
            Finset.sum_congr rfl fun c _ => by rw [← hcocR a b c]; ring
      _ = (∑ c : Fin m, d c * (f c) ^ N) * h' a b := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun c _ => by ring
      _ = h' a b := by rw [hdsum, one_mul])

private lemma spec_structureSheaf_H1_subsingleton (R : Type u) [CommRing R] :
    Subsingleton (Sheaf.H.{u} (structureSheafAb (AlgebraicGeometry.Spec (.of R))) 1) := by
  let X : AlgebraicGeometry.Scheme.{u} := AlgebraicGeometry.Spec (.of R)
  let F := structureSheafAb X
  let S := injShortComplex F
  have hS := injShortComplex_shortExact F
  have _ : Injective S.X₂ := show Injective (Injective.under F) from inferInstance
  apply subsingleton_H1_of_g_top_surjective hS
  intro q
  have hloc := (TopCat.Presheaf.isLocallySurjective_iff S.g.hom).mp
    ((TopCat.Sheaf.isLocallySurjective_iff_epi S.g).mpr hS.epi_g) (⊤ : Opens X) q
  have hpt : ∀ x : PrimeSpectrum R, ∃ (r : R) (s : S.X₂.obj.obj (op (PrimeSpectrum.basicOpen r))),
      x ∈ PrimeSpectrum.basicOpen r ∧
        S.g.hom.app (op (PrimeSpectrum.basicOpen r)) s =
          S.X₃.obj.map (homOfLE le_top).op q := by
    intro x
    obtain ⟨W, _, ⟨sW, hsW⟩, hxW⟩ := hloc x trivial
    obtain ⟨V, ⟨r, rfl⟩, hxV, hVW⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hxW W.isOpen
    have hle : PrimeSpectrum.basicOpen r ≤ W := hVW
    refine ⟨r, S.X₂.obj.map (homOfLE hle).op sW, hxV, ?_⟩
    exact (nat_app_res S.g hle sW).trans
      ((congrArg (S.X₃.obj.map (homOfLE hle).op) hsW).trans (res_res S.X₃ hle le_top q))
  choose rfun sfun hrfun hsfun using hpt
  obtain ⟨pts, hcover⟩ := isCompact_univ.elim_finite_subcover
    (fun x : PrimeSpectrum R => (PrimeSpectrum.basicOpen (rfun x) : Set (PrimeSpectrum R)))
    (fun x => (PrimeSpectrum.basicOpen (rfun x)).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hrfun x⟩)
  let e : Fin pts.card ≃ pts := pts.equivFin.symm
  let f : Fin pts.card → R := fun a => rfun (e a).1
  let U : Fin pts.card → Opens (X : TopCat.{u}) := fun a => PrimeSpectrum.basicOpen (f a)
  let s : ∀ a : Fin pts.card, S.X₂.obj.obj (op (U a)) := fun a => sfun (e a).1
  have htop : (⊤ : Opens (X : TopCat.{u})) ≤ ⨆ a : Fin pts.card, U a := by
    intro x _
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨pts.equivFin ⟨y, hy⟩, by
      dsimp only [U, f, e]; rw [Equiv.symm_apply_apply]; exact hxy⟩
  have hspan : Ideal.span (Set.range f) = ⊤ := by
    by_contra hne
    obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal _ hne
    have hPprime : P.IsPrime := hPmax.isPrime
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp (htop (show (⟨P, hPprime⟩ : PrimeSpectrum R) ∈ (⊤ : Opens _)
      from trivial))
    exact ha (hle (Ideal.subset_span ⟨a, rfl⟩))
  have hdiff : ∀ a b : Fin pts.card,
      ∃ gab : F.obj.obj (op (U a ⊓ U b)),
        S.f.hom.app (op (U a ⊓ U b)) gab =
          S.X₂.obj.map (homOfLE inf_le_left).op (s a) -
            S.X₂.obj.map (homOfLE inf_le_right).op (s b) := by
    intro a b
    apply TopCat.Sheaf.sections_exact_of_left_exact (X := (X : TopCat.{u})) hS.1 hS.2
    rw [map_sub, nat_app_res S.g inf_le_left (s a), nat_app_res S.g inf_le_right (s b),
      hsfun (e a).1, hsfun (e b).1, res_res S.X₃, res_res S.X₃, sub_self]
  choose g hg using hdiff
  have hfinj : ∀ {Y : TopCat.{u}}
      {T : ShortComplex (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u})}
      (hT : T.ShortExact) (V : Opens Y), Function.Injective (T.f.hom.app (op V)) := by
    intro Y T hT V
    have _ : Mono T.f := hT.mono_f
    have _ : Mono T.f.hom := (Sheaf.Hom.mono_iff_presheaf_mono _ _ _).mp inferInstance
    have _ : Mono (T.f.hom.app (op V)) := (NatTrans.mono_iff_mono_app T.f.hom).mp inferInstance _
    exact (AddCommGrpCat.mono_iff_injective _).mp inferInstance
  have hcoc : ∀ a b c : Fin pts.card,
      F.obj.map (homOfLE (show U a ⊓ U b ⊓ U c ≤ U a ⊓ U b from inf_le_left)).op (g a b) +
      F.obj.map (homOfLE (show U a ⊓ U b ⊓ U c ≤ U b ⊓ U c from
        fun _ hx => ⟨hx.1.2, hx.2⟩)).op (g b c) =
      F.obj.map (homOfLE (show U a ⊓ U b ⊓ U c ≤ U a ⊓ U c from
        fun _ hx => ⟨hx.1.1, hx.2⟩)).op (g a c) := by
    intro a b c
    let W := U a ⊓ U b ⊓ U c
    apply hfinj hS W
    rw [map_add, nat_app_res S.f, nat_app_res S.f, nat_app_res S.f, hg a b, hg b c, hg a c,
      map_sub, map_sub, map_sub, res_res S.X₂, res_res S.X₂, res_res S.X₂,
      res_res S.X₂, res_res S.X₂, res_res S.X₂]
    abel
  obtain ⟨t, ht⟩ := spec_cech1_trivial f hspan F rfl U (fun _ => rfl) g hcoc
  let s' : ∀ a : Fin pts.card, S.X₂.obj.obj (op (U a)) := fun a =>
    s a - S.f.hom.app (op (U a)) (t a)
  have hcompat : ∀ a b : Fin pts.card,
      S.X₂.obj.map (homOfLE inf_le_left).op (s' a) =
        S.X₂.obj.map (homOfLE inf_le_right).op (s' b) := by
    intro a b
    dsimp only [s']
    rw [map_sub, map_sub, ← nat_app_res S.f inf_le_left (t a),
      ← nat_app_res S.f inf_le_right (t b)]
    have htf : S.f.hom.app (op (U a ⊓ U b))
        (F.obj.map (homOfLE inf_le_left).op (t a) -
          F.obj.map (homOfLE inf_le_right).op (t b)) =
        S.f.hom.app (op (U a ⊓ U b)) (g a b) :=
      congrArg (S.f.hom.app (op (U a ⊓ U b))) (ht a b)
    rw [map_sub, hg a b] at htf
    exact eq_of_sub_eq_zero (by
      have h0 := sub_eq_zero.mpr htf
      convert neg_eq_zero.mpr h0 using 1; abel)
  obtain ⟨sglob, hsglob, _⟩ := TopCat.Sheaf.existsUnique_gluing' (F := S.X₂) U (⊤ : Opens _)
    (fun a => homOfLE le_top) htop s' hcompat
  refine ⟨sglob, ?_⟩
  apply TopCat.Sheaf.eq_of_locally_eq' (F := S.X₃) U (⊤ : Opens _) (fun a => homOfLE le_top) htop
  intro a
  rw [← nat_app_res S.g le_top sglob, hsglob a]
  dsimp only [s']
  rw [map_sub, shortComplex_comp_apply_zero S (U a) (t a), sub_zero, hsfun (e a).1]

/-! ### Invariance of `Subsingleton (H^1)` under scheme isomorphism & 4-open Cech lemma -/

private noncomputable def pushforwardSheafEquiv {X Y : TopCat.{u}} (e : X ≅ Y) :
    Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u} ≌
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} where
  functor := TopCat.Sheaf.pushforward AddCommGrpCat.{u} e.inv
  inverse := TopCat.Sheaf.pushforward AddCommGrpCat.{u} e.hom
  unitIso := NatIso.ofComponents
    (fun F => (fullyFaithfulSheafToPresheaf _ _).preimageIso
      (NatIso.ofComponents
        (fun U => F.obj.mapIso (eqToIso (by
          ext y
          change e.hom (e.inv y) ∈ U.unop ↔ y ∈ U.unop
          have hy : e.hom (e.inv y) = y := ConcreteCategory.congr_hom e.inv_hom_id y
          rw [hy])).op)
        (fun {U V} i => by
          have hcomp : ∀ (a : U ⟶ (op ((Opens.map e.inv).obj ((Opens.map e.hom).obj U.unop))))
              (b : op ((Opens.map e.inv).obj ((Opens.map e.hom).obj U.unop)) ⟶
                op ((Opens.map e.inv).obj ((Opens.map e.hom).obj V.unop)))
              (c : V ⟶ op ((Opens.map e.inv).obj ((Opens.map e.hom).obj V.unop))),
              F.obj.map i ≫ F.obj.map c = F.obj.map a ≫ F.obj.map b := fun a b c => by
            rw [← F.obj.map_comp, ← F.obj.map_comp, Subsingleton.elim (i ≫ c) (a ≫ b)]
          exact hcomp _ _ _)))
    (fun φ => (fullyFaithfulSheafToPresheaf _ _).map_injective
      (NatTrans.ext (funext fun _ => (φ.hom.naturality _).symm)))
  counitIso := NatIso.ofComponents
    (fun F => (fullyFaithfulSheafToPresheaf _ _).preimageIso
      (NatIso.ofComponents
        (fun U => F.obj.mapIso (eqToIso (by
          ext x
          change e.inv (e.hom x) ∈ U.unop ↔ x ∈ U.unop
          have hx : e.inv (e.hom x) = x := ConcreteCategory.congr_hom e.hom_inv_id x
          rw [hx])).symm.op)
        (fun {U V} i => by
          have hcomp : ∀ (a : op ((Opens.map e.hom).obj ((Opens.map e.inv).obj U.unop)) ⟶
                op ((Opens.map e.hom).obj ((Opens.map e.inv).obj V.unop)))
              (b : op ((Opens.map e.hom).obj ((Opens.map e.inv).obj V.unop)) ⟶ V)
              (c : op ((Opens.map e.hom).obj ((Opens.map e.inv).obj U.unop)) ⟶ U),
              F.obj.map a ≫ F.obj.map b = F.obj.map c ≫ F.obj.map i := fun a b c => by
            rw [← F.obj.map_comp, ← F.obj.map_comp, Subsingleton.elim (a ≫ b) (c ≫ i)]
          exact hcomp _ _ _)))
    (fun φ => (fullyFaithfulSheafToPresheaf _ _).map_injective
      (NatTrans.ext (funext fun _ => (φ.hom.naturality _).symm)))
  functor_unitIso_comp F := by
    apply (fullyFaithfulSheafToPresheaf _ _).map_injective
    refine NatTrans.ext (funext fun U => ?_)
    have hcomp : ∀ {A B : (Opens Y)ᵒᵖ} (i : A ⟶ B) (j : B ⟶ A),
        F.obj.map i ≫ F.obj.map j = 𝟙 (F.obj.obj A) := fun {A _} i j => by
      rw [← F.obj.map_comp, Subsingleton.elim (i ≫ j) (𝟙 A), F.obj.map_id]
    exact hcomp (eqToIso _).op.hom ((Opens.map e.inv).op.map (eqToIso _).symm.op.hom)

private lemma subsingleton_H1_of_scheme_iso {X Y : AlgebraicGeometry.Scheme.{u}} (e : X ≅ Y)
    (hY : Subsingleton (Sheaf.H.{u} (structureSheafAb Y) 1)) :
    Subsingleton (Sheaf.H.{u} (structureSheafAb X) 1) := by
  let topIso : (X : TopCat.{u}) ≅ (Y : TopCat.{u}) := AlgebraicGeometry.Scheme.forgetToTop.mapIso e
  let shEq := pushforwardSheafEquiv topIso
  let FY := structureSheafAb Y
  let FX := structureSheafAb X
  let forg : CommRingCat.{u} ⥤ AddCommGrpCat.{u} :=
    (forget₂ CommRingCat.{u} RingCat.{u}).comp (forget₂ RingCat.{u} AddCommGrpCat.{u})
  let ringIso : (TopCat.Sheaf.pushforward CommRingCat.{u} topIso.inv).obj Y.sheaf ≅ X.sheaf :=
    (fullyFaithfulSheafToPresheaf _ _).preimageIso
      (NatIso.ofComponents
        (fun U =>
          let VY : Y.Opens := (Opens.map e.inv.base).obj U.unop
          have hle : U.unop ≤ (Opens.map e.hom.base).obj VY := fun x hx => by
            change e.inv.base (e.hom.base x) ∈ U.unop
            have h1 : e.inv.base (e.hom.base x) = x :=
              ConcreteCategory.congr_hom (topIso.hom_inv_id) x
            simpa [h1] using hx
          { hom := e.hom.appLE VY U.unop hle
            inv := e.inv.app U.unop
            hom_inv_id := by
              have h1 : (e.hom.app VY ≫ X.presheaf.map (homOfLE hle).op) ≫ e.inv.app U.unop =
                  (e.hom.app VY ≫ e.inv.app ((Opens.map e.hom.base).obj VY)) ≫
                    Y.presheaf.map ((Opens.map e.inv.base).map (homOfLE hle)).op := by
                rw [Category.assoc, e.inv.naturality, ← Category.assoc]; rfl
              have heqY : (Opens.map e.inv.base).obj ((Opens.map e.hom.base).obj VY) = VY :=
                TopologicalSpace.Opens.ext (Set.ext fun y =>
                  Iff.of_eq (congrArg (· ∈ (VY : Set Y))
                    (ConcreteCategory.congr_hom topIso.inv_hom_id y)))
              have h2 : e.hom.app VY ≫ e.inv.app ((Opens.map e.hom.base).obj VY) =
                  Y.presheaf.map (eqToHom heqY).op := by
                rw [← AlgebraicGeometry.Scheme.Hom.comp_app,
                  AlgebraicGeometry.Scheme.Hom.congr_app e.inv_hom_id VY,
                  AlgebraicGeometry.Scheme.Hom.id_app]
                exact (Category.id_comp (Y.presheaf.map _)).trans
                  (congrArg Y.presheaf.map (Subsingleton.elim _ _))
              change (e.hom.app VY ≫ X.presheaf.map (homOfLE hle).op) ≫ e.inv.app U.unop =
                𝟙 (Y.presheaf.obj (op VY))
              rw [h1, h2, ← Y.presheaf.map_comp]
              exact (congrArg Y.presheaf.map (Subsingleton.elim _ (𝟙 (op VY)))).trans
                (Y.presheaf.map_id _)
            inv_hom_id := by
              have heqX : (Opens.map e.hom.base).obj VY = U.unop :=
                TopologicalSpace.Opens.ext (Set.ext fun x =>
                  Iff.of_eq (congrArg (· ∈ (U.unop : Set X))
                    (ConcreteCategory.congr_hom topIso.hom_inv_id x)))
              have h2 : e.inv.app U.unop ≫ e.hom.app VY =
                  X.presheaf.map (eqToHom heqX).op := by
                rw [← AlgebraicGeometry.Scheme.Hom.comp_app,
                  AlgebraicGeometry.Scheme.Hom.congr_app e.hom_inv_id U.unop,
                  AlgebraicGeometry.Scheme.Hom.id_app]
                exact (Category.id_comp (X.presheaf.map _)).trans
                  (congrArg X.presheaf.map (Subsingleton.elim _ _))
              change e.inv.app U.unop ≫ (e.hom.app VY ≫ X.presheaf.map (homOfLE hle).op) =
                𝟙 (X.presheaf.obj (op U.unop))
              rw [← Category.assoc, h2, ← X.presheaf.map_comp]
              exact (congrArg X.presheaf.map (Subsingleton.elim _ (𝟙 (op U.unop)))).trans
                (X.presheaf.map_id _) })
        (fun {U V} i => by
          have hleU : U.unop ≤ (Opens.map e.hom.base).obj ((Opens.map e.inv.base).obj U.unop) :=
            fun x hx => by
              change e.inv.base (e.hom.base x) ∈ U.unop
              have h1 : e.inv.base (e.hom.base x) = x :=
                ConcreteCategory.congr_hom topIso.hom_inv_id x
              simpa [h1] using hx
          have hleV : V.unop ≤ (Opens.map e.hom.base).obj ((Opens.map e.inv.base).obj V.unop) :=
            fun x hx => by
              change e.inv.base (e.hom.base x) ∈ V.unop
              have h1 : e.inv.base (e.hom.base x) = x :=
                ConcreteCategory.congr_hom topIso.hom_inv_id x
              simpa [h1] using hx
          change Y.presheaf.map ((Opens.map e.inv.base).map i.unop).op ≫
              (e.hom.app _ ≫ X.presheaf.map (homOfLE hleV).op) =
            (e.hom.app _ ≫ X.presheaf.map (homOfLE hleU).op) ≫ X.presheaf.map i
          rw [← Category.assoc, e.hom.naturality, Category.assoc, Category.assoc,
            ← X.presheaf.map_comp, ← X.presheaf.map_comp]
          exact congrArg (fun φ => e.hom.app _ ≫ X.presheaf.map φ) (Subsingleton.elim _ _)))
  let isoF : shEq.functor.obj FY ≅ FX :=
    (fullyFaithfulSheafToPresheaf _ _).preimageIso
      (NatIso.ofComponents
        (fun U => forg.mapIso (((sheafToPresheaf _ _).mapIso ringIso).app U))
        (fun {U V} i =>
          (forg.map_comp _ _).symm.trans
            ((congrArg forg.map (ringIso.hom.hom.naturality i)).trans (forg.map_comp _ _))))
  let SY := injShortComplex FY
  have hSY := injShortComplex_shortExact FY
  have _ : Injective SY.X₂ := show Injective (Injective.under FY) from inferInstance
  let SX := SY.map shEq.functor
  have hSX : SX.ShortExact := hSY.map_of_exact shEq.functor
  have _ : Injective SX.X₂ := (shEq.map_injective_iff SY.X₂).mpr inferInstance
  have hsurjY := g_top_surjective_of_subsingleton_H1 hSY hY
  have hH1_SX : Subsingleton (Sheaf.H.{u} SX.X₁ 1) :=
    subsingleton_H1_of_g_top_surjective hSX fun s => by
      obtain ⟨t, ht⟩ := hsurjY s
      exact ⟨t, ht⟩
  refine subsingleton_of_forall_eq 0 fun ξ => ?_
  have hinv : Sheaf.H.map isoF.inv 1 ξ = 0 := hH1_SX.elim _ _
  have hback := congrArg (Sheaf.H.map isoF.hom 1) hinv
  rw [map_zero, ← Sheaf.H.map_comp_apply, isoF.inv_hom_id, Sheaf.H.map_id_apply] at hback
  exact hback

private lemma flasque_cech1_four {X : TopCat.{u}}
    (J : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (hfl : TopCat.Sheaf.IsFlasque (X := X) J)
    (V : Fin 4 → Opens X)
    (z : ∀ a b : Fin 4, J.obj.obj (op (V a ⊓ V b)))
    (hanti : ∀ a : Fin 4, z a a = 0)
    (hcoc : ∀ a b c : Fin 4,
      J.obj.map (homOfLE (fun _ hx => ⟨hx.1.2, hx.2⟩ : V a ⊓ V b ⊓ V c ≤ V b ⊓ V c)).op (z b c) -
      J.obj.map (homOfLE (fun _ hx => ⟨hx.1.1, hx.2⟩ : V a ⊓ V b ⊓ V c ≤ V a ⊓ V c)).op (z a c) +
      J.obj.map (homOfLE (inf_le_left : V a ⊓ V b ⊓ V c ≤ V a ⊓ V b)).op (z a b) = 0) :
    ∃ j : ∀ a : Fin 4, J.obj.obj (op (V a)),
      ∀ a b : Fin 4, a < b →
        J.obj.map (homOfLE inf_le_right).op (j b) -
        J.obj.map (homOfLE inf_le_left).op (j a) = z a b := by
  have _ : TopCat.Sheaf.IsFlasque (X := X) J := hfl
  have ext_sec : ∀ {A B : Opens X} (h : A ≤ B) (s : J.obj.obj (op A)),
      ∃ t : J.obj.obj (op B), J.obj.map (homOfLE h).op t = s := fun h s =>
    (AddCommGrpCat.epi_iff_surjective (J.obj.map (homOfLE h).op)).mp
      (@TopCat.Presheaf.IsFlasque.epi _ _ _ _ hfl _ _ (homOfLE h).op) s
  have res_comp : ∀ {A B C : Opens X} (h1 : A ≤ B) (h2 : B ≤ C) (s : J.obj.obj (op C)),
      J.obj.map (homOfLE h1).op (J.obj.map (homOfLE h2).op s) =
        J.obj.map (homOfLE (h1.trans h2)).op s := fun h1 h2 s => res_res J h1 h2 s
  let j0 : J.obj.obj (op (V 0)) := 0
  obtain ⟨j1, hj1⟩ := ext_sec (inf_le_right : V 0 ⊓ V 1 ≤ V 1) (z 0 1)
  -- Glue on (V 0 ⊓ V 2) ⊔ (V 1 ⊓ V 2) and extend to V 2
  let W2 : Fin 2 → Opens X := ![V 0 ⊓ V 2, V 1 ⊓ V 2]
  let sf2 : ∀ i : Fin 2, J.obj.obj (op (W2 i))
    | 0 => z 0 2
    | 1 => J.obj.map (homOfLE (inf_le_left : V 1 ⊓ V 2 ≤ V 1)).op j1 + z 1 2
  have hsymm : ∀ {A B : Opens X} {sa : J.obj.obj (op A)} {sb : J.obj.obj (op B)},
      J.obj.map (homOfLE (inf_le_left : A ⊓ B ≤ A)).op sa =
        J.obj.map (homOfLE (inf_le_right : A ⊓ B ≤ B)).op sb →
      J.obj.map (homOfLE (inf_le_left : B ⊓ A ≤ B)).op sb =
        J.obj.map (homOfLE (inf_le_right : B ⊓ A ≤ A)).op sa := by
    intro A B sa sb heq
    have hsw : B ⊓ A ≤ A ⊓ B := fun _ hx => ⟨hx.2, hx.1⟩
    have hc := congrArg (J.obj.map (homOfLE hsw).op) heq
    rw [res_res' J hsw inf_le_left sa inf_le_right,
      res_res' J hsw inf_le_right sb inf_le_left] at hc
    exact hc.symm
  have hcomp2 : ∀ a b : Fin 2,
      J.obj.map (homOfLE inf_le_left).op (sf2 a) =
        J.obj.map (homOfLE inf_le_right).op (sf2 b) := by
    have h01w : J.obj.map (homOfLE (inf_le_left : W2 0 ⊓ W2 1 ≤ W2 0)).op (sf2 0) =
        J.obj.map (homOfLE (inf_le_right : W2 0 ⊓ W2 1 ≤ W2 1)).op (sf2 1) := by
      let T := W2 0 ⊓ W2 1
      have hle : T ≤ V 0 ⊓ V 1 ⊓ V 2 := fun _ hx => ⟨⟨hx.1.1, hx.2.1⟩, hx.1.2⟩
      have h23 : V 0 ⊓ V 1 ⊓ V 2 ≤ V 1 ⊓ V 2 := fun _ hx => ⟨hx.1.2, hx.2⟩
      have h13 : V 0 ⊓ V 1 ⊓ V 2 ≤ V 0 ⊓ V 2 := fun _ hx => ⟨hx.1.1, hx.2⟩
      have h12 : V 0 ⊓ V 1 ⊓ V 2 ≤ V 0 ⊓ V 1 := inf_le_left
      have hc := congrArg (J.obj.map (homOfLE hle).op) (hcoc 0 1 2)
      rw [map_add, map_sub, map_zero,
        res_res' J hle h23 (z 1 2) (inf_le_right : T ≤ V 1 ⊓ V 2),
        res_res' J hle h13 (z 0 2) (inf_le_left : T ≤ V 0 ⊓ V 2),
        res_res' J hle h12 (z 0 1) (hle.trans h12)] at hc
      have hr1 : T ≤ V 1 ⊓ V 2 := inf_le_right
      have hl02 : T ≤ V 0 ⊓ V 2 := inf_le_left
      have hl1 : V 1 ⊓ V 2 ≤ V 1 := inf_le_left
      have h12' : T ≤ V 0 ⊓ V 1 := hle.trans h12
      change J.obj.map (homOfLE hl02).op (z 0 2) =
        J.obj.map (homOfLE hr1).op (J.obj.map (homOfLE hl1).op j1 + z 1 2)
      have hj1' : J.obj.map (homOfLE hr1).op (J.obj.map (homOfLE hl1).op j1) =
          J.obj.map (homOfLE h12').op (z 0 1) := by
        have hT1 : T ≤ V 1 := fun _ hx => hx.2.1
        have hr01 : V 0 ⊓ V 1 ≤ V 1 := inf_le_right
        rw [res_res' J hr1 hl1 j1 hT1, ← hj1, res_res' J h12' hr01 j1 hT1]
      rw [map_add, hj1']
      have hc' : J.obj.map (homOfLE hr1).op (z 1 2) -
          J.obj.map (homOfLE hl02).op (z 0 2) +
          J.obj.map (homOfLE h12').op (z 0 1) = 0 := hc
      exact eq_of_sub_eq_zero (by
        have : J.obj.map (homOfLE hl02).op (z 0 2) -
            (J.obj.map (homOfLE h12').op (z 0 1) + J.obj.map (homOfLE hr1).op (z 1 2)) =
            -(J.obj.map (homOfLE hr1).op (z 1 2) - J.obj.map (homOfLE hl02).op (z 0 2) +
              J.obj.map (homOfLE h12').op (z 0 1)) := by abel
        rw [this, hc', neg_zero])
    intro a b
    fin_cases a <;> fin_cases b
    · rfl
    · exact h01w
    · exact hsymm h01w
    · rfl
  obtain ⟨s2, hs2, _⟩ := TopCat.Sheaf.existsUnique_gluing (F := J) W2 sf2 hcomp2
  have hW2le : iSup W2 ≤ V 2 := iSup_le fun i => by fin_cases i <;> exact inf_le_right
  obtain ⟨j2, hj2⟩ := ext_sec hW2le s2
  have hj2_0 : J.obj.map (homOfLE (inf_le_right : V 0 ⊓ V 2 ≤ V 2)).op j2 = z 0 2 := by
    have h0 : J.obj.map (homOfLE (le_iSup W2 0)).op s2 = z 0 2 := hs2 0
    rw [← hj2] at h0; exact (res_res_eq J j2 inf_le_right).symm.trans h0
  have hj2_1 : J.obj.map (homOfLE (inf_le_right : V 1 ⊓ V 2 ≤ V 2)).op j2 =
      J.obj.map (homOfLE inf_le_left).op j1 + z 1 2 := by
    have h1 : J.obj.map (homOfLE (le_iSup W2 1)).op s2 = _ := hs2 1
    rw [← hj2] at h1; exact (res_res_eq J j2 inf_le_right).symm.trans h1
  -- Glue on (V 0 ⊓ V 3) ⊔ (V 1 ⊓ V 3) ⊔ (V 2 ⊓ V 3) and extend to V 3
  let W3 : Fin 3 → Opens X := ![V 0 ⊓ V 3, V 1 ⊓ V 3, V 2 ⊓ V 3]
  let sf3 : ∀ i : Fin 3, J.obj.obj (op (W3 i))
    | 0 => z 0 3
    | 1 => J.obj.map (homOfLE inf_le_left).op j1 + z 1 3
    | 2 => J.obj.map (homOfLE inf_le_left).op j2 + z 2 3
  have hstep : ∀ (a b : Fin 4) (ja : J.obj.obj (op (V a))) (jb : J.obj.obj (op (V b))),
      J.obj.map (homOfLE inf_le_right).op jb - J.obj.map (homOfLE inf_le_left).op ja = z a b →
      J.obj.map (homOfLE (inf_le_left : (V a ⊓ V 3) ⊓ (V b ⊓ V 3) ≤ V a ⊓ V 3)).op
        (J.obj.map (homOfLE inf_le_left).op ja + z a 3) =
      J.obj.map (homOfLE (inf_le_right : (V a ⊓ V 3) ⊓ (V b ⊓ V 3) ≤ V b ⊓ V 3)).op
        (J.obj.map (homOfLE inf_le_left).op jb + z b 3) := by
    intro a b ja jb hjab
    let T := (V a ⊓ V 3) ⊓ (V b ⊓ V 3)
    have hle : T ≤ V a ⊓ V b ⊓ V 3 := fun _ hx => ⟨⟨hx.1.1, hx.2.1⟩, hx.1.2⟩
    have hsuble : T ≤ V a ⊓ V b := fun _ hx => ⟨hx.1.1, hx.2.1⟩
    have h23 : V a ⊓ V b ⊓ V 3 ≤ V b ⊓ V 3 := fun _ hx => ⟨hx.1.2, hx.2⟩
    have h13 : V a ⊓ V b ⊓ V 3 ≤ V a ⊓ V 3 := fun _ hx => ⟨hx.1.1, hx.2⟩
    have hc := congrArg (J.obj.map (homOfLE hle).op) (hcoc a b 3)
    rw [map_add, map_sub, map_zero,
      res_res' J hle h23 (z b 3) inf_le_right,
      res_res' J hle h13 (z a 3) inf_le_left,
      res_res' J hle inf_le_left (z a b) hsuble] at hc
    have hsub := congrArg (J.obj.map (homOfLE hsuble).op) hjab
    have ha1 : T ≤ V a := fun _ hx => hx.1.1
    have hb1 : T ≤ V b := fun _ hx => hx.2.1
    rw [map_sub, res_res' J hsuble inf_le_right jb hb1,
      res_res' J hsuble inf_le_left ja ha1] at hsub
    rw [map_add, map_add, res_res' J inf_le_left inf_le_left ja ha1,
      res_res' J inf_le_right inf_le_left jb hb1]
    apply eq_of_sub_eq_zero
    rw [← hsub] at hc
    convert neg_eq_zero.mpr hc using 1; abel
  have h01 : J.obj.map (homOfLE inf_le_right).op j1 -
      J.obj.map (homOfLE inf_le_left).op j0 = z 0 1 := by simp [j0, hj1]
  have h02 : J.obj.map (homOfLE inf_le_right).op j2 -
      J.obj.map (homOfLE inf_le_left).op j0 = z 0 2 := by simp [j0, hj2_0]
  have h12 : J.obj.map (homOfLE inf_le_right).op j2 -
      J.obj.map (homOfLE inf_le_left).op j1 = z 1 2 := by rw [hj2_1]; abel
  have hcomp3 : ∀ a b : Fin 3,
      J.obj.map (homOfLE inf_le_left).op (sf3 a) =
        J.obj.map (homOfLE inf_le_right).op (sf3 b) := by
    have s01 : J.obj.map (homOfLE (inf_le_left : W3 0 ⊓ W3 1 ≤ W3 0)).op (sf3 0) =
        J.obj.map (homOfLE (inf_le_right : W3 0 ⊓ W3 1 ≤ W3 1)).op (sf3 1) := by
      have h := hstep 0 1 j0 j1 h01
      simp only [j0, map_zero, zero_add] at h; exact h
    have s02 : J.obj.map (homOfLE (inf_le_left : W3 0 ⊓ W3 2 ≤ W3 0)).op (sf3 0) =
        J.obj.map (homOfLE (inf_le_right : W3 0 ⊓ W3 2 ≤ W3 2)).op (sf3 2) := by
      have h := hstep 0 2 j0 j2 h02
      simp only [j0, map_zero, zero_add] at h; exact h
    have s12 : J.obj.map (homOfLE (inf_le_left : W3 1 ⊓ W3 2 ≤ W3 1)).op (sf3 1) =
        J.obj.map (homOfLE (inf_le_right : W3 1 ⊓ W3 2 ≤ W3 2)).op (sf3 2) :=
      hstep 1 2 j1 j2 h12
    intro a b
    have _ := hanti
    fin_cases a <;> fin_cases b
    · rfl
    · exact s01
    · exact s02
    · exact hsymm s01
    · rfl
    · exact s12
    · exact hsymm s02
    · exact hsymm s12
    · rfl
  obtain ⟨s3, hs3, _⟩ := TopCat.Sheaf.existsUnique_gluing (F := J) W3 sf3 hcomp3
  have hW3le : iSup W3 ≤ V 3 := iSup_le fun i => by fin_cases i <;> exact inf_le_right
  obtain ⟨j3, hj3⟩ := ext_sec hW3le s3
  have hj3_0 : J.obj.map (homOfLE (inf_le_right : V 0 ⊓ V 3 ≤ V 3)).op j3 = z 0 3 := by
    have h0 : J.obj.map (homOfLE (le_iSup W3 0)).op s3 = z 0 3 := hs3 0
    rw [← hj3] at h0; exact (res_res_eq J j3 inf_le_right).symm.trans h0
  have hj3_1 : J.obj.map (homOfLE (inf_le_right : V 1 ⊓ V 3 ≤ V 3)).op j3 =
      J.obj.map (homOfLE inf_le_left).op j1 + z 1 3 := by
    have h1 : J.obj.map (homOfLE (le_iSup W3 1)).op s3 = _ := hs3 1
    rw [← hj3] at h1; exact (res_res_eq J j3 inf_le_right).symm.trans h1
  have hj3_2 : J.obj.map (homOfLE (inf_le_right : V 2 ⊓ V 3 ≤ V 3)).op j3 =
      J.obj.map (homOfLE inf_le_left).op j2 + z 2 3 := by
    have h2 : J.obj.map (homOfLE (le_iSup W3 2)).op s3 = _ := hs3 2
    rw [← hj3] at h2; exact (res_res_eq J j3 inf_le_right).symm.trans h2
  let jAll : ∀ a : Fin 4, J.obj.obj (op (V a))
    | 0 => j0
    | 1 => j1
    | 2 => j2
    | 3 => j3
  refine ⟨jAll, ?_⟩
  intro a b hab
  have hlt : a.1 < b.1 := hab
  fin_cases a <;> fin_cases b <;> (dsimp only at hlt; try omega)
  · exact h01
  · exact h02
  · change J.obj.map (homOfLE (inf_le_right : V 0 ⊓ V 3 ≤ V 3)).op j3 -
        J.obj.map (homOfLE (inf_le_left : V 0 ⊓ V 3 ≤ V 0)).op j0 = z 0 3
    rw [hj3_0, map_zero, sub_zero]
  · exact h12
  · exact sub_eq_of_eq_add (hj3_1.trans (add_comm _ _))
  · exact sub_eq_of_eq_add (hj3_2.trans (add_comm _ _))

private lemma cech1_zero_of_subsingleton_H1 {X : TopCat.{u}}
    (Q : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (hQ : Subsingleton (Sheaf.H.{u} Q 1))
    (V : Fin 4 → Opens X) (hcov : (⊤ : Opens X) ≤ ⨆ a, V a)
    (q : ∀ a b : Fin 4, Q.obj.obj (op (V a ⊓ V b)))
    (hanti : ∀ a : Fin 4, q a a = 0)
    (hcoc : ∀ a b c : Fin 4,
      Q.obj.map (homOfLE (fun _ hx => ⟨hx.1.2, hx.2⟩ : V a ⊓ V b ⊓ V c ≤ V b ⊓ V c)).op (q b c) -
      Q.obj.map (homOfLE (fun _ hx => ⟨hx.1.1, hx.2⟩ : V a ⊓ V b ⊓ V c ≤ V a ⊓ V c)).op (q a c) +
      Q.obj.map (homOfLE (inf_le_left : V a ⊓ V b ⊓ V c ≤ V a ⊓ V b)).op (q a b) = 0) :
    ∃ qa : ∀ a : Fin 4, Q.obj.obj (op (V a)),
      ∀ a b : Fin 4, a < b →
        Q.obj.map (homOfLE inf_le_right).op (qa b) -
        Q.obj.map (homOfLE inf_le_left).op (qa a) = q a b := by
  let S := injShortComplex Q
  have hS := injShortComplex_shortExact Q
  have _ : Injective S.X₂ := show Injective (Injective.under Q) from inferInstance
  have hfl : TopCat.Sheaf.IsFlasque (X := X) S.X₂ := isFlasque_of_injective S.X₂
  let z : ∀ a b : Fin 4, S.X₂.obj.obj (op (V a ⊓ V b)) := fun a b =>
    S.f.hom.app (op (V a ⊓ V b)) (q a b)
  have natf : ∀ {A B : Opens X} (h : A ≤ B) (s : Q.obj.obj (op B)),
      S.X₂.obj.map (homOfLE h).op (S.f.hom.app (op B) s) =
        S.f.hom.app (op A) (Q.obj.map (homOfLE h).op s) := fun h s => (nat_app_res S.f h s).symm
  obtain ⟨j, hj⟩ := flasque_cech1_four S.X₂ hfl V z
    (fun a => by dsimp only [z]; rw [hanti a, map_zero])
    (fun a b c => by
      dsimp only [z]
      have n1 := (nat_app_res S.f (fun _ hx => ⟨hx.1.2, hx.2⟩ :
        V a ⊓ V b ⊓ V c ≤ V b ⊓ V c) (q b c)).symm
      have n2 := (nat_app_res S.f (fun _ hx => ⟨hx.1.1, hx.2⟩ :
        V a ⊓ V b ⊓ V c ≤ V a ⊓ V c) (q a c)).symm
      have n3 := (nat_app_res S.f (inf_le_left :
        V a ⊓ V b ⊓ V c ≤ V a ⊓ V b) (q a b)).symm
      rw [n1, n2, n3, ← map_sub, ← map_add, hcoc a b c, map_zero])
  let r : ∀ a : Fin 4, S.X₃.obj.obj (op (V a)) := fun a => S.g.hom.app (op (V a)) (j a)
  have natg : ∀ {A B : Opens X} (h : A ≤ B) (s : S.X₂.obj.obj (op B)),
      S.X₃.obj.map (homOfLE h).op (S.g.hom.app (op B) s) =
        S.g.hom.app (op A) (S.X₂.obj.map (homOfLE h).op s) := fun h s => (nat_app_res S.g h s).symm
  have hrlt : ∀ a b : Fin 4, a < b →
      S.X₃.obj.map (homOfLE inf_le_left).op (r a) =
        S.X₃.obj.map (homOfLE inf_le_right).op (r b) := by
    intro a b hab
    dsimp only [r]
    rw [natg, natg]
    apply eq_of_sub_eq_zero
    rw [← neg_eq_zero, neg_sub, ← map_sub, hj a b hab]
    dsimp only [z]
    exact shortComplex_comp_apply_zero S (V a ⊓ V b) (q a b)
  have hrcomp : ∀ a b : Fin 4,
      S.X₃.obj.map (homOfLE inf_le_left).op (r a) =
        S.X₃.obj.map (homOfLE inf_le_right).op (r b) := by
    intro a b
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact hrlt a b hab
    · rfl
    · have hsw : V a ⊓ V b ≤ V b ⊓ V a := fun _ hx => ⟨hx.2, hx.1⟩
      have hc := congrArg (S.X₃.obj.map (homOfLE hsw).op) (hrlt b a hba)
      rw [res_res' S.X₃ hsw inf_le_left (r b) inf_le_right,
        res_res' S.X₃ hsw inf_le_right (r a) inf_le_left] at hc
      exact hc.symm
  obtain ⟨rglob, hrglob, _⟩ := TopCat.Sheaf.existsUnique_gluing' (F := S.X₃) V (⊤ : Opens X)
    (fun _ => homOfLE le_top) hcov r hrcomp
  obtain ⟨jglob, hjglob⟩ := g_top_surjective_of_subsingleton_H1 hS hQ rglob
  have hqa : ∀ a : Fin 4, ∃ qa : Q.obj.obj (op (V a)),
      S.f.hom.app (op (V a)) qa = j a - S.X₂.obj.map (homOfLE le_top).op jglob := by
    intro a
    apply TopCat.Sheaf.sections_exact_of_left_exact (X := X) hS.1 hS.2
    rw [map_sub, ← natg, hjglob, hrglob a, sub_self]
  choose qa hqa using hqa
  have hfinj : ∀ U : Opens X, Function.Injective (S.f.hom.app (op U)) := by
    intro U
    have _ : Mono S.f := hS.mono_f
    have _ : Mono S.f.hom := (Sheaf.Hom.mono_iff_presheaf_mono _ _ _).mp inferInstance
    have _ : Mono (S.f.hom.app (op U)) := (NatTrans.mono_iff_mono_app S.f.hom).mp inferInstance _
    exact (AddCommGrpCat.mono_iff_injective _).mp inferInstance
  refine ⟨qa, fun a b hab => ?_⟩
  apply hfinj (V a ⊓ V b)
  change S.f.hom.app (op (V a ⊓ V b)) (Q.obj.map (homOfLE inf_le_right).op (qa b) -
      Q.obj.map (homOfLE inf_le_left).op (qa a)) = z a b
  rw [map_sub, nat_app_res S.f _ (qa b), nat_app_res S.f _ (qa a), hqa b, hqa a,
    map_sub, map_sub, res_res' S.X₂ _ _ jglob le_top, res_res' S.X₂ _ _ jglob le_top,
    sub_sub_sub_cancel_right]
  exact hj a b hab

private lemma cech2_flasque_lift {X : TopCat.{u}}
    (S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}))
    (hfl2 : TopCat.Sheaf.IsFlasque (X := X) S.X₂)
    (V : Fin 4 → Opens X)
    (c123 : S.X₁.obj.obj (op (V 1 ⊓ V 2 ⊓ V 3)))
    (c023 : S.X₁.obj.obj (op (V 0 ⊓ V 2 ⊓ V 3)))
    (c013 : S.X₁.obj.obj (op (V 0 ⊓ V 1 ⊓ V 3)))
    (c012 : S.X₁.obj.obj (op (V 0 ⊓ V 1 ⊓ V 2)))
    (hcoc :
      let W := V 0 ⊓ V 1 ⊓ V 2 ⊓ V 3
      S.X₁.obj.map
        (homOfLE (fun _ hx => ⟨⟨hx.1.1.2, hx.1.2⟩, hx.2⟩ : W ≤ V 1 ⊓ V 2 ⊓ V 3)).op c123 -
      S.X₁.obj.map
        (homOfLE (fun _ hx => ⟨⟨hx.1.1.1, hx.1.2⟩, hx.2⟩ : W ≤ V 0 ⊓ V 2 ⊓ V 3)).op c023 +
      S.X₁.obj.map
        (homOfLE (fun _ hx => ⟨⟨hx.1.1.1, hx.1.1.2⟩, hx.2⟩ : W ≤ V 0 ⊓ V 1 ⊓ V 3)).op c013 -
      S.X₁.obj.map
        (homOfLE (inf_le_left : W ≤ V 0 ⊓ V 1 ⊓ V 2)).op c012 = 0) :
    ∃ (xpair : ∀ a b : Fin 4, S.X₂.obj.obj (op (V a ⊓ V b))),
      (∀ b : Fin 4, xpair 0 b = 0) ∧
      S.X₂.obj.map (homOfLE (fun _ hx => ⟨hx.1.2, hx.2⟩ : V 0 ⊓ V 2 ⊓ V 3 ≤ V 2 ⊓ V 3)).op
        (xpair 2 3) = S.f.hom.app _ c023 ∧
      (∀ a : Fin 4, S.g.hom.app (op (V a ⊓ V a)) (xpair a a) = 0) ∧
      (∀ a b c : Fin 4,
        S.X₃.obj.map
          (homOfLE (fun _ hx => ⟨hx.1.2, hx.2⟩ : V a ⊓ V b ⊓ V c ≤ V b ⊓ V c)).op
          (S.g.hom.app _ (xpair b c)) -
        S.X₃.obj.map
          (homOfLE (fun _ hx => ⟨hx.1.1, hx.2⟩ : V a ⊓ V b ⊓ V c ≤ V a ⊓ V c)).op
          (S.g.hom.app _ (xpair a c)) +
        S.X₃.obj.map
          (homOfLE (inf_le_left : V a ⊓ V b ⊓ V c ≤ V a ⊓ V b)).op
          (S.g.hom.app _ (xpair a b)) = 0) := by
  let F := S.X₁
  have ext2 : ∀ {A B : Opens X} (h : A ≤ B) (s : S.X₂.obj.obj (op A)),
      ∃ t : S.X₂.obj.obj (op B), S.X₂.obj.map (homOfLE h).op t = s := fun h s =>
    (AddCommGrpCat.epi_iff_surjective (S.X₂.obj.map (homOfLE h).op)).mp
      (@TopCat.Presheaf.IsFlasque.epi _ _ _ _ hfl2 _ _ (homOfLE h).op) s
  have natf : ∀ {A B : Opens X} (h : A ≤ B) (s : F.obj.obj (op B)),
      S.X₂.obj.map (homOfLE h).op (S.f.hom.app (op B) s) =
        S.f.hom.app (op A) (F.obj.map (homOfLE h).op s) := fun h s => (nat_app_res S.f h s).symm
  have natg : ∀ {A B : Opens X} (h : A ≤ B) (s : S.X₂.obj.obj (op B)),
      S.X₃.obj.map (homOfLE h).op (S.g.hom.app (op B) s) =
        S.g.hom.app (op A) (S.X₂.obj.map (homOfLE h).op s) := fun h s => (nat_app_res S.g h s).symm
  obtain ⟨x12, hx12⟩ := ext2 (show V 0 ⊓ V 1 ⊓ V 2 ≤ V 1 ⊓ V 2 from fun _ hx => ⟨hx.1.2, hx.2⟩)
    (S.f.hom.app _ c012)
  obtain ⟨x13, hx13⟩ := ext2 (show V 0 ⊓ V 1 ⊓ V 3 ≤ V 1 ⊓ V 3 from fun _ hx => ⟨hx.1.2, hx.2⟩)
    (S.f.hom.app _ c013)
  let W23 : Fin 2 → Opens X := ![V 0 ⊓ V 2 ⊓ V 3, V 1 ⊓ V 2 ⊓ V 3]
  let sf23 : ∀ i : Fin 2, S.X₂.obj.obj (op (W23 i))
    | 0 => S.f.hom.app _ c023
    | 1 => S.f.hom.app _ c123 +
        S.X₂.obj.map
          (homOfLE (fun _ hx => ⟨hx.1.1, hx.2⟩ : V 1 ⊓ V 2 ⊓ V 3 ≤ V 1 ⊓ V 3)).op x13 -
        S.X₂.obj.map (homOfLE (inf_le_left : V 1 ⊓ V 2 ⊓ V 3 ≤ V 1 ⊓ V 2)).op x12
  have hcomp23 : ∀ a b : Fin 2,
      S.X₂.obj.map (homOfLE inf_le_left).op (sf23 a) =
        S.X₂.obj.map (homOfLE inf_le_right).op (sf23 b) := by
    intro a b
    have h01 : S.X₂.obj.map (homOfLE (inf_le_left : W23 0 ⊓ W23 1 ≤ W23 0)).op (sf23 0) =
        S.X₂.obj.map (homOfLE (inf_le_right : W23 0 ⊓ W23 1 ≤ W23 1)).op (sf23 1) := by
      let T := W23 0 ⊓ W23 1
      have hTW : T ≤ V 0 ⊓ V 1 ⊓ V 2 ⊓ V 3 :=
        fun _ hx => ⟨⟨⟨hx.1.1.1, hx.2.1.1⟩, hx.1.1.2⟩, hx.1.2⟩
      have hT13 : T ≤ V 1 ⊓ V 3 := fun _ hx => ⟨hx.2.1.1, hx.2.2⟩
      have hT12 : T ≤ V 1 ⊓ V 2 := fun _ hx => ⟨hx.2.1.1, hx.2.1.2⟩
      have hT013 : T ≤ V 0 ⊓ V 1 ⊓ V 3 := fun _ hx => ⟨⟨hx.1.1.1, hx.2.1.1⟩, hx.1.2⟩
      have hT012 : T ≤ V 0 ⊓ V 1 ⊓ V 2 := fun _ hx => ⟨⟨hx.1.1.1, hx.2.1.1⟩, hx.1.1.2⟩
      have h13 : V 1 ⊓ V 2 ⊓ V 3 ≤ V 1 ⊓ V 3 := fun _ hx => ⟨hx.1.1, hx.2⟩
      have h12 : V 1 ⊓ V 2 ⊓ V 3 ≤ V 1 ⊓ V 2 := inf_le_left
      have hTl : T ≤ V 0 ⊓ V 2 ⊓ V 3 := inf_le_left
      have hTr : T ≤ V 1 ⊓ V 2 ⊓ V 3 := inf_le_right
      change S.X₂.obj.map (homOfLE hTl).op (S.f.hom.app (op (V 0 ⊓ V 2 ⊓ V 3)) c023) =
        S.X₂.obj.map (homOfLE hTr).op
          (S.f.hom.app (op (V 1 ⊓ V 2 ⊓ V 3)) c123 +
            S.X₂.obj.map (homOfLE h13).op x13 -
            S.X₂.obj.map (homOfLE h12).op x12)
      rw [map_sub, map_add,
        res_res' S.X₂ hTr h13 x13 hT13,
        res_res' S.X₂ hTr h12 x12 hT12,
        natf hTl c023, natf hTr c123]
      have e13 : S.X₂.obj.map (homOfLE hT13).op x13 =
          S.f.hom.app (op T) (F.obj.map (homOfLE hT013).op c013) := by
        have h013 : V 0 ⊓ V 1 ⊓ V 3 ≤ V 1 ⊓ V 3 := fun _ hx => ⟨hx.1.2, hx.2⟩
        rw [← natf hT013 c013, ← hx13, res_res' S.X₂ hT013 h013 x13 hT13]
      have e12 : S.X₂.obj.map (homOfLE hT12).op x12 =
          S.f.hom.app (op T) (F.obj.map (homOfLE hT012).op c012) := by
        have h012 : V 0 ⊓ V 1 ⊓ V 2 ≤ V 1 ⊓ V 2 := fun _ hx => ⟨hx.1.2, hx.2⟩
        rw [← natf hT012 c012, ← hx12, res_res' S.X₂ hT012 h012 x12 hT12]
      rw [e13, e12, ← map_add, ← map_sub]
      congr 1
      have hw123 : V 0 ⊓ V 1 ⊓ V 2 ⊓ V 3 ≤ V 1 ⊓ V 2 ⊓ V 3 :=
        fun _ hx => ⟨⟨hx.1.1.2, hx.1.2⟩, hx.2⟩
      have hw023 : V 0 ⊓ V 1 ⊓ V 2 ⊓ V 3 ≤ V 0 ⊓ V 2 ⊓ V 3 :=
        fun _ hx => ⟨⟨hx.1.1.1, hx.1.2⟩, hx.2⟩
      have hw013 : V 0 ⊓ V 1 ⊓ V 2 ⊓ V 3 ≤ V 0 ⊓ V 1 ⊓ V 3 :=
        fun _ hx => ⟨⟨hx.1.1.1, hx.1.1.2⟩, hx.2⟩
      have hc := congrArg (F.obj.map (homOfLE hTW).op) hcoc
      rw [map_sub, map_add, map_sub, map_zero,
        res_res' F hTW hw123 c123 (inf_le_right : T ≤ V 1 ⊓ V 2 ⊓ V 3),
        res_res' F hTW hw023 c023 (inf_le_left : T ≤ V 0 ⊓ V 2 ⊓ V 3),
        res_res' F hTW hw013 c013 hT013,
        res_res' F hTW inf_le_left c012 hT012] at hc
      exact eq_of_sub_eq_zero (by convert neg_eq_zero.mpr hc using 1; abel)
    fin_cases a <;> fin_cases b
    · rfl
    · exact h01
    · have hsw : W23 1 ⊓ W23 0 ≤ W23 0 ⊓ W23 1 := fun _ hx => ⟨hx.2, hx.1⟩
      have hc := congrArg (S.X₂.obj.map (homOfLE hsw).op) h01
      rw [res_res' S.X₂ hsw inf_le_left (sf23 0) inf_le_right,
        res_res' S.X₂ hsw inf_le_right (sf23 1) inf_le_left] at hc
      exact hc.symm
    · rfl
  obtain ⟨s23, hs23, _⟩ := TopCat.Sheaf.existsUnique_gluing (F := S.X₂) W23 sf23 hcomp23
  have hW23le : iSup W23 ≤ V 2 ⊓ V 3 := iSup_le fun i => by
    fin_cases i <;> exact fun _ hx => ⟨hx.1.2, hx.2⟩
  obtain ⟨x23, hx23⟩ := ext2 hW23le s23
  have hx23_0 : S.X₂.obj.map (homOfLE (fun _ hx => ⟨hx.1.2, hx.2⟩ :
      V 0 ⊓ V 2 ⊓ V 3 ≤ V 2 ⊓ V 3)).op x23 = S.f.hom.app _ c023 := by
    have h0 : S.X₂.obj.map (homOfLE (le_iSup W23 0)).op s23 = _ := hs23 0
    rw [← hx23] at h0; exact (res_res_eq S.X₂ x23 _).symm.trans h0
  have hx23_1 : S.X₂.obj.map (homOfLE (fun _ hx => ⟨hx.1.2, hx.2⟩ :
      V 1 ⊓ V 2 ⊓ V 3 ≤ V 2 ⊓ V 3)).op x23 =
      S.f.hom.app _ c123 +
        S.X₂.obj.map
          (homOfLE (fun _ hx => ⟨hx.1.1, hx.2⟩ : V 1 ⊓ V 2 ⊓ V 3 ≤ V 1 ⊓ V 3)).op x13 -
        S.X₂.obj.map (homOfLE (inf_le_left : V 1 ⊓ V 2 ⊓ V 3 ≤ V 1 ⊓ V 2)).op x12 := by
    have h1 : S.X₂.obj.map (homOfLE (le_iSup W23 1)).op s23 = _ := hs23 1
    rw [← hx23] at h1; exact (res_res_eq S.X₂ x23 _).symm.trans h1
  -- Construct skew-symmetric 1-cocycle q_{ab} in Q(V_a ⊓ V_b)
  have hex_xpair : ∃ xpair : ∀ a b : Fin 4, S.X₂.obj.obj (op (V a ⊓ V b)),
      xpair 1 2 = x12 ∧ xpair 1 3 = x13 ∧ xpair 2 3 = x23 ∧
      (∀ b : Fin 4, xpair 0 b = 0) ∧ (∀ a : Fin 4, xpair a a = 0) ∧
      (∀ {T : Opens X} (c d : Fin 4) (hc : T ≤ V c ⊓ V d) (hd : T ≤ V d ⊓ V c),
        c < d → S.X₂.obj.map (homOfLE hd).op (xpair d c) =
          -S.X₂.obj.map (homOfLE hc).op (xpair c d)) := by
    let xp : ∀ a b : Fin 4, S.X₂.obj.obj (op (V a ⊓ V b)) := fun a b =>
      match a, b with
      | 1, 2 => x12
      | 2, 1 => -S.X₂.obj.map (homOfLE (fun _ hx => ⟨hx.2, hx.1⟩ : V 2 ⊓ V 1 ≤ V 1 ⊓ V 2)).op x12
      | 1, 3 => x13
      | 3, 1 => -S.X₂.obj.map (homOfLE (fun _ hx => ⟨hx.2, hx.1⟩ : V 3 ⊓ V 1 ≤ V 1 ⊓ V 3)).op x13
      | 2, 3 => x23
      | 3, 2 => -S.X₂.obj.map (homOfLE (fun _ hx => ⟨hx.2, hx.1⟩ : V 3 ⊓ V 2 ≤ V 2 ⊓ V 3)).op x23
      | _, _ => 0
    refine ⟨xp, rfl, rfl, rfl, fun b => by fin_cases b <;> rfl,
      fun a => by fin_cases a <;> rfl, fun {T} c d hc hd hcd => ?_⟩
    have h6 : c = 0 ∧ d = 1 ∨ c = 0 ∧ d = 2 ∨ c = 0 ∧ d = 3 ∨
        c = 1 ∧ d = 2 ∨ c = 1 ∧ d = 3 ∨ c = 2 ∧ d = 3 := by omega
    rcases h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change S.X₂.obj.map (homOfLE hd).op 0 = -S.X₂.obj.map (homOfLE hc).op 0; simp
    · change S.X₂.obj.map (homOfLE hd).op 0 = -S.X₂.obj.map (homOfLE hc).op 0; simp
    · change S.X₂.obj.map (homOfLE hd).op 0 = -S.X₂.obj.map (homOfLE hc).op 0; simp
    · exact (map_neg _ _).trans (congrArg Neg.neg (res_res_eq S.X₂ x12 hc))
    · exact (map_neg _ _).trans (congrArg Neg.neg (res_res_eq S.X₂ x13 hc))
    · exact (map_neg _ _).trans (congrArg Neg.neg (res_res_eq S.X₂ x23 hc))
  obtain ⟨xpair, hxp12, hxp13, hxp23, hxp0, hxp_diag, hlt_skew⟩ := hex_xpair
  let q : ∀ a b : Fin 4, S.X₃.obj.obj (op (V a ⊓ V b)) := fun a b =>
    S.g.hom.app (op (V a ⊓ V b)) (xpair a b)
  have gzf : ∀ {A : Opens X} (s : F.obj.obj (op A)),
      S.g.hom.app (op A) (S.f.hom.app (op A) s) = 0 := fun s =>
    shortComplex_comp_apply_zero S _ s
  have hqanti : ∀ a : Fin 4, q a a = 0 := fun a => by dsimp only [q]; rw [hxp_diag, map_zero]
  have hqskew : ∀ {T : Opens X} (a b : Fin 4) (hab : T ≤ V a ⊓ V b),
      S.X₃.obj.map (homOfLE (fun _ hx => ⟨(hab hx).2, (hab hx).1⟩ : T ≤ V b ⊓ V a)).op (q b a) =
        -S.X₃.obj.map (homOfLE hab).op (q a b) := by
    intro T a b hab
    have hba : T ≤ V b ⊓ V a := fun _ hx => ⟨(hab hx).2, (hab hx).1⟩
    dsimp only [q]
    rw [natg hba (xpair b a), natg hab (xpair a b), ← map_neg]
    congr 1
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact hlt_skew a b hab hba hlt
    · rw [hxp_diag, map_zero, neg_zero]
    · rw [hlt_skew b a hba hab hgt, neg_neg]
  have hqcoc : ∀ a b c : Fin 4,
      S.X₃.obj.map (homOfLE (fun _ hx => ⟨hx.1.2, hx.2⟩ : V a ⊓ V b ⊓ V c ≤ V b ⊓ V c)).op (q b c) -
      S.X₃.obj.map (homOfLE (fun _ hx => ⟨hx.1.1, hx.2⟩ : V a ⊓ V b ⊓ V c ≤ V a ⊓ V c)).op (q a c) +
      S.X₃.obj.map (homOfLE (inf_le_left : V a ⊓ V b ⊓ V c ≤ V a ⊓ V b)).op (q a b) = 0 := by
    let cocAt : ∀ (T : Opens X) (a b c : Fin 4),
        T ≤ V a → T ≤ V b → T ≤ V c → S.X₃.obj.obj (op T) :=
      fun T a b c ha hb hc =>
        S.X₃.obj.map (homOfLE (fun _ hx => ⟨hb hx, hc hx⟩ : T ≤ V b ⊓ V c)).op (q b c) -
        S.X₃.obj.map (homOfLE (fun _ hx => ⟨ha hx, hc hx⟩ : T ≤ V a ⊓ V c)).op (q a c) +
        S.X₃.obj.map (homOfLE (fun _ hx => ⟨ha hx, hb hx⟩ : T ≤ V a ⊓ V b)).op (q a b)
    have hlt3 : ∀ {T : Opens X} {a b c : Fin 4}
        (ha : T ≤ V a) (hb : T ≤ V b) (hc : T ≤ V c),
        a < b → b < c → cocAt T a b c ha hb hc = 0 := by
      intro T a b c ha hb hc hab hbc
      have h4 : a = 0 ∧ b = 1 ∧ c = 2 ∨ a = 0 ∧ b = 1 ∧ c = 3 ∨
          a = 0 ∧ b = 2 ∧ c = 3 ∨ a = 1 ∧ b = 2 ∧ c = 3 := by omega
      have hbc_le : T ≤ V b ⊓ V c := fun _ hx => ⟨hb hx, hc hx⟩
      have hac_le : T ≤ V a ⊓ V c := fun _ hx => ⟨ha hx, hc hx⟩
      have hab_le : T ≤ V a ⊓ V b := fun _ hx => ⟨ha hx, hb hx⟩
      change S.X₃.obj.map (homOfLE hbc_le).op (S.g.hom.app _ (xpair b c)) -
          S.X₃.obj.map (homOfLE hac_le).op (S.g.hom.app _ (xpair a c)) +
          S.X₃.obj.map (homOfLE hab_le).op (S.g.hom.app _ (xpair a b)) = 0
      rw [natg hbc_le (xpair b c), natg hac_le (xpair a c), natg hab_le (xpair a b)]
      rcases h4 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have hT : T ≤ V 0 ⊓ V 1 ⊓ V 2 := fun _ hx => ⟨⟨ha hx, hb hx⟩, hc hx⟩
        have hr : V 0 ⊓ V 1 ⊓ V 2 ≤ V 1 ⊓ V 2 := fun _ hx => ⟨hx.1.2, hx.2⟩
        rw [hxp12, hxp0, hxp0, map_zero, map_zero, sub_zero, map_zero, map_zero, add_zero,
          ← res_res' S.X₂ hT hr x12 hbc_le, hx12, natf hT c012, gzf]
      · have hT : T ≤ V 0 ⊓ V 1 ⊓ V 3 := fun _ hx => ⟨⟨ha hx, hb hx⟩, hc hx⟩
        have hr : V 0 ⊓ V 1 ⊓ V 3 ≤ V 1 ⊓ V 3 := fun _ hx => ⟨hx.1.2, hx.2⟩
        rw [hxp13, hxp0, hxp0, map_zero, map_zero, sub_zero, map_zero, map_zero, add_zero,
          ← res_res' S.X₂ hT hr x13 hbc_le, hx13, natf hT c013, gzf]
      · have hT : T ≤ V 0 ⊓ V 2 ⊓ V 3 := fun _ hx => ⟨⟨ha hx, hb hx⟩, hc hx⟩
        have hr : V 0 ⊓ V 2 ⊓ V 3 ≤ V 2 ⊓ V 3 := fun _ hx => ⟨hx.1.2, hx.2⟩
        rw [hxp23, hxp0, hxp0, map_zero, map_zero, sub_zero, map_zero, map_zero, add_zero,
          ← res_res' S.X₂ hT hr x23 hbc_le, hx23_0, natf hT c023, gzf]
      · have hT : T ≤ V 1 ⊓ V 2 ⊓ V 3 := fun _ hx => ⟨⟨ha hx, hb hx⟩, hc hx⟩
        have hr23 : V 1 ⊓ V 2 ⊓ V 3 ≤ V 2 ⊓ V 3 := fun _ hx => ⟨hx.1.2, hx.2⟩
        have hr13 : V 1 ⊓ V 2 ⊓ V 3 ≤ V 1 ⊓ V 3 := fun _ hx => ⟨hx.1.1, hx.2⟩
        have hr12 : V 1 ⊓ V 2 ⊓ V 3 ≤ V 1 ⊓ V 2 := inf_le_left
        rw [hxp23, hxp13, hxp12, ← res_res' S.X₂ hT hr23 x23 hbc_le, hx23_1, map_sub, map_add,
          natf hT c123, res_res' S.X₂ hT hr13 x13 hac_le, res_res' S.X₂ hT hr12 x12 hab_le,
          map_sub, map_add, gzf, zero_add]
        abel
    have hswap12 : ∀ {T : Opens X} {a b c : Fin 4}
        (ha : T ≤ V a) (hb : T ≤ V b) (hc : T ≤ V c),
        cocAt T b a c hb ha hc = -cocAt T a b c ha hb hc := by
      intro T a b c ha hb hc
      dsimp only [cocAt]
      rw [hqskew a b (fun _ hx => ⟨ha hx, hb hx⟩)]; abel
    have hswap23 : ∀ {T : Opens X} {a b c : Fin 4}
        (ha : T ≤ V a) (hb : T ≤ V b) (hc : T ≤ V c),
        cocAt T a c b ha hc hb = -cocAt T a b c ha hb hc := by
      intro T a b c ha hb hc
      dsimp only [cocAt]
      rw [hqskew b c (fun _ hx => ⟨hb hx, hc hx⟩)]; abel
    have hle2 : ∀ {T : Opens X} {a b c : Fin 4}
        (ha : T ≤ V a) (hb : T ≤ V b) (hc : T ≤ V c),
        a ≤ b → b ≤ c → cocAt T a b c ha hb hc = 0 := by
      intro T a b c ha hb hc hab hbc
      rcases eq_or_lt_of_le hab with rfl | hab'
      · dsimp only [cocAt]; rw [hqanti a, map_zero]; abel
      · rcases eq_or_lt_of_le hbc with rfl | hbc'
        · dsimp only [cocAt]; rw [hqanti b, map_zero]; abel
        · exact hlt3 ha hb hc hab' hbc'
    have hsort : ∀ {T : Opens X} (a b c : Fin 4)
        (ha : T ≤ V a) (hb : T ≤ V b) (hc : T ≤ V c),
        cocAt T a b c ha hb hc = 0 := by
      intro T a b c ha hb hc
      rcases le_total a b with hab | hba
      · rcases le_total b c with hbc | hcb
        · exact hle2 ha hb hc hab hbc
        · rcases le_total a c with hac | hca
          · rw [hswap23 ha hc hb, hle2 ha hc hb hac hcb, neg_zero]
          · rw [hswap23 ha hc hb, hswap12 hc ha hb, hle2 hc ha hb hca hab, neg_zero, neg_zero]
      · rcases le_total a c with hac | hca
        · rw [hswap12 hb ha hc, hle2 hb ha hc hba hac, neg_zero]
        · rcases le_total b c with hbc | hcb
          · rw [hswap12 hb ha hc, hswap23 hb hc ha, hle2 hb hc ha hbc hca, neg_zero, neg_zero]
          · rw [hswap12 hb ha hc, hswap23 hb hc ha, hswap12 hc hb ha,
              hle2 hc hb ha hcb hba, neg_zero, neg_zero, neg_zero]
    intro a b c
    exact hsort (T := V a ⊓ V b ⊓ V c) a b c
      (fun _ hx => hx.1.1) (fun _ hx => hx.1.2) (fun _ hx => hx.2)
  exact ⟨xpair, hxp0, hxp23.symm ▸ hx23_0, hqanti, hqcoc⟩

private lemma cech2_four_open_coboundary (U : AlgebraicGeometry.Scheme.{u})
    (V : Fin 4 → U.Opens) (hcov : (⊤ : U.Opens) ≤ ⨆ a, V a)
    (haff : ∀ a : Fin 4, ∃ R : Type u, ∃ _ : CommRing R,
      Nonempty ((V a).toScheme ≅ AlgebraicGeometry.Spec (.of R)))
    (hH2 : Subsingleton (Sheaf.H.{u} (structureSheafAb U) 2))
    (c123 : (structureSheafAb U).obj.obj (op (V 1 ⊓ V 2 ⊓ V 3)))
    (c023 : (structureSheafAb U).obj.obj (op (V 0 ⊓ V 2 ⊓ V 3)))
    (c013 : (structureSheafAb U).obj.obj (op (V 0 ⊓ V 1 ⊓ V 3)))
    (c012 : (structureSheafAb U).obj.obj (op (V 0 ⊓ V 1 ⊓ V 2)))
    (hcoc :
      let W := V 0 ⊓ V 1 ⊓ V 2 ⊓ V 3
      (structureSheafAb U).obj.map
        (homOfLE (fun _ hx => ⟨⟨hx.1.1.2, hx.1.2⟩, hx.2⟩ : W ≤ V 1 ⊓ V 2 ⊓ V 3)).op c123 -
      (structureSheafAb U).obj.map
        (homOfLE (fun _ hx => ⟨⟨hx.1.1.1, hx.1.2⟩, hx.2⟩ : W ≤ V 0 ⊓ V 2 ⊓ V 3)).op c023 +
      (structureSheafAb U).obj.map
        (homOfLE (fun _ hx => ⟨⟨hx.1.1.1, hx.1.1.2⟩, hx.2⟩ : W ≤ V 0 ⊓ V 1 ⊓ V 3)).op c013 -
      (structureSheafAb U).obj.map
        (homOfLE (inf_le_left : W ≤ V 0 ⊓ V 1 ⊓ V 2)).op c012 = 0) :
    ∃ (b23 : (structureSheafAb U).obj.obj (op (V 2 ⊓ V 3)))
      (b03 : (structureSheafAb U).obj.obj (op (V 0 ⊓ V 3)))
      (b02 : (structureSheafAb U).obj.obj (op (V 0 ⊓ V 2))),
      c023 =
        (structureSheafAb U).obj.map
          (homOfLE (fun _ hx => ⟨hx.1.2, hx.2⟩ : V 0 ⊓ V 2 ⊓ V 3 ≤ V 2 ⊓ V 3)).op b23 -
        (structureSheafAb U).obj.map
          (homOfLE (fun _ hx => ⟨hx.1.1, hx.2⟩ : V 0 ⊓ V 2 ⊓ V 3 ≤ V 0 ⊓ V 3)).op b03 +
        (structureSheafAb U).obj.map
          (homOfLE (inf_le_left : V 0 ⊓ V 2 ⊓ V 3 ≤ V 0 ⊓ V 2)).op b02 := by
  let F := structureSheafAb U
  let S := injShortComplex F
  have hS := injShortComplex_shortExact F
  have _ : Injective S.X₂ := show Injective (Injective.under F) from inferInstance
  obtain ⟨xpair, hxp0, hx23_0, hqanti, hqcoc⟩ :=
    cech2_flasque_lift (X := (U : TopCat.{u})) S (isFlasque_of_injective S.X₂) V
      c123 c023 c013 c012 hcoc
  let q : ∀ a b : Fin 4, S.X₃.obj.obj (op (V a ⊓ V b)) := fun a b =>
    S.g.hom.app (op (V a ⊓ V b)) (xpair a b)
  have hQ1 : Subsingleton (Sheaf.H.{u} S.X₃ 1) := subsingleton_H1_coker_of_subsingleton_H2 F hH2
  obtain ⟨qa, hqa⟩ := cech1_zero_of_subsingleton_H1 S.X₃ hQ1 V hcov q hqanti hqcoc
  have hsurjVa : ∀ a : Fin 4, Function.Surjective (S.g.hom.app (op (V a))) := by
    intro a
    obtain ⟨R, _, ⟨eR⟩⟩ := haff a
    apply g_open_surjective_of_subsingleton_H1 hS (V a)
    exact subsingleton_H1_of_scheme_iso eR (spec_structureSheaf_H1_subsingleton R)
  choose ya hya using fun a => hsurjVa a (qa a)
  have liftb : ∀ (a b : Fin 4), a < b →
      ∃ bab : F.obj.obj (op (V a ⊓ V b)),
        S.f.hom.app (op (V a ⊓ V b)) bab =
          xpair a b - (S.X₂.obj.map (homOfLE inf_le_right).op (ya b) -
            S.X₂.obj.map (homOfLE inf_le_left).op (ya a)) := by
    intro a b hab
    apply TopCat.Sheaf.sections_exact_of_left_exact (X := (U : TopCat.{u})) hS.1 hS.2
    rw [map_sub, map_sub, nat_app_res S.g, nat_app_res S.g, hya b, hya a, hqa a b hab, sub_self]
  obtain ⟨b23, hb23⟩ := liftb 2 3 (by omega)
  obtain ⟨b03, hb03⟩ := liftb 0 3 (by omega)
  obtain ⟨b02, hb02⟩ := liftb 0 2 (by omega)
  have hfinj : Function.Injective (S.f.hom.app (op (V 0 ⊓ V 2 ⊓ V 3))) := by
    have _ : Mono S.f := hS.mono_f
    have _ : Mono S.f.hom := (Sheaf.Hom.mono_iff_presheaf_mono _ _ _).mp inferInstance
    have _ : Mono (S.f.hom.app (op (V 0 ⊓ V 2 ⊓ V 3))) :=
      (NatTrans.mono_iff_mono_app S.f.hom).mp inferInstance _
    exact (AddCommGrpCat.mono_iff_injective _).mp inferInstance
  have h23le : V 0 ⊓ V 2 ⊓ V 3 ≤ V 2 ⊓ V 3 := fun _ hx => ⟨hx.1.2, hx.2⟩
  have h03le : V 0 ⊓ V 2 ⊓ V 3 ≤ V 0 ⊓ V 3 := fun _ hx => ⟨hx.1.1, hx.2⟩
  have h02le : V 0 ⊓ V 2 ⊓ V 3 ≤ V 0 ⊓ V 2 := inf_le_left
  have n23 := nat_app_res S.f h23le b23
  have n03 := nat_app_res S.f h03le b03
  have n02 := nat_app_res S.f h02le b02
  have rhs_eq :
      S.f.hom.app (op (V 0 ⊓ V 2 ⊓ V 3))
        (F.obj.map (homOfLE h23le).op b23 - F.obj.map (homOfLE h03le).op b03 +
          F.obj.map (homOfLE h02le).op b02) =
      S.X₂.obj.map (homOfLE h23le).op (S.f.hom.app (op (V 2 ⊓ V 3)) b23) -
      S.X₂.obj.map (homOfLE h03le).op (S.f.hom.app (op (V 0 ⊓ V 3)) b03) +
      S.X₂.obj.map (homOfLE h02le).op (S.f.hom.app (op (V 0 ⊓ V 2)) b02) := by
    rw [map_add, map_sub, n23, n03, n02]
  refine ⟨b23, b03, b02, hfinj (rhs_eq.symm ▸ ?_)⟩
  rw [hb23, hb03, hb02, hxp0, hxp0]
  simp only [zero_sub, map_sub, map_neg]
  rw [hx23_0,
    res_res' S.X₂ h23le inf_le_right (ya 3) (fun _ hx => hx.2),
    res_res' S.X₂ h23le inf_le_left (ya 2) (fun _ hx => hx.1.2),
    res_res' S.X₂ h03le inf_le_right (ya 3) (fun _ hx => hx.2),
    res_res' S.X₂ h03le inf_le_left (ya 0) (fun _ hx => hx.1.1),
    res_res' S.X₂ h02le inf_le_right (ya 2) (fun _ hx => hx.1.2),
    res_res' S.X₂ h02le inf_le_left (ya 0) (fun _ hx => hx.1.1)]
  abel

/-! ### Part B.1: `GradedAlgebra` structure on `PluckerRing k 3 6` -/

private lemma pluckerEval_X_isHomogeneous (k : Type u) [CommRing k] (I : PluckerIdx 3 6) :
    (pluckerEval k 3 6 (MvPolynomial.X I)).IsHomogeneous 3 := by
  have heq : pluckerEval k 3 6 (MvPolynomial.X I) =
      Matrix.det (Matrix.of fun r c : Fin 3 =>
        (MvPolynomial.X (r, I.1.orderEmbOfFin I.2 c) : MvPolynomial (Fin 3 × Fin 6) k)) :=
    MvPolynomial.aeval_X _ I
  rw [heq, Matrix.det_fin_three]
  have hprod : ∀ c₀ c₁ c₂ : Fin 3,
      ((MvPolynomial.X (0, I.1.orderEmbOfFin I.2 c₀) : MvPolynomial (Fin 3 × Fin 6) k) *
        MvPolynomial.X (1, I.1.orderEmbOfFin I.2 c₁) *
        MvPolynomial.X (2, I.1.orderEmbOfFin I.2 c₂)).IsHomogeneous 3 := by
    intro c₀ c₁ c₂
    exact ((MvPolynomial.isHomogeneous_X k ((0 : Fin 3), I.1.orderEmbOfFin I.2 c₀)).mul
      (MvPolynomial.isHomogeneous_X k ((1 : Fin 3), I.1.orderEmbOfFin I.2 c₁))).mul
      (MvPolynomial.isHomogeneous_X k ((2 : Fin 3), I.1.orderEmbOfFin I.2 c₂))
  have hsub : ∀ {a b : MvPolynomial (Fin 3 × Fin 6) k},
      a.IsHomogeneous 3 → b.IsHomogeneous 3 → (a - b).IsHomogeneous 3 := fun ha hb => by
    rw [sub_eq_add_neg]; exact ha.add hb.neg
  dsimp only [Matrix.of_apply]
  exact hsub (((hsub (hsub (hprod 0 1 2) (hprod 0 2 1)) (hprod 1 0 2)).add
    (hprod 1 2 0)).add (hprod 2 0 1)) (hprod 2 1 0)

private lemma pluckerEval_isHomogeneous (k : Type u) [CommRing k] {m : ℕ}
    {f : MvPolynomial (PluckerIdx 3 6) k} (hf : f.IsHomogeneous m) :
    (pluckerEval k 3 6 f).IsHomogeneous (3 * m) := by
  rw [f.as_sum, map_sum]
  refine (MvPolynomial.homogeneousSubmodule (Fin 3 × Fin 6) k (3 * m)).sum_mem ?_
  intro d hd
  have hdm : ∑ i ∈ d.support, d i = m := by
    have h1 := hf (MvPolynomial.mem_support_iff.mp hd)
    simpa only [Finsupp.weight_apply, Finsupp.linearCombination_apply, Finsupp.sum,
      Pi.one_apply, smul_eq_mul, mul_one] using h1
  rw [MvPolynomial.monomial_eq, map_mul, show pluckerEval k 3 6 (MvPolynomial.C (f.coeff d)) =
      MvPolynomial.C (f.coeff d) from AlgHom.commutes (pluckerEval k 3 6) (f.coeff d),
    Finsupp.prod, map_prod]
  have hpr : (∏ i ∈ d.support, pluckerEval k 3 6 (MvPolynomial.X i ^ d i)).IsHomogeneous
      (∑ i ∈ d.support, 3 * d i) := by
    refine MvPolynomial.IsHomogeneous.prod d.support
      (fun i => pluckerEval k 3 6 (MvPolynomial.X i ^ d i)) (fun i => 3 * d i) fun i _ => ?_
    rw [map_pow]
    simpa only [mul_comm 3 (d i)] using (pluckerEval_X_isHomogeneous k i).pow (d i)
  rw [← Finset.mul_sum, hdm] at hpr
  exact hpr.C_mul (f.coeff d)

private lemma pluckerIdeal_homogeneousComponent (k : Type u) [CommRing k]
    {f : MvPolynomial (PluckerIdx 3 6) k} (hf : f ∈ pluckerIdeal k 3 6) (m : ℕ) :
    MvPolynomial.homogeneousComponent m f ∈ pluckerIdeal k 3 6 := by
  by_cases hm : m < f.totalDegree + 1
  · change pluckerEval k 3 6 (MvPolynomial.homogeneousComponent m f) = 0
    have hf0 : pluckerEval k 3 6 f = 0 := hf
    have h0 : MvPolynomial.homogeneousComponent (3 * m) (pluckerEval k 3 6 f) = 0 := by
      rw [hf0, map_zero]
    conv_lhs at h0 =>
      rw [← MvPolynomial.sum_homogeneousComponent f, map_sum, map_sum]
    have hterm : ∀ i ∈ Finset.range (f.totalDegree + 1),
        MvPolynomial.homogeneousComponent (3 * m)
          (pluckerEval k 3 6 (MvPolynomial.homogeneousComponent i f)) =
        if i = m then pluckerEval k 3 6 (MvPolynomial.homogeneousComponent i f) else 0 := by
      intro i _
      have hi : (pluckerEval k 3 6 (MvPolynomial.homogeneousComponent i f)).IsHomogeneous
          (3 * i) :=
        pluckerEval_isHomogeneous k (MvPolynomial.homogeneousComponent_isHomogeneous i f)
      rw [MvPolynomial.homogeneousComponent_of_mem hi]
      by_cases him : i = m
      · subst him; simp
      · rw [if_neg (by omega : 3 * m ≠ 3 * i), if_neg him]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ m, if_pos (Finset.mem_range.mpr hm)] at h0
    exact h0
  · have hgt : f.totalDegree < m := by omega
    rw [MvPolynomial.homogeneousComponent_eq_zero m f hgt]
    exact (pluckerIdeal k 3 6).zero_mem

private noncomputable def pluckerDecompFun (k : Type u) [CommRing k]
    (f : MvPolynomial (PluckerIdx 3 6) k) : ⨁ m : ℕ, pluckerGrading k 3 6 m :=
  ∑ m ∈ Finset.range (f.totalDegree + 1),
    DirectSum.of (fun i => pluckerGrading k 3 6 i) m
      ⟨Ideal.Quotient.mk (pluckerIdeal k 3 6) (MvPolynomial.homogeneousComponent m f),
        ⟨MvPolynomial.homogeneousComponent m f,
          MvPolynomial.homogeneousComponent_isHomogeneous m f, rfl⟩⟩

private lemma pluckerDecompFun_apply (k : Type u) [CommRing k]
    (f : MvPolynomial (PluckerIdx 3 6) k) (m : ℕ) :
    (pluckerDecompFun k f m : PluckerRing k 3 6) =
      Ideal.Quotient.mk (pluckerIdeal k 3 6) (MvPolynomial.homogeneousComponent m f) := by
  unfold pluckerDecompFun
  rw [DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  by_cases hm : m < f.totalDegree + 1
  · rw [Finset.sum_eq_single m
      (fun b _ hbm => by rw [DirectSum.of_eq_of_ne _ _ _ hbm.symm, Submodule.coe_zero])
      (fun hnm => absurd (Finset.mem_range.mpr hm) hnm),
      DirectSum.of_eq_same]
  · have hgt : f.totalDegree < m := by omega
    rw [MvPolynomial.homogeneousComponent_eq_zero m f hgt, map_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbm : b ≠ m := by have := Finset.mem_range.mp hb; omega
    rw [DirectSum.of_eq_of_ne _ _ _ hbm.symm, Submodule.coe_zero]

private noncomputable def pluckerDecompMap (k : Type u) [CommRing k] :
    PluckerRing k 3 6 →ₗ[k] ⨁ m : ℕ, pluckerGrading k 3 6 m :=
  Submodule.liftQ ((pluckerIdeal k 3 6).restrictScalars k)
    { toFun := pluckerDecompFun k
      map_add' := fun f g => DFinsupp.ext fun m => Subtype.ext (by
        simp only [DirectSum.add_apply, Submodule.coe_add, pluckerDecompFun_apply, map_add])
      map_smul' := fun c f => DFinsupp.ext fun m => Subtype.ext (by
        simp only [DirectSum.smul_apply, Submodule.coe_smul_of_tower, pluckerDecompFun_apply,
          RingHom.id_apply, LinearMap.map_smul]
        exact map_smul (Ideal.Quotient.mkₐ k (pluckerIdeal k 3 6)) c
          (MvPolynomial.homogeneousComponent m f)) }
    fun f hf => LinearMap.mem_ker.mpr (DFinsupp.ext fun m => Subtype.ext (by
      change (pluckerDecompFun k f m : PluckerRing k 3 6) = 0
      rw [pluckerDecompFun_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (pluckerIdeal_homogeneousComponent k hf m)))

private lemma exists_pluckerGradedAlgebra (k : Type u) [CommRing k] :
    Nonempty (GradedAlgebra (pluckerGrading k 3 6)) := by
  let I := pluckerIdeal k 3 6
  let 𝒜 := pluckerGrading k 3 6
  have hgm : SetLike.GradedMonoid 𝒜 :=
    { one_mem := ⟨1, MvPolynomial.isHomogeneous_one (PluckerIdx 3 6) k,
        map_one (Ideal.Quotient.mk I)⟩
      mul_mem := fun _ _ _ _ ⟨a, ha, haq⟩ ⟨b, hb, hbq⟩ =>
        ⟨a * b, ha.mul hb, by
          rw [← haq, ← hbq]; exact map_mul (Ideal.Quotient.mk I) a b⟩ }
  have _ : SetLike.GradedMonoid 𝒜 := hgm
  have hleft : ∀ q : PluckerRing k 3 6,
      DirectSum.coeAddMonoidHom 𝒜 (pluckerDecompMap k q) = q := by
    intro q
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    have happ : pluckerDecompMap k (Ideal.Quotient.mk I f) = pluckerDecompFun k f := rfl
    rw [happ, pluckerDecompFun, map_sum]
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent f]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => DirectSum.coeAddMonoidHom_of 𝒜 m _
  have hright : ∀ x : ⨁ m : ℕ, 𝒜 m,
      pluckerDecompMap k (DirectSum.coeAddMonoidHom 𝒜 x) = x := by
    intro x
    refine DirectSum.induction_on x ?_ ?_ ?_
    · rw [map_zero, map_zero]
    · rintro m ⟨q, hq⟩
      obtain ⟨a, ha, rfl⟩ := hq
      rw [DirectSum.coeAddMonoidHom_of 𝒜 m _]
      refine DFinsupp.ext fun i => Subtype.ext ?_
      change (pluckerDecompFun k a i : PluckerRing k 3 6) = _
      rw [pluckerDecompFun_apply, MvPolynomial.homogeneousComponent_of_mem ha]
      by_cases him : i = m
      · subst him; rw [if_pos rfl, DirectSum.of_eq_same]; rfl
      · rw [if_neg him, map_zero, DirectSum.of_eq_of_ne _ _ _ him, Submodule.coe_zero]
    · intro y z hy hz; rw [map_add, map_add, hy, hz]
  exact ⟨{ toGradedMonoid := hgm, decompose' := pluckerDecompMap k,
           left_inv := hleft, right_inv := hright }⟩

/-! ### Part B.2: Explicit `w₀ ∈ W_{(3, 6)}`, codimension `2`, and the 4 non-Bruhat indices -/

private def mkIdx3 (a b c : Fin 6) (hab : a < b) (hbc : b < c) : PluckerIdx 3 6 :=
  ⟨{a, b, c}, by
    have hac : a < c := hab.trans hbc
    have ha : a ∉ ({b, c} : Finset (Fin 6)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hb : b ∉ ({c} : Finset (Fin 6)) := by
      simp only [Finset.mem_singleton]; omega
    rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb,
      Finset.card_singleton]⟩

private lemma orderEmbOfFin_mkIdx3 (a b c : Fin 6) (hab : a < b) (hbc : b < c) :
    ((mkIdx3 a b c hab hbc).1.orderEmbOfFin (mkIdx3 a b c hab hbc).2 0 = a) ∧
    ((mkIdx3 a b c hab hbc).1.orderEmbOfFin (mkIdx3 a b c hab hbc).2 1 = b) ∧
    ((mkIdx3 a b c hab hbc).1.orderEmbOfFin (mkIdx3 a b c hab hbc).2 2 = c) := by
  let f : Fin 3 → Fin 6 := ![a, b, c]
  have hmem : ∀ i : Fin 3, f i ∈ (mkIdx3 a b c hab hbc).1 := by
    intro i; fin_cases i <;> simp [f, mkIdx3]
  have hmono : StrictMono f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      (simp only [Fin.lt_def] at hij; try omega)
    · exact hab
    · exact hab.trans hbc
    · exact hbc
  have heq := Finset.orderEmbOfFin_unique (mkIdx3 a b c hab hbc).2 hmem hmono
  exact ⟨(congrFun heq 0).symm, (congrFun heq 1).symm, (congrFun heq 2).symm⟩

private def w0 : Equiv.Perm (Fin 6) where
  toFun := ![1, 4, 5, 0, 2, 3]
  invFun := ![3, 0, 4, 5, 1, 2]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private lemma w0_vals :
    w0 0 = 1 ∧ w0 1 = 4 ∧ w0 2 = 5 ∧ w0 3 = 0 ∧ w0 4 = 2 ∧ w0 5 = 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma w0_mem_weylCoset : w0 ∈ weylCoset 3 6 := by
  refine ⟨fun a b hab hbd => ?_, fun a b had hab => ?_⟩
  · fin_cases a <;> fin_cases b <;>
      (simp only [Fin.lt_def] at hab hbd; try omega) <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.lt_def,
        w0_vals.1, w0_vals.2.1, w0_vals.2.2.1] <;> omega
  · fin_cases a <;> fin_cases b <;>
      (simp only [Fin.lt_def] at had hab; try omega) <;>
      simp only [Fin.reduceFinMk, Fin.lt_def,
        w0_vals.2.2.2.1, w0_vals.2.2.2.2.1, w0_vals.2.2.2.2.2] <;> omega

private lemma w0_codim_le : schubertCodim (by omega : 3 ≤ 6) w0 ≤ 2 := by
  obtain ⟨v0, v1, v2, _, _, _⟩ := w0_vals
  rw [schubertCodim, Fin.sum_univ_three]
  change (6 - 3 + 0 - (w0 0).1) + (6 - 3 + 1 - (w0 1).1) + (6 - 3 + 2 - (w0 2).1) ≤ 2
  rw [v0, v1, v2]
  omega

private def bigIdx : Fin 4 → PluckerIdx 3 6
  | 0 => mkIdx3 3 4 5 (by omega) (by omega)
  | 1 => mkIdx3 2 4 5 (by omega) (by omega)
  | 2 => mkIdx3 2 3 5 (by omega) (by omega)
  | 3 => mkIdx3 2 3 4 (by omega) (by omega)

private lemma not_pluckerLePerm_w0_iff (I : PluckerIdx 3 6) :
    ¬ pluckerLePerm I w0 ↔ ∃ a : Fin 4, I = bigIdx a := by
  constructor
  · intro hnot
    let e := I.1.orderEmbOfFin I.2
    have h01 : (e 0).1 < (e 1).1 := e.strictMono (show (0 : Fin 3) < 1 by omega)
    have h12 : (e 1).1 < (e 2).1 := e.strictMono (show (1 : Fin 3) < 2 by omega)
    have h2lt : (e 2).1 < 6 := (e 2).2
    have hge2 : 2 ≤ (e 0).1 := by
      by_contra hlt
      apply hnot
      obtain ⟨v0, v1, v2, _, _, _⟩ := w0_vals
      intro r hr
      fin_cases r
      · change (e 0).1 ≤ (w0 0).1; rw [v0]; omega
      · change (e 1).1 ≤ (w0 1).1; rw [v1]; omega
      · change (e 2).1 ≤ (w0 2).1; rw [v2]; omega
    have hIeq : ∀ (a b c : Fin 6) (hab : a < b) (hbc : b < c),
        e 0 = a → e 1 = b → e 2 = c → I = mkIdx3 a b c hab hbc := by
      intro a b c hab hbc h0 h1 h2
      apply Subtype.ext
      apply (Finset.eq_of_subset_of_card_le ?_ (by rw [I.2, (mkIdx3 a b c hab hbc).2])).symm
      intro x hx
      simp only [mkIdx3, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · rw [← h0]; exact Finset.orderEmbOfFin_mem I.1 I.2 0
      · rw [← h1]; exact Finset.orderEmbOfFin_mem I.1 I.2 1
      · rw [← h2]; exact Finset.orderEmbOfFin_mem I.1 I.2 2
    by_cases h0eq : (e 0).1 = 3
    · refine ⟨0, hIeq 3 4 5 (by omega) (by omega) (Fin.ext h0eq)
        (Fin.ext (by omega)) (Fin.ext (by omega))⟩
    · have h02 : (e 0).1 = 2 := by omega
      by_cases h1eq : (e 1).1 = 4
      · refine ⟨1, hIeq 2 4 5 (by omega) (by omega) (Fin.ext h02)
          (Fin.ext h1eq) (Fin.ext (by omega))⟩
      · have h13 : (e 1).1 = 3 := by omega
        by_cases h2eq : (e 2).1 = 5
        · refine ⟨2, hIeq 2 3 5 (by omega) (by omega) (Fin.ext h02)
            (Fin.ext h13) (Fin.ext h2eq)⟩
        · refine ⟨3, hIeq 2 3 4 (by omega) (by omega) (Fin.ext h02)
            (Fin.ext h13) (Fin.ext (by omega))⟩
  · rintro ⟨a, rfl⟩ hle
    have h0 : ((bigIdx a).1.orderEmbOfFin (bigIdx a).2 0).1 ≤ (w0 0).1 := hle 0 (by omega)
    rw [w0_vals.1] at h0
    fin_cases a
    · have := (orderEmbOfFin_mkIdx3 3 4 5 (by omega) (by omega)).1
      dsimp only [bigIdx] at h0; rw [this] at h0; change 3 ≤ 1 at h0; omega
    · have := (orderEmbOfFin_mkIdx3 2 4 5 (by omega) (by omega)).1
      dsimp only [bigIdx] at h0; rw [this] at h0; change 2 ≤ 1 at h0; omega
    · have := (orderEmbOfFin_mkIdx3 2 3 5 (by omega) (by omega)).1
      dsimp only [bigIdx] at h0; rw [this] at h0; change 2 ≤ 1 at h0; omega
    · have := (orderEmbOfFin_mkIdx3 2 3 4 (by omega) (by omega)).1
      dsimp only [bigIdx] at h0; rw [this] at h0; change 2 ≤ 1 at h0; omega

/-! ### Part B.3: 4-term Plucker syzygy and explicit Cech 2-cocycle -/

private def yIdx : Fin 4 → PluckerIdx 3 6
  | 0 => mkIdx3 0 1 2 (by omega) (by omega)
  | 1 => mkIdx3 0 1 3 (by omega) (by omega)
  | 2 => mkIdx3 0 1 4 (by omega) (by omega)
  | 3 => mkIdx3 0 1 5 (by omega) (by omega)

private lemma pluckerCoord_mem_one (k : Type u) [CommRing k] (I : PluckerIdx 3 6) :
    pluckerCoord k I ∈ pluckerGrading k 3 6 1 :=
  ⟨MvPolynomial.X I, MvPolynomial.isHomogeneous_X k I, rfl⟩

private lemma plucker_four_term_syzygy (k : Type u) [CommRing k] :
    pluckerCoord k (bigIdx 0) * pluckerCoord k (yIdx 0) -
    pluckerCoord k (bigIdx 1) * pluckerCoord k (yIdx 1) +
    pluckerCoord k (bigIdx 2) * pluckerCoord k (yIdx 2) -
    pluckerCoord k (bigIdx 3) * pluckerCoord k (yIdx 3) = 0 := by
  let P : MvPolynomial (PluckerIdx 3 6) k :=
    MvPolynomial.X (bigIdx 0) * MvPolynomial.X (yIdx 0) -
    MvPolynomial.X (bigIdx 1) * MvPolynomial.X (yIdx 1) +
    MvPolynomial.X (bigIdx 2) * MvPolynomial.X (yIdx 2) -
    MvPolynomial.X (bigIdx 3) * MvPolynomial.X (yIdx 3)
  change Ideal.Quotient.mk (pluckerIdeal k 3 6) P = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  change pluckerEval k 3 6 P = 0
  have det_eq : ∀ (a b c : Fin 6) (hab : a < b) (hbc : b < c),
      pluckerEval k 3 6 (MvPolynomial.X (mkIdx3 a b c hab hbc)) =
        let x : Fin 3 → Fin 6 → MvPolynomial (Fin 3 × Fin 6) k := fun r s => MvPolynomial.X (r, s)
        x 0 a * (x 1 b * x 2 c) - x 0 a * (x 1 c * x 2 b) -
        (x 0 b * (x 1 a * x 2 c) - x 0 b * (x 1 c * x 2 a)) +
        (x 0 c * (x 1 a * x 2 b) - x 0 c * (x 1 b * x 2 a)) := by
    intro a b c hab hbc
    obtain ⟨h0, h1, h2⟩ := orderEmbOfFin_mkIdx3 a b c hab hbc
    rw [pluckerEval, MvPolynomial.aeval_X, Matrix.det_fin_three]
    simp only [Matrix.of_apply, h0, h1, h2]; ring
  dsimp only [P, bigIdx, yIdx]
  simp only [map_sub, map_add, map_mul, det_eq]
  ring

/-! ### Part B.4: Chart evaluation `PluckerRing k 3 6 →+* MvPolynomial (Fin 9) k` and functional -/

private noncomputable def chartMatrix (k : Type u) [CommRing k] :
    Matrix (Fin 3) (Fin 6) (MvPolynomial (Fin 9) k) :=
  let u1 : MvPolynomial (Fin 9) k := MvPolynomial.X 0
  let u2 : MvPolynomial (Fin 9) k := MvPolynomial.X 1
  let u3 : MvPolynomial (Fin 9) k := MvPolynomial.X 2
  let a1 : MvPolynomial (Fin 9) k := MvPolynomial.X 3
  let a2 : MvPolynomial (Fin 9) k := MvPolynomial.X 4
  let a3 : MvPolynomial (Fin 9) k := MvPolynomial.X 5
  let b1 : MvPolynomial (Fin 9) k := MvPolynomial.X 6
  let b2 : MvPolynomial (Fin 9) k := MvPolynomial.X 7
  let b3 : MvPolynomial (Fin 9) k := MvPolynomial.X 8
  ![![a1, b1, -u1, 1, 0, 0],
    ![a2, b2, -u2, 0, 1, 0],
    ![a3, b3, -u3, 0, 0, 1]]

private noncomputable def chartPolyAlg (k : Type u) [CommRing k] :
    MvPolynomial (PluckerIdx 3 6) k →ₐ[k] MvPolynomial (Fin 9) k :=
  (MvPolynomial.aeval fun rc : Fin 3 × Fin 6 => chartMatrix k rc.1 rc.2).comp (pluckerEval k 3 6)

private noncomputable def chartHom (k : Type u) [CommRing k] :
    PluckerRing k 3 6 →+* MvPolynomial (Fin 9) k :=
  Ideal.Quotient.lift (pluckerIdeal k 3 6) (chartPolyAlg k).toRingHom fun f hf => by
    change (MvPolynomial.aeval _) (pluckerEval k 3 6 f) = 0
    have hf0 : pluckerEval k 3 6 f = 0 := hf
    rw [hf0, map_zero]

private lemma chartHom_coord (k : Type u) [CommRing k] (I : PluckerIdx 3 6) :
    chartHom k (pluckerCoord k I) =
      Matrix.det (Matrix.of fun r c : Fin 3 => chartMatrix k r (I.1.orderEmbOfFin I.2 c)) := by
  rw [pluckerCoord, chartHom, Ideal.Quotient.lift_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    chartPolyAlg, AlgHom.comp_apply, pluckerEval, MvPolynomial.aeval_X, AlgHom.map_det]
  congr 1; ext r c
  simp [Matrix.map_apply, Matrix.of_apply]

private lemma chartHom_special (k : Type u) [CommRing k] :
    chartHom k (pluckerCoord k (bigIdx 0)) = 1 ∧
    chartHom k (pluckerCoord k (bigIdx 2)) = MvPolynomial.X 1 ∧
    chartHom k (pluckerCoord k (bigIdx 3)) = -MvPolynomial.X 2 ∧
    chartHom k (pluckerCoord k (yIdx 1)) =
      MvPolynomial.X 4 * MvPolynomial.X 8 - MvPolynomial.X 5 * MvPolynomial.X 7 := by
  have eval3 : ∀ (a b c : Fin 6) (hab : a < b) (hbc : b < c),
      chartHom k (pluckerCoord k (mkIdx3 a b c hab hbc)) =
        Matrix.det
          (Matrix.of fun r j : Fin 3 => chartMatrix k r ((![a, b, c] : Fin 3 → Fin 6) j)) := by
    intro a b c hab hbc
    rw [chartHom_coord]
    obtain ⟨h0, h1, h2⟩ := orderEmbOfFin_mkIdx3 a b c hab hbc
    congr 1; ext r j; fin_cases j <;> simp [h0, h1, h2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [bigIdx, yIdx]; rw [eval3, Matrix.det_fin_three]; simp [chartMatrix]; try ring)

private noncomputable abbrev ChartLoc (k : Type u) [CommRing k] : Type u :=
  Localization.Away ((MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 9) k))

private noncomputable def u23Sub (k : Type u) [CommRing k] (N : ℕ) :
    Submonoid.powers ((MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 9) k)) :=
  ⟨((MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 9) k)) ^ N, N, rfl⟩

private noncomputable def targetExp (N : ℕ) (j : Fin 4) : Fin 9 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    ![0, N - 1, N - 1, 0, j.1, 3 - j.1, 0, 3 - j.1, j.1]

private lemma targetExp_shift (N : ℕ) (hN : 1 ≤ N) (j : Fin 4) :
    targetExp (N + 1) j =
      Finsupp.single (1 : Fin 9) 1 + Finsupp.single (2 : Fin 9) 1 + targetExp N j := by
  ext i
  simp only [targetExp, Finsupp.add_apply, Finsupp.coe_equivFunOnFinite_symm]
  fin_cases i <;> simp <;> omega

private def cayleyWeight : Fin 4 → ℤ
  | 0 => -3
  | 1 => 1
  | 2 => -1
  | 3 => 3

private noncomputable def lambdaPoly (k : Type u) [CommRing k] (N : ℕ)
    (f : MvPolynomial (Fin 9) k) : k :=
  if N = 0 then 0
  else ∑ j : Fin 4, (cayleyWeight j : k) * MvPolynomial.coeff (targetExp N j) f

private lemma coeff_mul_u2u3 (k : Type u) [CommRing k] (d : Fin 9 →₀ ℕ)
    (f : MvPolynomial (Fin 9) k) :
    MvPolynomial.coeff (Finsupp.single 1 1 + Finsupp.single 2 1 + d)
      ((MvPolynomial.X 1 * MvPolynomial.X 2) * f) = MvPolynomial.coeff d f := by
  have h12 : (MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 9) k) =
      MvPolynomial.monomial (Finsupp.single 1 1 + Finsupp.single 2 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  rw [h12, MvPolynomial.coeff_monomial_mul, one_mul]

private lemma lambdaPoly_step (k : Type u) [CommRing k] (N : ℕ) (f : MvPolynomial (Fin 9) k) :
    lambdaPoly k (N + 1) ((MvPolynomial.X 1 * MvPolynomial.X 2) * f) = lambdaPoly k N f := by
  cases N with
  | zero =>
    simp only [lambdaPoly, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    refine Finset.sum_eq_zero fun j _ => ?_
    suffices MvPolynomial.coeff (targetExp 1 j)
        ((MvPolynomial.X 1 * MvPolynomial.X 2) * f) = 0 by rw [this, mul_zero]
    rw [mul_assoc, MvPolynomial.coeff_X_mul', if_neg]
    simp [targetExp]
  | succ M =>
    have hM : 1 ≤ M + 1 := Nat.succ_pos M
    simp only [lambdaPoly, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [targetExp_shift (M + 1) hM j, coeff_mul_u2u3]

private lemma lambdaPoly_shift (k : Type u) [CommRing k] (N t : ℕ)
    (f : MvPolynomial (Fin 9) k) :
    lambdaPoly k (N + t) ((MvPolynomial.X 1 * MvPolynomial.X 2) ^ t * f) = lambdaPoly k N f := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc, lambdaPoly_step, ih]

private lemma lambdaPoly_wellDef (k : Type u) [CommRing k] (N₁ N₂ : ℕ)
    (f₁ f₂ : MvPolynomial (Fin 9) k)
    (h : IsLocalization.mk' (ChartLoc k) f₁ (u23Sub k N₁) =
      IsLocalization.mk' (ChartLoc k) f₂ (u23Sub k N₂)) :
    lambdaPoly k N₁ f₁ = lambdaPoly k N₂ f₂ := by
  rw [IsLocalization.mk'_eq_iff_eq] at h
  obtain ⟨⟨_, c, rfl⟩, hc⟩ := (IsLocalization.eq_iff_exists
    (Submonoid.powers (MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 9) k))
    (ChartLoc k)).mp h
  dsimp only [u23Sub] at hc
  have heq : (MvPolynomial.X 1 * MvPolynomial.X 2) ^ (N₂ + c) * f₁ =
      (MvPolynomial.X 1 * MvPolynomial.X 2) ^ (N₁ + c) * f₂ := by
    simp only [pow_add] at hc ⊢; linear_combination hc
  rw [← lambdaPoly_shift k N₁ (N₂ + c) f₁, ← lambdaPoly_shift k N₂ (N₁ + c) f₂,
    show N₁ + (N₂ + c) = N₂ + (N₁ + c) by omega, heq]

private noncomputable def lambdaLoc (k : Type u) [CommRing k] (z : ChartLoc k) : k :=
  let p := (IsLocalization.surj
    (Submonoid.powers (MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 9) k)) z).choose
  let N := p.2.2.choose
  lambdaPoly k N p.1

private lemma lambdaLoc_mk' (k : Type u) [CommRing k] (N : ℕ) (f : MvPolynomial (Fin 9) k) :
    lambdaLoc k (IsLocalization.mk' (ChartLoc k) f (u23Sub k N)) = lambdaPoly k N f := by
  let z : ChartLoc k := IsLocalization.mk' (ChartLoc k) f (u23Sub k N)
  have hspec := (IsLocalization.surj
    (Submonoid.powers (MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 9) k)) z).choose_spec
  set p := (IsLocalization.surj
    (Submonoid.powers (MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 9) k)) z).choose
  have hN : (MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 9) k) ^ p.2.2.choose =
      p.2.1 := p.2.2.choose_spec
  have hmk : IsLocalization.mk' (ChartLoc k) p.1 (u23Sub k p.2.2.choose) = z := by
    rw [IsLocalization.mk'_eq_iff_eq_mul]
    dsimp only [u23Sub]
    simpa only [hN] using hspec.symm
  exact lambdaPoly_wellDef k p.2.2.choose N p.1 f hmk

private lemma lambdaLoc_zero (k : Type u) [CommRing k] : lambdaLoc k 0 = 0 := by
  have h0 : (0 : ChartLoc k) = IsLocalization.mk' (ChartLoc k) 0 (u23Sub k 0) := by
    simp [IsLocalization.mk'_zero]
  rw [h0, lambdaLoc_mk', lambdaPoly, if_pos rfl]

private lemma lambdaLoc_add (k : Type u) [CommRing k] (x y : ChartLoc k) :
    lambdaLoc k (x + y) = lambdaLoc k x + lambdaLoc k y := by
  obtain ⟨⟨fx, ⟨_, Nx, rfl⟩⟩, hfx⟩ := IsLocalization.surj
    (Submonoid.powers (MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 9) k)) x
  obtain ⟨⟨fy, ⟨_, Ny, rfl⟩⟩, hfy⟩ := IsLocalization.surj
    (Submonoid.powers (MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 9) k)) y
  have hx : x = IsLocalization.mk' (ChartLoc k) fx (u23Sub k Nx) :=
    ((IsLocalization.mk'_eq_iff_eq_mul).mpr hfx.symm).symm
  have hy : y = IsLocalization.mk' (ChartLoc k) fy (u23Sub k Ny) :=
    ((IsLocalization.mk'_eq_iff_eq_mul).mpr hfy.symm).symm
  let u : MvPolynomial (Fin 9) k := MvPolynomial.X 1 * MvPolynomial.X 2
  have hxy : x + y = IsLocalization.mk' (ChartLoc k) (u ^ Ny * fx + u ^ Nx * fy)
      (u23Sub k (Nx + Ny)) := by
    symm
    rw [IsLocalization.mk'_eq_iff_eq_mul, add_mul]
    have dadd : ((u23Sub k (Nx + Ny) : Submonoid.powers u) : MvPolynomial (Fin 9) k) =
        u ^ Nx * u ^ Ny := pow_add u Nx Ny
    have sx : x * algebraMap _ (ChartLoc k) (u ^ Nx) = algebraMap _ (ChartLoc k) fx := hfx
    have sy : y * algebraMap _ (ChartLoc k) (u ^ Ny) = algebraMap _ (ChartLoc k) fy := hfy
    rw [dadd, map_mul, ← mul_assoc, sx,
      show y * (algebraMap _ (ChartLoc k) (u ^ Nx) * algebraMap _ (ChartLoc k) (u ^ Ny)) =
        (y * algebraMap _ (ChartLoc k) (u ^ Ny)) * algebraMap _ (ChartLoc k) (u ^ Nx) by ring,
      sy, map_add, map_mul, map_mul]
    ring
  rw [hxy, hx, hy, lambdaLoc_mk', lambdaLoc_mk', lambdaLoc_mk']
  have hadd : ∀ (N : ℕ) (a b : MvPolynomial (Fin 9) k),
      lambdaPoly k N (a + b) = lambdaPoly k N a + lambdaPoly k N b := by
    intro N a b
    by_cases hN : N = 0
    · simp [lambdaPoly, hN]
    · simp only [lambdaPoly, hN, ↓reduceIte, MvPolynomial.coeff_add, mul_add,
        Finset.sum_add_distrib]
  rw [hadd, lambdaPoly_shift k Nx Ny fx, add_comm Nx Ny, lambdaPoly_shift k Ny Nx fy]

private lemma lambdaLoc_neg (k : Type u) [CommRing k] (x : ChartLoc k) :
    lambdaLoc k (-x) = -lambdaLoc k x :=
  eq_neg_of_add_eq_zero_left (by rw [← lambdaLoc_add, neg_add_cancel, lambdaLoc_zero])

private lemma lambdaLoc_smul (k : Type u) [CommRing k] (c : k) (x : ChartLoc k) :
    lambdaLoc k (algebraMap (MvPolynomial (Fin 9) k) (ChartLoc k) (MvPolynomial.C c) * x) =
      c * lambdaLoc k x := by
  obtain ⟨⟨fx, ⟨_, Nx, rfl⟩⟩, hfx⟩ := IsLocalization.surj
    (Submonoid.powers (MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 9) k)) x
  have hx : x = IsLocalization.mk' (ChartLoc k) fx (u23Sub k Nx) :=
    ((IsLocalization.mk'_eq_iff_eq_mul).mpr hfx.symm).symm
  have hcx : algebraMap (MvPolynomial (Fin 9) k) (ChartLoc k) (MvPolynomial.C c) * x =
      IsLocalization.mk' (ChartLoc k) (MvPolynomial.C c * fx) (u23Sub k Nx) := by
    symm
    rw [IsLocalization.mk'_eq_iff_eq_mul, mul_assoc]
    have sx : x * algebraMap _ (ChartLoc k) ((u23Sub k Nx : Submonoid.powers _) :
        MvPolynomial (Fin 9) k) = algebraMap _ (ChartLoc k) fx := hfx
    rw [sx, map_mul]
  rw [hcx, hx, lambdaLoc_mk', lambdaLoc_mk']
  by_cases hN : Nx = 0
  · simp [lambdaPoly, hN]
  · simp only [lambdaPoly, hN, ↓reduceIte, MvPolynomial.coeff_C_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring

private lemma lambdaPoly_u3_pow_zero (k : Type u) [CommRing k] (n : ℕ)
    (f : MvPolynomial (Fin 9) k) :
    lambdaPoly k n (f * (MvPolynomial.X 2) ^ n) = 0 := by
  cases n with
  | zero => simp [lambdaPoly]
  | succ m =>
    simp only [lambdaPoly, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    suffices MvPolynomial.coeff (targetExp (m + 1) j) (f * MvPolynomial.X 2 ^ (m + 1)) = 0 by
      rw [this, mul_zero]
    have hpow : (MvPolynomial.X 2 : MvPolynomial (Fin 9) k) ^ (m + 1) =
        MvPolynomial.monomial (Finsupp.single 2 (m + 1)) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial]
    rw [mul_comm, hpow, MvPolynomial.coeff_monomial_mul']
    have hnot : ¬ (Finsupp.single (2 : Fin 9) (m + 1) ≤ targetExp (m + 1) j) := by
      intro hle
      have h2 := hle (2 : Fin 9)
      simp only [targetExp, Finsupp.single_eq_same,
        Finsupp.coe_equivFunOnFinite_symm] at h2
      change m + 1 ≤ m at h2; omega
    exact if_neg hnot

private lemma lambdaPoly_u2_pow_zero (k : Type u) [CommRing k] (n : ℕ)
    (f : MvPolynomial (Fin 9) k) :
    lambdaPoly k n (f * (MvPolynomial.X 1) ^ n) = 0 := by
  cases n with
  | zero => simp [lambdaPoly]
  | succ m =>
    simp only [lambdaPoly, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    suffices MvPolynomial.coeff (targetExp (m + 1) j) (f * MvPolynomial.X 1 ^ (m + 1)) = 0 by
      rw [this, mul_zero]
    have hpow : (MvPolynomial.X 1 : MvPolynomial (Fin 9) k) ^ (m + 1) =
        MvPolynomial.monomial (Finsupp.single 1 (m + 1)) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial]
    rw [mul_comm, hpow, MvPolynomial.coeff_monomial_mul']
    have hnot : ¬ (Finsupp.single (1 : Fin 9) (m + 1) ≤ targetExp (m + 1) j) := by
      intro hle
      have h1 := hle (1 : Fin 9)
      simp only [targetExp, Finsupp.single_eq_same,
        Finsupp.coe_equivFunOnFinite_symm] at h1
      change m + 1 ≤ m at h1; omega
    exact if_neg hnot

private lemma lambdaPoly_cocycle (k : Type u) [CommRing k] :
    lambdaPoly k 1
      (-((MvPolynomial.X 4 * MvPolynomial.X 8 - MvPolynomial.X 5 * MvPolynomial.X 7) ^ 3)) =
      -(12 : k) := by
  let a2 : MvPolynomial (Fin 9) k := MvPolynomial.X 4
  let a3 : MvPolynomial (Fin 9) k := MvPolynomial.X 5
  let b2 : MvPolynomial (Fin 9) k := MvPolynomial.X 7
  let b3 : MvPolynomial (Fin 9) k := MvPolynomial.X 8
  let mExp : ℕ → Fin 9 →₀ ℕ := fun r =>
    r • Finsupp.single (4 : Fin 9) 1 + (3 - r) • Finsupp.single (5 : Fin 9) 1 +
    (3 - r) • Finsupp.single (7 : Fin 9) 1 + r • Finsupp.single (8 : Fin 9) 1
  have hexp : -((a2 * b3 - a3 * b2) ^ 3) =
      -MvPolynomial.monomial (mExp 3) 1 +
      MvPolynomial.C (3 : k) * MvPolynomial.monomial (mExp 2) 1 -
      MvPolynomial.C (3 : k) * MvPolynomial.monomial (mExp 1) 1 +
      MvPolynomial.monomial (mExp 0) 1 := by
    have hsub : -((a2 * b3 - a3 * b2) ^ 3) =
        -(a2 ^ 3 * b3 ^ 3) + MvPolynomial.C (3 : k) * (a2 ^ 2 * a3 * b2 * b3 ^ 2) -
        MvPolynomial.C (3 : k) * (a2 * a3 ^ 2 * b2 ^ 2 * b3) + a3 ^ 3 * b2 ^ 3 := by
      simp only [map_ofNat]; ring
    rw [hsub]
    have hmon : ∀ (e4 e5 e7 e8 : ℕ),
        a2 ^ e4 * a3 ^ e5 * b2 ^ e7 * b3 ^ e8 =
          MvPolynomial.monomial
            (e4 • Finsupp.single 4 1 + e5 • Finsupp.single 5 1 +
             e7 • Finsupp.single 7 1 + e8 • Finsupp.single 8 1) (1 : k) := by
      intro e4 e5 e7 e8
      simp only [a2, a3, b2, b3, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
        mul_one, smul_eq_mul, Finsupp.smul_single]
    have t3 := hmon 3 0 0 3
    have t2 := hmon 2 1 1 2
    have t1 := hmon 1 2 2 1
    have t0 := hmon 0 3 3 0
    simp only [pow_zero, pow_one, mul_one, one_mul] at t3 t2 t1 t0
    rw [t3, t2, t1, t0]
  have hmCoeff : ∀ (r : ℕ) (j : Fin 4), r < 4 →
      MvPolynomial.coeff (targetExp 1 j) (MvPolynomial.monomial (mExp r) (1 : k)) =
        if r = j.1 then 1 else 0 := by
    intro r j hr
    rw [MvPolynomial.coeff_monomial]
    by_cases h : r = j.1
    · rw [if_pos, if_pos h]
      subst h; ext i
      simp only [mExp, targetExp, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.coe_equivFunOnFinite_symm]
      fin_cases i <;> fin_cases j <;> simp
    · rw [if_neg, if_neg h]
      intro heq
      have h4 := Finsupp.ext_iff.mp heq 4
      simp [mExp, targetExp] at h4
      omega
  change lambdaPoly k 1 (-((a2 * b3 - a3 * b2) ^ 3)) = -(12 : k)
  rw [hexp, lambdaPoly, if_neg one_ne_zero, Fin.sum_univ_four]
  simp only [cayleyWeight, MvPolynomial.coeff_add, MvPolynomial.coeff_sub,
    MvPolynomial.coeff_neg, MvPolynomial.coeff_C_mul,
    hmCoeff 0 _ (by omega), hmCoeff 1 _ (by omega),
    hmCoeff 2 _ (by omega), hmCoeff 3 _ (by omega)]
  norm_num

/-! ### Part B.5: Vanishing of `lambdaLoc` on `D_+(p₂ p₃)` via basis generators -/

private noncomputable def chartInv23 (k : Type u) [CommRing k] : ChartLoc k :=
  IsLocalization.mk' (ChartLoc k) 1 (u23Sub k 1)

private lemma chartInv23_mul (k : Type u) [CommRing k] :
    algebraMap (MvPolynomial (Fin 9) k) (ChartLoc k) (MvPolynomial.X 1 * MvPolynomial.X 2) *
      chartInv23 k = 1 := by
  have h := IsLocalization.mk'_spec' (ChartLoc k) (1 : MvPolynomial (Fin 9) k) (u23Sub k 1)
  have hden : ((u23Sub k 1 :
      Submonoid.powers (MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 9) k)) :
      MvPolynomial (Fin 9) k) = MvPolynomial.X 1 * MvPolynomial.X 2 := pow_one _
  rw [hden, map_one] at h
  exact h

private noncomputable def chartInv2 (k : Type u) [CommRing k] : ChartLoc k :=
  algebraMap (MvPolynomial (Fin 9) k) (ChartLoc k) (MvPolynomial.X 2) * chartInv23 k

private noncomputable def chartInv3 (k : Type u) [CommRing k] : ChartLoc k :=
  algebraMap (MvPolynomial (Fin 9) k) (ChartLoc k) (MvPolynomial.X 1) * chartInv23 k

private lemma chartInv2_mul (k : Type u) [CommRing k] :
    algebraMap (MvPolynomial (Fin 9) k) (ChartLoc k) (MvPolynomial.X 1) * chartInv2 k = 1 := by
  dsimp only [chartInv2]
  rw [← mul_assoc, ← map_mul]
  exact chartInv23_mul k

private lemma chartInv3_mul (k : Type u) [CommRing k] :
    algebraMap (MvPolynomial (Fin 9) k) (ChartLoc k) (MvPolynomial.X 2) * chartInv3 k = 1 := by
  dsimp only [chartInv3]
  rw [← mul_assoc, ← map_mul, mul_comm (MvPolynomial.X 2) (MvPolynomial.X 1)]
  exact chartInv23_mul k

private lemma chartInv2_mul_inv3 (k : Type u) [CommRing k] :
    chartInv2 k * chartInv3 k = chartInv23 k := by
  let ι := algebraMap (MvPolynomial (Fin 9) k) (ChartLoc k)
  calc
    (ι (MvPolynomial.X 2) * chartInv23 k) * (ι (MvPolynomial.X 1) * chartInv23 k)
        = (ι (MvPolynomial.X 1 * MvPolynomial.X 2) * chartInv23 k) * chartInv23 k := by
          rw [map_mul]; ring
    _ = chartInv23 k := by rw [chartInv23_mul, one_mul]

private noncomputable def chartRatioUnit (k : Type u) [CommRing k] : (ChartLoc k)ˣ where
  val := algebraMap (MvPolynomial (Fin 9) k) (ChartLoc k) (MvPolynomial.X 2) * chartInv2 k
  inv := algebraMap (MvPolynomial (Fin 9) k) (ChartLoc k) (MvPolynomial.X 1) * chartInv3 k
  val_inv := by
    let ι := algebraMap (MvPolynomial (Fin 9) k) (ChartLoc k)
    calc
      (ι (MvPolynomial.X 2) * chartInv2 k) * (ι (MvPolynomial.X 1) * chartInv3 k)
          = (ι (MvPolynomial.X 1) * chartInv2 k) * (ι (MvPolynomial.X 2) * chartInv3 k) := by ring
      _ = 1 := by rw [chartInv2_mul, chartInv3_mul, mul_one]
  inv_val := by
    let ι := algebraMap (MvPolynomial (Fin 9) k) (ChartLoc k)
    calc
      (ι (MvPolynomial.X 1) * chartInv3 k) * (ι (MvPolynomial.X 2) * chartInv2 k)
          = (ι (MvPolynomial.X 1) * chartInv2 k) * (ι (MvPolynomial.X 2) * chartInv3 k) := by ring
      _ = 1 := by rw [chartInv2_mul, chartInv3_mul, mul_one]

private noncomputable def d23Gen (k : Type u) [CommRing k] (e : (Fin 8 → ℕ) × ℤ) : ChartLoc k :=
  let ι := algebraMap (MvPolynomial (Fin 9) k) (ChartLoc k)
  let inv2 := chartInv2 k
  inv2 ^ e.1 0 *
  (ι (MvPolynomial.X 0) * inv2) ^ e.1 1 *
  (ι (MvPolynomial.X 3) - ι (MvPolynomial.X 0) * inv2 * ι (MvPolynomial.X 4)) ^ e.1 2 *
  (ι (MvPolynomial.X 4) * inv2) ^ e.1 3 *
  (ι (MvPolynomial.X 5) - ι (MvPolynomial.X 2) * inv2 * ι (MvPolynomial.X 4)) ^ e.1 4 *
  (ι (MvPolynomial.X 6) - ι (MvPolynomial.X 0) * inv2 * ι (MvPolynomial.X 7)) ^ e.1 5 *
  (ι (MvPolynomial.X 7) * inv2) ^ e.1 6 *
  (ι (MvPolynomial.X 8) - ι (MvPolynomial.X 2) * inv2 * ι (MvPolynomial.X 7)) ^ e.1 7 *
  ((chartRatioUnit k ^ e.2 : (ChartLoc k)ˣ) : ChartLoc k)

private lemma d23Gen_zero (k : Type u) [CommRing k] : d23Gen k (0, 0) = 1 := by
  simp [d23Gen]

private lemma d23Gen_mul (k : Type u) [CommRing k] (e f : (Fin 8 → ℕ) × ℤ) :
    d23Gen k e * d23Gen k f = d23Gen k (e.1 + f.1, e.2 + f.2) := by
  simp only [d23Gen, Pi.add_apply, pow_add, zpow_add, Units.val_mul]
  ring

private noncomputable def d23Span (k : Type u) [CommRing k] : Set (ChartLoc k) :=
  {z | ∃ (m : ℕ) (c : Fin m → k) (e : Fin m → (Fin 8 → ℕ) × ℤ),
    z = ∑ i : Fin m,
      algebraMap (MvPolynomial (Fin 9) k) (ChartLoc k) (MvPolynomial.C (c i)) * d23Gen k (e i)}

private lemma d23Span_gen (k : Type u) [CommRing k] (e : (Fin 8 → ℕ) × ℤ) :
    d23Gen k e ∈ d23Span k :=
  ⟨1, fun _ => 1, fun _ => e, by simp⟩

private lemma d23Span_one (k : Type u) [CommRing k] : (1 : ChartLoc k) ∈ d23Span k := by
  rw [← d23Gen_zero k]; exact d23Span_gen k (0, 0)

private lemma d23Span_zero (k : Type u) [CommRing k] : (0 : ChartLoc k) ∈ d23Span k :=
  ⟨0, Fin.elim0, Fin.elim0, by simp⟩

private lemma d23Span_smul (k : Type u) [CommRing k] (a : k) {z : ChartLoc k}
    (hz : z ∈ d23Span k) :
    algebraMap (MvPolynomial (Fin 9) k) (ChartLoc k) (MvPolynomial.C a) * z ∈ d23Span k := by
  obtain ⟨m, c, e, rfl⟩ := hz
  refine ⟨m, fun i => a * c i, e, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by rw [map_mul, map_mul, mul_assoc]

private lemma d23Span_add (k : Type u) [CommRing k] {x y : ChartLoc k}
    (hx : x ∈ d23Span k) (hy : y ∈ d23Span k) : x + y ∈ d23Span k := by
  obtain ⟨mx, cx, ex, rfl⟩ := hx
  obtain ⟨my, cy, ey, rfl⟩ := hy
  refine ⟨mx + my, Fin.addCases cx cy, Fin.addCases ex ey, ?_⟩
  rw [Fin.sum_univ_add]
  simp [Fin.addCases_left, Fin.addCases_right]

private lemma d23Span_neg (k : Type u) [CommRing k] {x : ChartLoc k} (hx : x ∈ d23Span k) :
    -x ∈ d23Span k := by
  have h := d23Span_smul k (-1) hx
  simpa using h

private lemma d23Span_sub (k : Type u) [CommRing k] {x y : ChartLoc k}
    (hx : x ∈ d23Span k) (hy : y ∈ d23Span k) : x - y ∈ d23Span k := by
  rw [sub_eq_add_neg]; exact d23Span_add k hx (d23Span_neg k hy)

private lemma d23Span_mul (k : Type u) [CommRing k] {x y : ChartLoc k}
    (hx : x ∈ d23Span k) (hy : y ∈ d23Span k) : x * y ∈ d23Span k := by
  obtain ⟨mx, cx, ex, rfl⟩ := hx
  obtain ⟨my, cy, ey, rfl⟩ := hy
  let eqv : Fin (mx * my) ≃ Fin mx × Fin my := finProdFinEquiv.symm
  refine ⟨mx * my, fun t => cx (eqv t).1 * cy (eqv t).2,
    fun t => ((ex (eqv t).1).1 + (ey (eqv t).2).1, (ex (eqv t).1).2 + (ey (eqv t).2).2), ?_⟩
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  symm
  refine (Equiv.sum_comp eqv fun p : Fin mx × Fin my =>
    algebraMap (MvPolynomial (Fin 9) k) (ChartLoc k) (MvPolynomial.C (cx p.1 * cy p.2)) *
      d23Gen k ((ex p.1).1 + (ey p.2).1, (ex p.1).2 + (ey p.2).2)).trans ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_mul, map_mul, ← d23Gen_mul]
  ring

private lemma d23Span_pow (k : Type u) [CommRing k] {x : ChartLoc k} (hx : x ∈ d23Span k)
    (n : ℕ) : x ^ n ∈ d23Span k := by
  induction n with
  | zero => simpa using d23Span_one k
  | succ n ih => rw [pow_succ]; exact d23Span_mul k ih hx

private lemma chartCoord_mul_inv2_mem_d23Span (k : Type u) [CommRing k] (I : PluckerIdx 3 6) :
    algebraMap (MvPolynomial (Fin 9) k) (ChartLoc k) (chartHom k (pluckerCoord k I)) *
      chartInv2 k ∈ d23Span k := by
  let ι := algebraMap (MvPolynomial (Fin 9) k) (ChartLoc k)
  let inv2 := chartInv2 k
  let u1 := ι (MvPolynomial.X 0)
  let u2 := ι (MvPolynomial.X 1)
  let u3 := ι (MvPolynomial.X 2)
  let a1 := ι (MvPolynomial.X 3)
  let a2 := ι (MvPolynomial.X 4)
  let a3 := ι (MvPolynomial.X 5)
  let b1 := ι (MvPolynomial.X 6)
  let b2 := ι (MvPolynomial.X 7)
  let b3 := ι (MvPolynomial.X 8)
  let M2 : Matrix (Fin 3) (Fin 6) (ChartLoc k) :=
    ![![a1 - u1 * inv2 * a2, b1 - u1 * inv2 * b2, 0, 1, -(u1 * inv2), 0],
      ![a2 * inv2, b2 * inv2, -1, 0, inv2, 0],
      ![a3 - u3 * inv2 * a2, b3 - u3 * inv2 * b2, 0, 0, -(u3 * inv2), 1]]
  let E : Matrix (Fin 3) (Fin 3) (ChartLoc k) :=
    ![![1, u1, 0], ![0, u2, 0], ![0, u3, 1]]
  have hdetE : E.det = u2 := by
    rw [Matrix.det_fin_three]; simp [E]
  have hu2inv : u2 * inv2 = 1 := chartInv2_mul k
  have hEM2 : ∀ (r : Fin 3) (c : Fin 6),
      ι (chartMatrix k r c) = (E * M2) r c := by
    have hmul_a : u2 * (a2 * inv2) = a2 := by
      calc u2 * (a2 * inv2) = a2 * (u2 * inv2) := by ring
        _ = a2 := by rw [hu2inv, mul_one]
    have hmul_b : u2 * (b2 * inv2) = b2 := by
      calc u2 * (b2 * inv2) = b2 * (u2 * inv2) := by ring
        _ = b2 := by rw [hu2inv, mul_one]
    intro r c
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases r <;> fin_cases c <;>
      simp [chartMatrix, E, M2, hu2inv, hmul_a, hmul_b] <;> ring
  have hdet : ι (chartHom k (pluckerCoord k I)) * inv2 =
      Matrix.det (Matrix.of fun r c : Fin 3 => M2 r (I.1.orderEmbOfFin I.2 c)) := by
    rw [chartHom_coord, RingHom.map_det]
    have hsub : (RingHom.mapMatrix ι)
        (Matrix.of fun r c : Fin 3 => chartMatrix k r (I.1.orderEmbOfFin I.2 c)) =
        E * Matrix.of (fun r c : Fin 3 => M2 r (I.1.orderEmbOfFin I.2 c)) := by
      ext r c
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hEM2,
        Matrix.mul_apply]
    rw [hsub, Matrix.det_mul, hdetE, mul_right_comm, hu2inv, one_mul]
  have sgen : ∀ idx : Fin 8, d23Gen k (Pi.single idx 1, 0) ∈ d23Span k :=
    fun idx => d23Span_gen k _
  have hentry : ∀ (r : Fin 3) (c : Fin 6), M2 r c ∈ d23Span k := by
    have g0 : inv2 ∈ d23Span k := by simpa [d23Gen, Pi.single_apply] using sgen 0
    have g1 : u1 * inv2 ∈ d23Span k := by simpa [d23Gen, Pi.single_apply] using sgen 1
    have g2 : a1 - u1 * inv2 * a2 ∈ d23Span k := by simpa [d23Gen, Pi.single_apply] using sgen 2
    have g3 : a2 * inv2 ∈ d23Span k := by simpa [d23Gen, Pi.single_apply] using sgen 3
    have g4 : a3 - u3 * inv2 * a2 ∈ d23Span k := by simpa [d23Gen, Pi.single_apply] using sgen 4
    have g5 : b1 - u1 * inv2 * b2 ∈ d23Span k := by simpa [d23Gen, Pi.single_apply] using sgen 5
    have g6 : b2 * inv2 ∈ d23Span k := by simpa [d23Gen, Pi.single_apply] using sgen 6
    have g7 : b3 - u3 * inv2 * b2 ∈ d23Span k := by simpa [d23Gen, Pi.single_apply] using sgen 7
    have g8 : u3 * inv2 ∈ d23Span k := by
      simpa [d23Gen, chartRatioUnit] using d23Span_gen k (0, 1)
    intro r c
    fin_cases r <;> fin_cases c <;> dsimp only [M2]
    · exact g2
    · exact g5
    · exact d23Span_zero k
    · exact d23Span_one k
    · exact d23Span_neg k g1
    · exact d23Span_zero k
    · exact g3
    · exact g6
    · exact d23Span_neg k (d23Span_one k)
    · exact d23Span_zero k
    · exact g0
    · exact d23Span_zero k
    · exact g4
    · exact g7
    · exact d23Span_zero k
    · exact d23Span_zero k
    · exact d23Span_neg k g8
    · exact d23Span_one k
  rw [hdet, Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  have hp : ∀ c0 c1 c2 : Fin 3,
      M2 0 (I.1.orderEmbOfFin I.2 c0) * M2 1 (I.1.orderEmbOfFin I.2 c1) *
        M2 2 (I.1.orderEmbOfFin I.2 c2) ∈ d23Span k :=
    fun c0 c1 c2 => d23Span_mul k (d23Span_mul k (hentry _ _) (hentry _ _)) (hentry _ _)
  exact d23Span_sub k
    (d23Span_add k
      (d23Span_add k (d23Span_sub k (d23Span_sub k (hp 0 1 2) (hp 0 2 1)) (hp 1 0 2)) (hp 1 2 0))
      (hp 2 0 1))
    (hp 2 1 0)

private lemma chartB23_mem_d23Span (k : Type u) [CommRing k] (n : ℕ)
    {a : PluckerRing k 3 6} (ha : a ∈ pluckerGrading k 3 6 (2 * n)) :
    (-1 : ChartLoc k) ^ n *
      algebraMap (MvPolynomial (Fin 9) k) (ChartLoc k) (chartHom k a) *
      chartInv23 k ^ n ∈ d23Span k := by
  obtain ⟨P, hP, rfl⟩ := ha
  let ι := algebraMap (MvPolynomial (Fin 9) k) (ChartLoc k)
  have hneg : (-1 : ChartLoc k) ^ n ∈ d23Span k :=
    d23Span_pow k (d23Span_neg k (d23Span_one k)) n
  rw [mul_assoc]
  refine d23Span_mul k hneg ?_
  have hratio_inv : ι (MvPolynomial.X 1) * chartInv3 k ∈ d23Span k := by
    simpa [d23Gen, zpow_neg_one, chartRatioUnit] using d23Span_gen k (0, -1)
  have hq : chartHom k ((Ideal.Quotient.mkₐ k (pluckerIdeal k 3 6)).toLinearMap P) =
      chartPolyAlg k P := rfl
  rw [hq]
  rw [P.as_sum, map_sum, map_sum, Finset.sum_mul]
  have hsum_mem : ∀ (s : Finset (PluckerIdx 3 6 →₀ ℕ))
      (t : (PluckerIdx 3 6 →₀ ℕ) → ChartLoc k),
      (∀ d ∈ s, t d ∈ d23Span k) → (∑ d ∈ s, t d) ∈ d23Span k := by
    intro s t ht
    classical
    induction s using Finset.induction_on with
    | empty => simpa using d23Span_zero k
    | insert d s hd ih =>
      rw [Finset.sum_insert hd]
      exact d23Span_add k (ht d (Finset.mem_insert_self d s))
        (ih fun x hx => ht x (Finset.mem_insert_of_mem hx))
  refine hsum_mem P.support _ fun d hd => ?_
  have hdn : ∑ J ∈ d.support, d J = 2 * n := by
    have h1 := hP (MvPolynomial.mem_support_iff.mp hd)
    simpa only [Finsupp.weight_apply, Finsupp.linearCombination_apply, Finsupp.sum,
      Pi.one_apply, smul_eq_mul, mul_one] using h1
  have hmon : ι (chartPolyAlg k (MvPolynomial.monomial d (P.coeff d))) * chartInv23 k ^ n =
      ι (MvPolynomial.C (P.coeff d)) *
        ((∏ J ∈ d.support,
            (ι (chartHom k (pluckerCoord k J)) * chartInv2 k) ^ d J) *
          (ι (MvPolynomial.X 1) * chartInv3 k) ^ n) := by
    rw [MvPolynomial.monomial_eq, map_mul, show chartPolyAlg k (MvPolynomial.C (P.coeff d)) =
        MvPolynomial.C (P.coeff d) from AlgHom.commutes (chartPolyAlg k) (P.coeff d),
      Finsupp.prod, map_prod, map_mul, map_prod, mul_assoc]
    congr 1
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdn, map_pow]
    have hcoord : ∀ J, chartPolyAlg k (MvPolynomial.X J) = chartHom k (pluckerCoord k J) :=
      fun _ => rfl
    simp only [hcoord]
    have hinv : chartInv2 k ^ (2 * n) * (ι (MvPolynomial.X 1) ^ n * chartInv3 k ^ n) =
        chartInv23 k ^ n := by
      calc
        chartInv2 k ^ (2 * n) * (ι (MvPolynomial.X 1) ^ n * chartInv3 k ^ n)
            = (ι (MvPolynomial.X 1) * chartInv2 k) ^ n * (chartInv2 k * chartInv3 k) ^ n := by
              rw [two_mul, pow_add, mul_pow, mul_pow]; ring
        _ = chartInv23 k ^ n := by rw [chartInv2_mul, one_pow, one_mul, chartInv2_mul_inv3]
    rw [mul_assoc, hinv]
  rw [hmon]
  refine d23Span_smul k (P.coeff d) (d23Span_mul k ?_ (d23Span_pow k hratio_inv n))
  have hprod_mem : ∀ (s : Finset (PluckerIdx 3 6)),
      (∏ J ∈ s, (ι (chartHom k (pluckerCoord k J)) * chartInv2 k) ^ d J) ∈ d23Span k := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using d23Span_one k
    | insert J s hJ ih =>
      rw [Finset.prod_insert hJ]
      exact d23Span_mul k (d23Span_pow k (chartCoord_mul_inv2_mem_d23Span k J) (d J)) ih
  exact hprod_mem d.support

private lemma coeff_zero_of_support_avoid (k : Type u) [CommRing k]
    {g : MvPolynomial (Fin 9) k} {i₁ i₂ : Fin 9}
    (hg : ∀ d ∈ g.support, 1 ≤ d i₁ + d i₂) (f : MvPolynomial (Fin 9) k)
    {μ : Fin 9 →₀ ℕ} (hμ : μ i₁ = 0 ∧ μ i₂ = 0) :
    MvPolynomial.coeff μ (g * f) = 0 := by
  classical
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hsum : p.1 + p.2 = μ := Finset.mem_antidiagonal.mp hp
  by_cases h1 : p.1 ∈ g.support
  · exfalso
    have hge := hg p.1 h1
    have ha := Finsupp.ext_iff.mp hsum i₁
    have hb := Finsupp.ext_iff.mp hsum i₂
    simp only [Finsupp.add_apply, hμ.1, hμ.2] at ha hb
    omega
  · rw [MvPolynomial.notMem_support_iff.mp h1, zero_mul]

private lemma lambdaPoly_core_zero (k : Type u) [CommRing k]
    (N A2 A3 P2 P3 Q2 Q3 : ℕ) (hN : 1 ≤ N)
    (hsum : A2 + A3 + P2 + P3 + Q2 + Q3 ≤ 2 * N) :
    lambdaPoly k N
      ((MvPolynomial.X 1 : MvPolynomial (Fin 9) k) ^ A2 *
       MvPolynomial.X 2 ^ A3 *
       MvPolynomial.X 4 ^ P2 *
       (MvPolynomial.X 1 * MvPolynomial.X 5 - MvPolynomial.X 2 * MvPolynomial.X 4) ^ P3 *
       MvPolynomial.X 7 ^ Q2 *
       (MvPolynomial.X 1 * MvPolynomial.X 8 - MvPolynomial.X 2 * MvPolynomial.X 7) ^ Q3) = 0 := by
  let u2 : MvPolynomial (Fin 9) k := MvPolynomial.X 1
  let u3 : MvPolynomial (Fin 9) k := MvPolynomial.X 2
  let a2 : MvPolynomial (Fin 9) k := MvPolynomial.X 4
  let a3 : MvPolynomial (Fin 9) k := MvPolynomial.X 5
  let b2 : MvPolynomial (Fin 9) k := MvPolynomial.X 7
  let b3 : MvPolynomial (Fin 9) k := MvPolynomial.X 8
  let poly : MvPolynomial (Fin 9) k :=
    u2 ^ A2 * u3 ^ A3 * a2 ^ P2 * (u2 * a3 - u3 * a2) ^ P3 * b2 ^ Q2 * (u2 * b3 - u3 * b2) ^ Q3
  have hexp : poly = ∑ r ∈ Finset.range (P3 + 1), ∑ s ∈ Finset.range (Q3 + 1),
      MvPolynomial.C
        ((-1 : k) ^ (P3 - r + (Q3 - s)) * (P3.choose r : k) * (Q3.choose s : k)) *
      MvPolynomial.monomial
        ((A2 + r + s) • Finsupp.single 1 1 +
         (A3 + (P3 - r) + (Q3 - s)) • Finsupp.single 2 1 +
         (P2 + (P3 - r)) • Finsupp.single 4 1 +
         r • Finsupp.single 5 1 +
         (Q2 + (Q3 - s)) • Finsupp.single 7 1 +
         s • Finsupp.single 8 1) 1 := by
    have hbinA : (u2 * a3 - u3 * a2) ^ P3 =
        ∑ r ∈ Finset.range (P3 + 1),
          (u2 * a3) ^ r * (-(u3 * a2)) ^ (P3 - r) * (P3.choose r : MvPolynomial (Fin 9) k) := by
      simpa only [sub_eq_add_neg] using (Commute.all (u2 * a3) (-(u3 * a2))).add_pow P3
    have hbinB : (u2 * b3 - u3 * b2) ^ Q3 =
        ∑ s ∈ Finset.range (Q3 + 1),
          (u2 * b3) ^ s * (-(u3 * b2)) ^ (Q3 - s) * (Q3.choose s : MvPolynomial (Fin 9) k) := by
      simpa only [sub_eq_add_neg] using (Commute.all (u2 * b3) (-(u3 * b2))).add_pow Q3
    dsimp only [poly]
    rw [hbinA, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hbinB, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hneg1 : (-(u3 * a2)) ^ (P3 - r) = (-1) ^ (P3 - r) * (u3 * a2) ^ (P3 - r) :=
      neg_pow (u3 * a2) (P3 - r)
    have hneg2 : (-(u3 * b2)) ^ (Q3 - s) = (-1) ^ (Q3 - s) * (u3 * b2) ^ (Q3 - s) :=
      neg_pow (u3 * b2) (Q3 - s)
    rw [hneg1, hneg2, map_mul, map_mul, map_pow, map_neg, map_one, map_natCast, map_natCast,
      pow_add]
    have hvars : u2 ^ (A2 + r + s) * u3 ^ (A3 + (P3 - r) + (Q3 - s)) *
        a2 ^ (P2 + (P3 - r)) * a3 ^ r * b2 ^ (Q2 + (Q3 - s)) * b3 ^ s =
        MvPolynomial.monomial
          ((A2 + r + s) • Finsupp.single 1 1 +
           (A3 + (P3 - r) + (Q3 - s)) • Finsupp.single 2 1 +
           (P2 + (P3 - r)) • Finsupp.single 4 1 +
           r • Finsupp.single 5 1 +
           (Q2 + (Q3 - s)) • Finsupp.single 7 1 +
           s • Finsupp.single 8 1) (1 : k) := by
      simp only [u2, u3, a2, a3, b2, b3, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul, mul_one, Finsupp.smul_single, smul_eq_mul]
    rw [← hvars]
    simp only [pow_add, mul_pow]
    ring
  change lambdaPoly k N poly = 0
  have hN0 : N ≠ 0 := by omega
  rw [lambdaPoly, if_neg hN0, hexp]
  by_cases hcond : P2 + P3 = 3 ∧ Q2 + Q3 = 3 ∧ A2 + 3 = N - 1 ∧ A3 + P3 + Q3 = N + 2
  · obtain ⟨hP, hQ, hA2, hA3⟩ := hcond
    have hPQle : P2 + Q2 ≤ 2 := by omega
    have hcoeff : ∀ j : Fin 4, MvPolynomial.coeff (targetExp N j)
        (∑ r ∈ Finset.range (P3 + 1), ∑ s ∈ Finset.range (Q3 + 1),
          MvPolynomial.C
            ((-1 : k) ^ (P3 - r + (Q3 - s)) * (P3.choose r : k) * (Q3.choose s : k)) *
          MvPolynomial.monomial
            ((A2 + r + s) • Finsupp.single 1 1 +
             (A3 + (P3 - r) + (Q3 - s)) • Finsupp.single 2 1 +
             (P2 + (P3 - r)) • Finsupp.single 4 1 +
             r • Finsupp.single 5 1 +
             (Q2 + (Q3 - s)) • Finsupp.single 7 1 +
             s • Finsupp.single 8 1) 1) =
        (-1 : k) ^ (3 - P2 - Q2) * ((P3.choose (3 - j.1) : ℕ) : k) *
          ((Q3.choose j.1 : ℕ) : k) := by
      intro j
      have hj : j.1 < 4 := j.2
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
      by_cases hrs : 3 - j.1 ≤ P3 ∧ j.1 ≤ Q3
      · rw [Finset.sum_eq_single (3 - j.1), Finset.sum_eq_single j.1]
        · have heq : (A2 + (3 - j.1) + j.1) • Finsupp.single (1 : Fin 9) 1 +
              (A3 + (P3 - (3 - j.1)) + (Q3 - j.1)) • Finsupp.single 2 1 +
              (P2 + (P3 - (3 - j.1))) • Finsupp.single 4 1 +
              (3 - j.1) • Finsupp.single 5 1 +
              (Q2 + (Q3 - j.1)) • Finsupp.single 7 1 +
              j.1 • Finsupp.single 8 1 = targetExp N j := by
            ext i
            simp only [targetExp, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
              Finsupp.coe_equivFunOnFinite_symm]
            fin_cases i <;> simp <;> omega
          rw [if_pos heq, mul_one,
            show P3 - (3 - j.1) + (Q3 - j.1) = 3 - P2 - Q2 by omega]
        · intro s _ hsne
          rw [if_neg, mul_zero]
          intro heq
          have h8 := Finsupp.ext_iff.mp heq 8
          simp [targetExp] at h8
          omega
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · intro r _ hrne
          refine Finset.sum_eq_zero fun s _ => ?_
          rw [if_neg, mul_zero]
          intro heq
          have h5 := Finsupp.ext_iff.mp heq 5
          simp [targetExp] at h5
          omega
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · trans (0 : k)
        · refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s hs => ?_
          have hr' : r ≤ P3 := by have := Finset.mem_range.mp hr; omega
          have hs' : s ≤ Q3 := by have := Finset.mem_range.mp hs; omega
          rw [if_neg, mul_zero]
          intro heq
          have h5 := Finsupp.ext_iff.mp heq 5
          have h8 := Finsupp.ext_iff.mp heq 8
          simp [targetExp] at h5 h8
          omega
        · rcases not_and_or.mp hrs with h1 | h2
          · rw [Nat.choose_eq_zero_of_lt (by omega : P3 < 3 - j.1), Nat.cast_zero, mul_zero,
              zero_mul]
          · rw [Nat.choose_eq_zero_of_lt (by omega : Q3 < j.1), Nat.cast_zero, mul_zero]
    simp only [hcoeff]
    have hfactor : (∑ j : Fin 4, (cayleyWeight j : k) *
        ((-1 : k) ^ (3 - P2 - Q2) * (P3.choose (3 - j.1) : k) * (Q3.choose j.1 : k))) =
        (-1 : k) ^ (3 - P2 - Q2) *
          ((∑ j : Fin 4, cayleyWeight j * (P3.choose (3 - j.1) : ℤ) *
            (Q3.choose j.1 : ℤ) : ℤ) : k) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfactor]
    suffices hsumZ : (∑ j : Fin 4, cayleyWeight j * (P3.choose (3 - j.1) : ℤ) *
        (Q3.choose j.1 : ℤ)) = 0 by
      rw [hsumZ, Int.cast_zero, mul_zero]
    have hP3 : P3 = 3 - P2 := by omega
    have hQ3 : Q3 = 3 - Q2 := by omega
    rw [hP3, hQ3]
    have hP2le : P2 ≤ 2 := by omega
    have hQ2le : Q2 ≤ 2 := by omega
    interval_cases P2 <;> interval_cases Q2 <;> (try omega) <;>
      (rw [Fin.sum_univ_four]; norm_num [cayleyWeight, Nat.choose])
  · refine Finset.sum_eq_zero fun j _ => ?_
    have hj : j.1 < 4 := j.2
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
    suffices h0 : (∑ r ∈ Finset.range (P3 + 1), ∑ s ∈ Finset.range (Q3 + 1),
        (-1 : k) ^ (P3 - r + (Q3 - s)) * (P3.choose r : k) * (Q3.choose s : k) *
        if (A2 + r + s) • Finsupp.single (1 : Fin 9) 1 +
            (A3 + (P3 - r) + (Q3 - s)) • Finsupp.single 2 1 +
            (P2 + (P3 - r)) • Finsupp.single 4 1 +
            r • Finsupp.single 5 1 +
            (Q2 + (Q3 - s)) • Finsupp.single 7 1 +
            s • Finsupp.single 8 1 = targetExp N j then (1 : k) else 0) = 0 by
      rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s hs => ?_
    have hr' : r ≤ P3 := by have := Finset.mem_range.mp hr; omega
    have hs' : s ≤ Q3 := by have := Finset.mem_range.mp hs; omega
    rw [if_neg, mul_zero]
    intro heq
    have h1 := Finsupp.ext_iff.mp heq 1
    have h2 := Finsupp.ext_iff.mp heq 2
    have h4 := Finsupp.ext_iff.mp heq 4
    have h5 := Finsupp.ext_iff.mp heq 5
    have h7 := Finsupp.ext_iff.mp heq 7
    have h8 := Finsupp.ext_iff.mp heq 8
    simp [targetExp] at h1 h2 h4 h5 h7 h8
    exact hcond ⟨by omega, by omega, by omega, by omega⟩

private lemma lambdaLoc_d23Gen_zero (k : Type u) [CommRing k] (e : (Fin 8 → ℕ) × ℤ) :
    lambdaLoc k (d23Gen k e) = 0 := by
  let S : ℕ := e.1 0 + e.1 1 + e.1 2 + e.1 3 + e.1 4 + e.1 5 + e.1 6 + e.1 7
  have hex : ∃ (N A2 A3 : ℕ), 1 ≤ N ∧ S ≤ N ∧
      ((∃ m : ℕ, e.2 = (m : ℤ) ∧ N - S = A2 + m ∧ A3 = N + m) ∨
       (∃ m : ℕ, e.2 = -(m : ℤ) ∧ A2 = N - S + m ∧ N = A3 + m)) := by
    obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg e.2
    · exact ⟨S + m + 1, 1, S + 2 * m + 1, by omega, by omega,
        Or.inl ⟨m, hm, by omega, by omega⟩⟩
    · exact ⟨S + m + 1, 2 * m + 1, S + 1, by omega, by omega,
        Or.inr ⟨m, hm, by omega, by omega⟩⟩
  obtain ⟨N, A2, A3, hN, hNS, hcases⟩ := hex
  have hsum_le : A2 + A3 + (e.1 3 + e.1 4 + e.1 6 + e.1 7) ≤ 2 * N := by
    rcases hcases with ⟨m, _, h1, h2⟩ | ⟨m, _, h1, h2⟩ <;> omega
  let u1 : MvPolynomial (Fin 9) k := MvPolynomial.X 0
  let u2 : MvPolynomial (Fin 9) k := MvPolynomial.X 1
  let u3 : MvPolynomial (Fin 9) k := MvPolynomial.X 2
  let a1 : MvPolynomial (Fin 9) k := MvPolynomial.X 3
  let a2 : MvPolynomial (Fin 9) k := MvPolynomial.X 4
  let a3 : MvPolynomial (Fin 9) k := MvPolynomial.X 5
  let b1 : MvPolynomial (Fin 9) k := MvPolynomial.X 6
  let b2 : MvPolynomial (Fin 9) k := MvPolynomial.X 7
  let b3 : MvPolynomial (Fin 9) k := MvPolynomial.X 8
  let num : MvPolynomial (Fin 9) k :=
    u1 ^ e.1 1 * (u2 * a1 - u1 * a2) ^ e.1 2 * (u2 * b1 - u1 * b2) ^ e.1 5 *
    (u2 ^ A2 * u3 ^ A3 * a2 ^ e.1 3 * (u2 * a3 - u3 * a2) ^ e.1 4 *
     b2 ^ e.1 6 * (u2 * b3 - u3 * b2) ^ e.1 7)
  have hmk : d23Gen k e = IsLocalization.mk' (ChartLoc k) num (u23Sub k N) := by
    symm
    rw [IsLocalization.mk'_eq_iff_eq_mul]
    let ι := algebraMap (MvPolynomial (Fin 9) k) (ChartLoc k)
    have hu2 : ι u2 * chartInv2 k = 1 := chartInv2_mul k
    have hfac : ∀ (x y z : MvPolynomial (Fin 9) k),
        ι u2 * (ι x - ι y * chartInv2 k * ι z) = ι (u2 * x - y * z) := fun x y z => by
      simp only [map_sub, map_mul]
      calc
        ι u2 * (ι x - ι y * chartInv2 k * ι z)
            = ι u2 * ι x - (ι u2 * chartInv2 k) * ι y * ι z := by ring
        _ = ι u2 * ι x - ι y * ι z := by rw [hu2, one_mul]
    have hpow2 : ∀ (x y z : MvPolynomial (Fin 9) k) (m : ℕ),
        ι u2 ^ m * (ι x - ι y * chartInv2 k * ι z) ^ m = ι ((u2 * x - y * z) ^ m) := by
      intro x y z m; rw [← mul_pow, hfac, map_pow]
    have hpow1 : ∀ (x : MvPolynomial (Fin 9) k) (m : ℕ),
        ι u2 ^ m * (ι x * chartInv2 k) ^ m = ι (x ^ m) := by
      intro x m
      rw [← mul_pow, show ι u2 * (ι x * chartInv2 k) = (ι u2 * chartInv2 k) * ι x by ring,
        hu2, one_mul, map_pow]
    have hpow0 : ι u2 ^ e.1 0 * chartInv2 k ^ e.1 0 = 1 := by
      rw [← mul_pow, hu2, one_pow]
    have hrat : ι u2 ^ (N - S) * ι u3 ^ N *
        ((chartRatioUnit k ^ e.2 : (ChartLoc k)ˣ) : ChartLoc k) =
        ι (u2 ^ A2 * u3 ^ A3) := by
      rcases hcases with ⟨m, hm, h1, h2⟩ | ⟨m, hm, h1, h2⟩
      · have hz : ((chartRatioUnit k ^ e.2 : (ChartLoc k)ˣ) : ChartLoc k) =
            (ι u3 * chartInv2 k) ^ m := by
          rw [hm, zpow_natCast, Units.val_pow_eq_pow_val]; rfl
        rw [hz, h1, h2, pow_add, map_mul, map_pow, map_pow]
        calc
          ι u2 ^ A2 * ι u2 ^ m * ι u3 ^ N * (ι u3 * chartInv2 k) ^ m
              = ι u2 ^ A2 * (ι u3 ^ N * ι u3 ^ m) * (ι u2 * chartInv2 k) ^ m := by
                rw [mul_pow, mul_pow]; ring
          _ = ι u2 ^ A2 * ι u3 ^ (N + m) := by rw [hu2, one_pow, mul_one, ← pow_add]
      · have hz : ((chartRatioUnit k ^ e.2 : (ChartLoc k)ˣ) : ChartLoc k) =
            (ι u2 * chartInv3 k) ^ m := by
          rw [hm, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]; rfl
        rw [hz, h1, h2, map_mul, map_pow, map_pow, pow_add (ι u3) A3 m,
          pow_add (ι u2) (A3 + m - S) m]
        have hu3 : ι u3 * chartInv3 k = 1 := chartInv3_mul k
        calc
          ι u2 ^ (A3 + m - S) * (ι u3 ^ A3 * ι u3 ^ m) * (ι u2 * chartInv3 k) ^ m
              = (ι u2 ^ (A3 + m - S) * ι u2 ^ m) * ι u3 ^ A3 * (ι u3 * chartInv3 k) ^ m := by
                rw [mul_pow, mul_pow]; ring
          _ = (ι u2 ^ (A3 + m - S) * ι u2 ^ m) * ι u3 ^ A3 := by rw [hu3, one_pow, mul_one]
    have hsplitN : N = (N - S) + S := by omega
    change ι num = d23Gen k e * ι ((u2 * u3) ^ N)
    have hdenN : ι ((u2 * u3) ^ N) = (ι u2 ^ (N - S) * ι u2 ^ S) * ι u3 ^ N := by
      have h1 : ι ((u2 * u3) ^ N) = ι u2 ^ N * ι u3 ^ N := by rw [map_pow, map_mul, mul_pow]
      have h2 : ι u2 ^ N = ι u2 ^ (N - S) * ι u2 ^ S := by
        conv_lhs => rw [hsplitN]
        exact pow_add (ι u2) (N - S) S
      rw [h1, h2]
    rw [hdenN]
    dsimp only [S, d23Gen]
    have rearr :
        (chartInv2 k ^ e.1 0 * (ι u1 * chartInv2 k) ^ e.1 1 *
          (ι a1 - ι u1 * chartInv2 k * ι a2) ^ e.1 2 * (ι a2 * chartInv2 k) ^ e.1 3 *
          (ι a3 - ι u3 * chartInv2 k * ι a2) ^ e.1 4 *
          (ι b1 - ι u1 * chartInv2 k * ι b2) ^ e.1 5 * (ι b2 * chartInv2 k) ^ e.1 6 *
          (ι b3 - ι u3 * chartInv2 k * ι b2) ^ e.1 7 *
          ((chartRatioUnit k ^ e.2 : (ChartLoc k)ˣ) : ChartLoc k)) *
          ((ι u2 ^ (N - S) *
              ι u2 ^ (e.1 0 + e.1 1 + e.1 2 + e.1 3 + e.1 4 + e.1 5 + e.1 6 + e.1 7)) *
            ι u3 ^ N) =
        (ι u2 ^ e.1 0 * chartInv2 k ^ e.1 0) *
        (ι u2 ^ e.1 1 * (ι u1 * chartInv2 k) ^ e.1 1) *
        (ι u2 ^ e.1 2 * (ι a1 - ι u1 * chartInv2 k * ι a2) ^ e.1 2) *
        (ι u2 ^ e.1 5 * (ι b1 - ι u1 * chartInv2 k * ι b2) ^ e.1 5) *
        (ι u2 ^ (N - S) * ι u3 ^ N * ((chartRatioUnit k ^ e.2 : (ChartLoc k)ˣ) : ChartLoc k)) *
        (ι u2 ^ e.1 3 * (ι a2 * chartInv2 k) ^ e.1 3) *
        (ι u2 ^ e.1 4 * (ι a3 - ι u3 * chartInv2 k * ι a2) ^ e.1 4) *
        (ι u2 ^ e.1 6 * (ι b2 * chartInv2 k) ^ e.1 6) *
        (ι u2 ^ e.1 7 * (ι b3 - ι u3 * chartInv2 k * ι b2) ^ e.1 7) := by
      simp only [pow_add]; ring
    rw [rearr, hpow0, one_mul, hpow1, hpow2, hpow2, hrat, hpow1, hpow2, hpow1, hpow2]
    dsimp only [num]
    simp only [map_mul]; ring
  rw [hmk, lambdaLoc_mk']
  have hsupp_a1 : ∀ d ∈ (u2 * a1 - u1 * a2).support, 1 ≤ d 0 + d 3 := by
    intro d hd
    have hmem : d ∈ (u2 * a1).support ∪ (u1 * a2).support :=
      MvPolynomial.support_sub _ _ _ hd
    have hmon1 : u2 * a1 = MvPolynomial.monomial (Finsupp.single 1 1 + Finsupp.single 3 1) 1 := by
      simp [u2, a1, MvPolynomial.X, MvPolynomial.monomial_mul]
    have hmon2 : u1 * a2 = MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 4 1) 1 := by
      simp [u1, a2, MvPolynomial.X, MvPolynomial.monomial_mul]
    rcases Finset.mem_union.mp hmem with h1 | h2
    · rw [hmon1] at h1
      have heq := MvPolynomial.support_monomial_subset h1
      rw [Finset.mem_singleton] at heq; subst heq; simp
    · rw [hmon2] at h2
      have heq := MvPolynomial.support_monomial_subset h2
      rw [Finset.mem_singleton] at heq; subst heq; simp
  have hsupp_b1 : ∀ d ∈ (u2 * b1 - u1 * b2).support, 1 ≤ d 0 + d 6 := by
    intro d hd
    have hmem : d ∈ (u2 * b1).support ∪ (u1 * b2).support :=
      MvPolynomial.support_sub _ _ _ hd
    have hmon1 : u2 * b1 = MvPolynomial.monomial (Finsupp.single 1 1 + Finsupp.single 6 1) 1 := by
      simp [u2, b1, MvPolynomial.X, MvPolynomial.monomial_mul]
    have hmon2 : u1 * b2 = MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 7 1) 1 := by
      simp [u1, b2, MvPolynomial.X, MvPolynomial.monomial_mul]
    rcases Finset.mem_union.mp hmem with h1 | h2
    · rw [hmon1] at h1
      have heq := MvPolynomial.support_monomial_subset h1
      rw [Finset.mem_singleton] at heq; subst heq; simp
    · rw [hmon2] at h2
      have heq := MvPolynomial.support_monomial_subset h2
      rw [Finset.mem_singleton] at heq; subst heq; simp
  by_cases he1 : e.1 1 = 0
  · by_cases he2 : e.1 2 = 0
    · by_cases he5 : e.1 5 = 0
      · dsimp only [num]
        rw [he1, he2, he5, pow_zero, pow_zero, pow_zero, one_mul, one_mul, one_mul]
        exact lambdaPoly_core_zero k N A2 A3 (e.1 3) (e.1 4) (e.1 6) (e.1 7) hN (by omega)
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero he5
        rw [lambdaPoly, if_neg (by omega : N ≠ 0)]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hrew : num = (u2 * b1 - u1 * b2) *
            ((u2 * b1 - u1 * b2) ^ m * u1 ^ e.1 1 * (u2 * a1 - u1 * a2) ^ e.1 2 *
              (u2 ^ A2 * u3 ^ A3 * a2 ^ e.1 3 * (u2 * a3 - u3 * a2) ^ e.1 4 *
               b2 ^ e.1 6 * (u2 * b3 - u3 * b2) ^ e.1 7)) := by
          dsimp only [num]; rw [hm, pow_succ]; ring
        rw [hrew, coeff_zero_of_support_avoid k hsupp_b1 _ ⟨by simp [targetExp],
          by simp [targetExp]⟩, mul_zero]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero he2
      rw [lambdaPoly, if_neg (by omega : N ≠ 0)]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hrew : num = (u2 * a1 - u1 * a2) *
          ((u2 * a1 - u1 * a2) ^ m * u1 ^ e.1 1 * (u2 * b1 - u1 * b2) ^ e.1 5 *
            (u2 ^ A2 * u3 ^ A3 * a2 ^ e.1 3 * (u2 * a3 - u3 * a2) ^ e.1 4 *
             b2 ^ e.1 6 * (u2 * b3 - u3 * b2) ^ e.1 7)) := by
        dsimp only [num]; rw [hm, pow_succ]; ring
      rw [hrew, coeff_zero_of_support_avoid k hsupp_a1 _ ⟨by simp [targetExp],
        by simp [targetExp]⟩, mul_zero]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero he1
    rw [lambdaPoly, if_neg (by omega : N ≠ 0)]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hrew : num = MvPolynomial.X 0 *
        (u1 ^ m * (u2 * a1 - u1 * a2) ^ e.1 2 * (u2 * b1 - u1 * b2) ^ e.1 5 *
          (u2 ^ A2 * u3 ^ A3 * a2 ^ e.1 3 * (u2 * a3 - u3 * a2) ^ e.1 4 *
           b2 ^ e.1 6 * (u2 * b3 - u3 * b2) ^ e.1 7)) := by
      dsimp only [num, u1]; rw [hm, pow_succ]; ring
    rw [hrew, MvPolynomial.coeff_X_mul', if_neg (by simp [targetExp]), mul_zero]

private lemma lambdaLoc_d23Span_zero (k : Type u) [CommRing k] {z : ChartLoc k}
    (hz : z ∈ d23Span k) : lambdaLoc k z = 0 := by
  obtain ⟨m, c, e, rfl⟩ := hz
  have hsum : ∀ (s : Finset (Fin m)),
      lambdaLoc k (∑ i ∈ s,
        algebraMap (MvPolynomial (Fin 9) k) (ChartLoc k) (MvPolynomial.C (c i)) *
          d23Gen k (e i)) = 0 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, lambdaLoc_zero]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, lambdaLoc_add, lambdaLoc_smul, lambdaLoc_d23Gen_zero,
        mul_zero, zero_add, ih]
  exact hsum Finset.univ

/-! ### Part B.6: Connecting `Proj.basicOpenIsoAway` and `Away 𝒜 (p₀ p₂ p₃)` to contradiction -/

private lemma contradiction_of_away_coboundary (k : Type u) [CommRing k]
    [GradedAlgebra (pluckerGrading k 3 6)] (h12 : (12 : k) ≠ 0)
    (b23 : HomogeneousLocalization.Away (pluckerGrading k 3 6)
      (pluckerCoord k (bigIdx 2) * pluckerCoord k (bigIdx 3)))
    (b03 : HomogeneousLocalization.Away (pluckerGrading k 3 6)
      (pluckerCoord k (bigIdx 0) * pluckerCoord k (bigIdx 3)))
    (b02 : HomogeneousLocalization.Away (pluckerGrading k 3 6)
      (pluckerCoord k (bigIdx 0) * pluckerCoord k (bigIdx 2)))
    (heq :
      HomogeneousLocalization.Away.mk (pluckerGrading k 3 6)
        (SetLike.mul_mem_graded
          (SetLike.mul_mem_graded (pluckerCoord_mem_one k (bigIdx 0))
            (pluckerCoord_mem_one k (bigIdx 2)))
          (pluckerCoord_mem_one k (bigIdx 3)))
        1 (pluckerCoord k (yIdx 1) ^ 3)
        (one_smul ℕ 3 ▸ SetLike.pow_mem_graded 3 (pluckerCoord_mem_one k (yIdx 1))) =
      HomogeneousLocalization.awayMap (pluckerGrading k 3 6)
        (pluckerCoord_mem_one k (bigIdx 0))
        (by rw [mul_comm (pluckerCoord k (bigIdx 2) * _), ← mul_assoc]) b23 -
      HomogeneousLocalization.awayMap (pluckerGrading k 3 6)
        (pluckerCoord_mem_one k (bigIdx 2)) (mul_right_comm _ _ _) b03 +
      HomogeneousLocalization.awayMap (pluckerGrading k 3 6)
        (pluckerCoord_mem_one k (bigIdx 3)) rfl b02) : False := by
  let 𝒜 := pluckerGrading k 3 6
  let p : Fin 4 → PluckerRing k 3 6 := fun a => pluckerCoord k (bigIdx a)
  let y1 : PluckerRing k 3 6 := pluckerCoord k (yIdx 1)
  have hp : ∀ a, p a ∈ 𝒜 1 := fun a => pluckerCoord_mem_one k (bigIdx a)
  have hy1 : y1 ∈ 𝒜 1 := pluckerCoord_mem_one k (yIdx 1)
  have hp023 : p 0 * p 2 * p 3 ∈ 𝒜 3 :=
    SetLike.mul_mem_graded (SetLike.mul_mem_graded (hp 0) (hp 2)) (hp 3)
  have hp23 : p 2 * p 3 ∈ 𝒜 2 := SetLike.mul_mem_graded (hp 2) (hp 3)
  have hp03 : p 0 * p 3 ∈ 𝒜 2 := SetLike.mul_mem_graded (hp 0) (hp 3)
  have hp02 : p 0 * p 2 ∈ 𝒜 2 := SetLike.mul_mem_graded (hp 0) (hp 2)
  have hx23 : p 0 * p 2 * p 3 = p 2 * p 3 * p 0 := by
    rw [mul_comm (p 2 * p 3), ← mul_assoc]
  have hx03 : p 0 * p 2 * p 3 = p 0 * p 3 * p 2 := mul_right_comm (p 0) (p 2) (p 3)
  obtain ⟨hφ0, hφ2, hφ3, hφy1⟩ := chartHom_special k
  let ι := algebraMap (MvPolynomial (Fin 9) k) (ChartLoc k)
  let φLoc : PluckerRing k 3 6 →+* ChartLoc k := ι.comp (chartHom k)
  let u23 : MvPolynomial (Fin 9) k := MvPolynomial.X 1 * MvPolynomial.X 2
  have hφ023 : chartHom k (p 0 * p 2 * p 3) = -u23 := by
    simp only [p, map_mul, hφ0, hφ2, hφ3, u23]; ring
  have hunit : IsUnit (φLoc (p 0 * p 2 * p 3)) := by
    change IsUnit (ι (chartHom k (p 0 * p 2 * p 3)))
    have hu1 : ((u23Sub k 1 : Submonoid.powers u23) : MvPolynomial (Fin 9) k) = u23 :=
      pow_one u23
    rw [hφ023, map_neg, ← hu1]
    exact (IsLocalization.map_units (ChartLoc k) (u23Sub k 1)).neg
  let liftLoc : Localization.Away (p 0 * p 2 * p 3) →+* ChartLoc k :=
    IsLocalization.Away.lift (p 0 * p 2 * p 3) hunit
  have hψ_val : ∀ (z : HomogeneousLocalization.Away 𝒜 (p 0 * p 2 * p 3))
      (n : ℕ) (a : PluckerRing k 3 6),
      z.val = Localization.mk a
        (⟨(p 0 * p 2 * p 3) ^ n, n, rfl⟩ : Submonoid.powers (p 0 * p 2 * p 3)) →
      liftLoc z.val =
        IsLocalization.mk' (ChartLoc k) ((-1) ^ n * chartHom k a) (u23Sub k n) := by
    intro z n a hval
    let pSub : Submonoid.powers (p 0 * p 2 * p 3) := ⟨(p 0 * p 2 * p 3) ^ n, n, rfl⟩
    rw [hval, Localization.mk_eq_mk']
    symm
    rw [IsLocalization.mk'_eq_iff_eq_mul]
    have hspec : liftLoc (IsLocalization.mk' (Localization.Away (p 0 * p 2 * p 3)) a pSub) *
          φLoc ((p 0 * p 2 * p 3) ^ n) = φLoc a := by
      have hl : ∀ w : PluckerRing k 3 6,
          liftLoc (algebraMap (PluckerRing k 3 6) (Localization.Away (p 0 * p 2 * p 3)) w) =
            φLoc w :=
        IsLocalization.Away.lift_eq (p 0 * p 2 * p 3) hunit
      rw [← hl ((p 0 * p 2 * p 3) ^ n), ← map_mul, IsLocalization.mk'_spec _ a pSub, hl]
    have hden : φLoc ((p 0 * p 2 * p 3) ^ n) = (-1 : ChartLoc k) ^ n * ι (u23 ^ n) := by
      change ι (chartHom k ((p 0 * p 2 * p 3) ^ n)) = _
      rw [map_pow, hφ023, neg_pow, map_mul, map_pow, map_neg, map_one]
    rw [hden] at hspec
    have hφa : φLoc a = ι (chartHom k a) := rfl
    rw [hφa] at hspec
    change ι ((-1) ^ n * chartHom k a) =
      liftLoc (IsLocalization.mk' _ a pSub) * ι (u23 ^ n)
    rw [map_mul, map_pow, map_neg, map_one, ← hspec]
    have hpm : (-1 : ChartLoc k) ^ n * (-1 : ChartLoc k) ^ n = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc
      (-1 : ChartLoc k) ^ n * (liftLoc _ * ((-1) ^ n * ι (u23 ^ n)))
          = ((-1 : ChartLoc k) ^ n * (-1) ^ n) * (liftLoc _ * ι (u23 ^ n)) := by ring
      _ = liftLoc _ * ι (u23 ^ n) := by rw [hpm, one_mul]
  have hψ_away : ∀ {f g : PluckerRing k 3 6} (hf : f ∈ 𝒜 2) (hg : g ∈ 𝒜 1)
      (hx : p 0 * p 2 * p 3 = f * g) (n : ℕ) (a : PluckerRing k 3 6) (ha : a ∈ 𝒜 (n • 2)),
      liftLoc (HomogeneousLocalization.awayMap 𝒜 hg hx
        (HomogeneousLocalization.Away.mk 𝒜 hf n a ha)).val =
      IsLocalization.mk' (ChartLoc k) ((-1) ^ n * chartHom k (a * g ^ n)) (u23Sub k n) := by
    intro f g hf hg hx n a ha
    refine hψ_val _ n (a * g ^ n) ?_
    rw [HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.val_mk]
  obtain ⟨n23, a23, ha23, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 hp23 b23
  obtain ⟨n03, a03, ha03, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 hp03 b03
  obtain ⟨n02, a02, ha02, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 hp02 b02
  have h1 : lambdaLoc k (liftLoc (HomogeneousLocalization.Away.mk 𝒜 hp023 1 (y1 ^ 3)
      (one_smul ℕ 3 ▸ SetLike.pow_mem_graded 3 hy1)).val) = -(12 : k) := by
    rw [hψ_val _ 1 (y1 ^ 3) (HomogeneousLocalization.Away.val_mk _ _ _ _ _), lambdaLoc_mk']
    simp only [y1, pow_one, neg_one_mul, map_pow, hφy1]
    exact lambdaPoly_cocycle k
  have h2 : lambdaLoc k (liftLoc (HomogeneousLocalization.awayMap 𝒜 (hp 0) hx23
      (HomogeneousLocalization.Away.mk 𝒜 hp23 n23 a23 ha23)).val) = 0 := by
    rw [hψ_away hp23 (hp 0) hx23 n23 a23 ha23]
    have hmem : IsLocalization.mk' (ChartLoc k) ((-1) ^ n23 * chartHom k (a23 * p 0 ^ n23))
        (u23Sub k n23) ∈ d23Span k := by
      have heq23 : IsLocalization.mk' (ChartLoc k) ((-1) ^ n23 * chartHom k (a23 * p 0 ^ n23))
          (u23Sub k n23) =
          (-1 : ChartLoc k) ^ n23 * ι (chartHom k a23) * chartInv23 k ^ n23 := by
        rw [IsLocalization.mk'_eq_iff_eq_mul]
        have hdn : ι ((u23Sub k n23 : Submonoid.powers u23) : MvPolynomial (Fin 9) k) =
            ι u23 ^ n23 := map_pow ι u23 n23
        have hnm : ι ((-1) ^ n23 * chartHom k (a23 * p 0 ^ n23)) =
            (-1 : ChartLoc k) ^ n23 * ι (chartHom k a23) := by
          simp only [p, map_mul, map_pow, hφ0, one_pow, mul_one, map_neg, map_one]
        rw [hdn, hnm]
        symm
        calc
          (-1 : ChartLoc k) ^ n23 * ι (chartHom k a23) * chartInv23 k ^ n23 * ι u23 ^ n23
              = (-1 : ChartLoc k) ^ n23 * ι (chartHom k a23) * (ι u23 * chartInv23 k) ^ n23 := by
                rw [mul_pow]; ring
          _ = (-1 : ChartLoc k) ^ n23 * ι (chartHom k a23) := by
                rw [chartInv23_mul, one_pow, mul_one]
      rw [heq23]
      have ha23' : a23 ∈ 𝒜 (2 * n23) := by rw [mul_comm]; exact ha23
      exact chartB23_mem_d23Span k n23 ha23'
    exact lambdaLoc_d23Span_zero k hmem
  have h3 : lambdaLoc k (liftLoc (HomogeneousLocalization.awayMap 𝒜 (hp 2) hx03
      (HomogeneousLocalization.Away.mk 𝒜 hp03 n03 a03 ha03)).val) = 0 := by
    rw [hψ_away hp03 (hp 2) hx03 n03 a03 ha03, lambdaLoc_mk']
    simp only [p, map_mul, map_pow, hφ2, ← mul_assoc]
    exact lambdaPoly_u2_pow_zero k n03 _
  have h4 : lambdaLoc k (liftLoc (HomogeneousLocalization.awayMap 𝒜 (hp 3) rfl
      (HomogeneousLocalization.Away.mk 𝒜 hp02 n02 a02 ha02)).val) = 0 := by
    rw [hψ_away hp02 (hp 3) rfl n02 a02 ha02, lambdaLoc_mk']
    have hsimp : (-1 : MvPolynomial (Fin 9) k) ^ n02 * chartHom k (a02 * p 3 ^ n02) =
        chartHom k a02 * MvPolynomial.X 2 ^ n02 := by
      simp only [p, map_mul, map_pow, hφ3]
      rw [neg_pow (MvPolynomial.X 2 : MvPolynomial (Fin 9) k) n02]
      calc
        (-1 : MvPolynomial (Fin 9) k) ^ n02 *
            (chartHom k a02 * ((-1) ^ n02 * MvPolynomial.X 2 ^ n02))
            = ((-1) * (-1)) ^ n02 * (chartHom k a02 * MvPolynomial.X 2 ^ n02) := by
              rw [mul_pow]; ring
        _ = chartHom k a02 * MvPolynomial.X 2 ^ n02 := by norm_num
    rw [hsimp]
    exact lambdaPoly_u3_pow_zero k n02 _
  have hψeq := congrArg (fun z => lambdaLoc k (liftLoc z.val)) heq
  simp only [sub_eq_add_neg, HomogeneousLocalization.val_add, HomogeneousLocalization.val_neg,
    map_add, map_neg, lambdaLoc_add, lambdaLoc_neg] at hψeq
  rw [h1, h2, h3, h4] at hψeq
  simp only [neg_zero, add_zero] at hψeq
  exact h12 (neg_eq_zero.mp hψeq)

/-! ### Part B.7: Gluing `Away 𝒜` cocycle to `schubertComplementScheme k 3 w0` -/

private lemma plucker_away_cocycle (k : Type u) [CommRing k]
    [GradedAlgebra (pluckerGrading k 3 6)] :
    let 𝒜 := pluckerGrading k 3 6
    let p : Fin 4 → PluckerRing k 3 6 := fun a => pluckerCoord k (bigIdx a)
    let y : Fin 4 → PluckerRing k 3 6 := fun a => pluckerCoord k (yIdx a)
    let hp : ∀ a, p a ∈ 𝒜 1 := fun a => pluckerCoord_mem_one k (bigIdx a)
    let hp3 : ∀ a b c, p a * p b * p c ∈ 𝒜 3 :=
      fun a b c => SetLike.mul_mem_graded (SetLike.mul_mem_graded (hp a) (hp b)) (hp c)
    ∀ (hy3 : ∀ a : Fin 4, y 1 ^ 2 * y a ∈ 𝒜 (1 • 3))
      (hy13 : y 1 ^ 3 ∈ 𝒜 (1 • 3))
      (hx123 : p 0 * p 1 * p 2 * p 3 = p 1 * p 2 * p 3 * p 0)
      (hx023 : p 0 * p 1 * p 2 * p 3 = p 0 * p 2 * p 3 * p 1)
      (hx013 : p 0 * p 1 * p 2 * p 3 = p 0 * p 1 * p 3 * p 2),
      HomogeneousLocalization.awayMap 𝒜 (hp 0) hx123
          (HomogeneousLocalization.Away.mk 𝒜 (hp3 1 2 3) 1 (y 1 ^ 2 * y 0) (hy3 0)) -
        HomogeneousLocalization.awayMap 𝒜 (hp 1) hx023
          (HomogeneousLocalization.Away.mk 𝒜 (hp3 0 2 3) 1 (y 1 ^ 3) hy13) +
        HomogeneousLocalization.awayMap 𝒜 (hp 2) hx013
          (HomogeneousLocalization.Away.mk 𝒜 (hp3 0 1 3) 1 (y 1 ^ 2 * y 2) (hy3 2)) -
        HomogeneousLocalization.awayMap 𝒜 (hp 3) rfl
          (HomogeneousLocalization.Away.mk 𝒜 (hp3 0 1 2) 1 (y 1 ^ 2 * y 3) (hy3 3)) =
        (0 : HomogeneousLocalization.Away 𝒜 (p 0 * p 1 * p 2 * p 3)) := by
  intro 𝒜 p y hp hp3 hy3 hy13 hx123 hx023 hx013
  apply HomogeneousLocalization.val_injective
  rw [sub_eq_add_neg, sub_eq_add_neg,
    HomogeneousLocalization.val_add, HomogeneousLocalization.val_add,
    HomogeneousLocalization.val_add, HomogeneousLocalization.val_neg,
    HomogeneousLocalization.val_neg, HomogeneousLocalization.val_zero,
    HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.awayMap_mk,
    HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.awayMap_mk,
    HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
    HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
    Localization.neg_mk, Localization.neg_mk,
    Localization.add_mk_self, Localization.add_mk_self, Localization.add_mk_self]
  have hnum : y 1 ^ 2 * y 0 * p 0 ^ 1 + -(y 1 ^ 3 * p 1 ^ 1) + y 1 ^ 2 * y 2 * p 2 ^ 1 +
      -(y 1 ^ 2 * y 3 * p 3 ^ 1) = 0 := by
    have hsyz : p 0 * y 0 - p 1 * y 1 + p 2 * y 2 - p 3 * y 3 = 0 := plucker_four_term_syzygy k
    have hfac : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : PluckerRing k 3 6,
        a1 ^ 2 * a0 * b0 ^ 1 + -(a1 ^ 3 * b1 ^ 1) + a1 ^ 2 * a2 * b2 ^ 1 +
          -(a1 ^ 2 * a3 * b3 ^ 1) =
        a1 ^ 2 * (b0 * a0 - b1 * a1 + b2 * a2 - b3 * a3) := fun _ _ _ _ _ _ _ _ => by ring
    rw [hfac, hsyz, mul_zero]
  rw [hnum, Localization.mk_zero]

private lemma schubert_open_away_iso (k : Type u) [CommRing k]
    [GradedAlgebra (pluckerGrading k 3 6)] :
    let 𝒜 := pluckerGrading k 3 6
    let W0 : (AlgebraicGeometry.Proj 𝒜).Opens := schubertComplement k 3 w0
    let U : AlgebraicGeometry.Scheme.{u} := schubertComplementScheme k 3 w0
    ∃ (mkToU : ∀ {m : ℕ} (f : PluckerRing k 3 6), f ∈ 𝒜 m → 0 < m →
        ∀ (T : U.Opens), T = (Opens.map W0.ι.base).obj (AlgebraicGeometry.Proj.basicOpen 𝒜 f) →
        AlgebraicGeometry.Proj.basicOpen 𝒜 f ≤ W0 →
        (CommRingCat.of (HomogeneousLocalization.Away 𝒜 f) ≅ U.presheaf.obj (op T))),
      ∀ {m m' : ℕ} {f g x : PluckerRing k 3 6}
        (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 m') (hx : x = f * g) (hfx : x ∈ 𝒜 (m + m'))
        (Tf Tx : U.Opens)
        (hTf : Tf = (Opens.map W0.ι.base).obj (AlgebraicGeometry.Proj.basicOpen 𝒜 f))
        (hTx : Tx = (Opens.map W0.ι.base).obj (AlgebraicGeometry.Proj.basicOpen 𝒜 x))
        (hlef : AlgebraicGeometry.Proj.basicOpen 𝒜 f ≤ W0)
        (hlex : AlgebraicGeometry.Proj.basicOpen 𝒜 x ≤ W0)
        (hTxTf : Tx ≤ Tf)
        (z : HomogeneousLocalization.Away 𝒜 f),
        (U.presheaf.map (homOfLE hTxTf).op).hom ((mkToU f hf hm Tf hTf hlef).hom.hom z) =
          (mkToU x hfx (Nat.add_pos_left hm m') Tx hTx hlex).hom.hom
            (HomogeneousLocalization.awayMap 𝒜 hg hx z) := by
  intro 𝒜 W0 U
  let ι : U ⟶ AlgebraicGeometry.Proj 𝒜 := W0.ι
  have _ : AlgebraicGeometry.IsOpenImmersion ι :=
    inferInstanceAs (AlgebraicGeometry.IsOpenImmersion W0.ι)
  have hrange : ι.opensRange = W0 := W0.opensRange_ι
  let mkToU : ∀ {m : ℕ} (f : PluckerRing k 3 6), f ∈ 𝒜 m → 0 < m →
      ∀ (T : U.Opens), T = (Opens.map ι.base).obj (AlgebraicGeometry.Proj.basicOpen 𝒜 f) →
      AlgebraicGeometry.Proj.basicOpen 𝒜 f ≤ W0 →
      (CommRingCat.of (HomogeneousLocalization.Away 𝒜 f) ≅ U.presheaf.obj (op T)) :=
    fun f hf hm _ hT hle =>
      have _ : IsIso (ι.app (AlgebraicGeometry.Proj.basicOpen 𝒜 f)) :=
        ι.isIso_app _ (hrange.symm ▸ hle)
      (AlgebraicGeometry.Proj.basicOpenIsoAway 𝒜 f hf hm).trans
        ((asIso (ι.app (AlgebraicGeometry.Proj.basicOpen 𝒜 f))).trans
          (U.presheaf.mapIso (eqToIso hT).op))
  have mkToU_hom : ∀ {m : ℕ} (f : PluckerRing k 3 6) (hf : f ∈ 𝒜 m) (hm : 0 < m)
      (T : U.Opens) (hT : T = (Opens.map ι.base).obj (AlgebraicGeometry.Proj.basicOpen 𝒜 f))
      (hle : AlgebraicGeometry.Proj.basicOpen 𝒜 f ≤ W0),
      (mkToU f hf hm T hT hle).hom =
        AlgebraicGeometry.Proj.awayToSection 𝒜 f ≫
          ι.app (AlgebraicGeometry.Proj.basicOpen 𝒜 f) ≫
          U.presheaf.map (eqToHom hT).op := by
    intro m f hf hm T hT hle
    dsimp only [mkToU, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Functor.op_map]
    rw [AlgebraicGeometry.Proj.basicOpenIsoAway_hom]; rfl
  refine ⟨mkToU, fun {m m' f g x} hf hm hg hx hfx Tf Tx hTf hTx hlef hlex hTxTf z => ?_⟩
  have hmor : CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜 hg hx) ≫
      (mkToU x hfx (Nat.add_pos_left hm m') Tx hTx hlex).hom =
      (mkToU f hf hm Tf hTf hlef).hom ≫ U.presheaf.map (homOfLE hTxTf).op := by
    rw [mkToU_hom x hfx (Nat.add_pos_left hm m') Tx hTx hlex, mkToU_hom f hf hm Tf hTf hlef]
    have h1 := AlgebraicGeometry.Proj.awayMap_awayToSection 𝒜 (f := f) hg hx
    rw [reassoc_of% h1, Category.assoc (AlgebraicGeometry.Proj.awayToSection 𝒜 f),
      ← Category.assoc ((AlgebraicGeometry.Proj 𝒜).presheaf.map _), ι.naturality,
      Category.assoc, Category.assoc, ← U.presheaf.map_comp, ← U.presheaf.map_comp]
    exact congrArg
      (fun φ => AlgebraicGeometry.Proj.awayToSection 𝒜 f ≫ ι.app _ ≫ U.presheaf.map φ)
      (Subsingleton.elim _ _)
  exact (ConcreteCategory.congr_hom hmor z).symm

private lemma schubert_cover_and_cocycle (k : Type u) [CommRing k]
    [GradedAlgebra (pluckerGrading k 3 6)] (h12 : (12 : k) ≠ 0) :
    let U := schubertComplementScheme k 3 w0
    (∀ (V : Fin 4 → U.Opens), (⊤ : U.Opens) ≤ ⨆ a, V a →
      (∀ a : Fin 4, ∃ R : Type u, ∃ _ : CommRing R,
        Nonempty ((V a).toScheme ≅ AlgebraicGeometry.Spec (.of R))) →
      ∀ (c123 : (structureSheafAb U).obj.obj (op (V 1 ⊓ V 2 ⊓ V 3)))
        (c023 : (structureSheafAb U).obj.obj (op (V 0 ⊓ V 2 ⊓ V 3)))
        (c013 : (structureSheafAb U).obj.obj (op (V 0 ⊓ V 1 ⊓ V 3)))
        (c012 : (structureSheafAb U).obj.obj (op (V 0 ⊓ V 1 ⊓ V 2))),
        (let W := V 0 ⊓ V 1 ⊓ V 2 ⊓ V 3
         (structureSheafAb U).obj.map
           (homOfLE (fun _ hx => ⟨⟨hx.1.1.2, hx.1.2⟩, hx.2⟩ : W ≤ V 1 ⊓ V 2 ⊓ V 3)).op c123 -
         (structureSheafAb U).obj.map
           (homOfLE (fun _ hx => ⟨⟨hx.1.1.1, hx.1.2⟩, hx.2⟩ : W ≤ V 0 ⊓ V 2 ⊓ V 3)).op c023 +
         (structureSheafAb U).obj.map
           (homOfLE (fun _ hx => ⟨⟨hx.1.1.1, hx.1.1.2⟩, hx.2⟩ : W ≤ V 0 ⊓ V 1 ⊓ V 3)).op c013 -
         (structureSheafAb U).obj.map
           (homOfLE (inf_le_left : W ≤ V 0 ⊓ V 1 ⊓ V 2)).op c012 = 0) →
      ∃ (b23 : (structureSheafAb U).obj.obj (op (V 2 ⊓ V 3)))
        (b03 : (structureSheafAb U).obj.obj (op (V 0 ⊓ V 3)))
        (b02 : (structureSheafAb U).obj.obj (op (V 0 ⊓ V 2))),
        c023 =
          (structureSheafAb U).obj.map
            (homOfLE (fun _ hx => ⟨hx.1.2, hx.2⟩ : V 0 ⊓ V 2 ⊓ V 3 ≤ V 2 ⊓ V 3)).op b23 -
          (structureSheafAb U).obj.map
            (homOfLE (fun _ hx => ⟨hx.1.1, hx.2⟩ : V 0 ⊓ V 2 ⊓ V 3 ≤ V 0 ⊓ V 3)).op b03 +
          (structureSheafAb U).obj.map
            (homOfLE (inf_le_left : V 0 ⊓ V 2 ⊓ V 3 ≤ V 0 ⊓ V 2)).op b02) → False := by
  dsimp only
  let 𝒜 := pluckerGrading k 3 6
  let p : Fin 4 → PluckerRing k 3 6 := fun a => pluckerCoord k (bigIdx a)
  let y : Fin 4 → PluckerRing k 3 6 := fun a => pluckerCoord k (yIdx a)
  have hp : ∀ a, p a ∈ 𝒜 1 := fun a => pluckerCoord_mem_one k (bigIdx a)
  have hy : ∀ a, y a ∈ 𝒜 1 := fun a => pluckerCoord_mem_one k (yIdx a)
  let W0 : (AlgebraicGeometry.Proj 𝒜).Opens := schubertComplement k 3 w0
  let U : AlgebraicGeometry.Scheme.{u} := schubertComplementScheme k 3 w0
  let ι : U ⟶ AlgebraicGeometry.Proj 𝒜 := W0.ι
  have _ : AlgebraicGeometry.IsOpenImmersion ι :=
    inferInstanceAs (AlgebraicGeometry.IsOpenImmersion W0.ι)
  have hrange : ι.opensRange = W0 := W0.opensRange_ι
  have hW0_eq : W0 = ⨆ a : Fin 4, AlgebraicGeometry.Proj.basicOpen 𝒜 (p a) := by
    apply le_antisymm
    · refine iSup₂_le fun I hI => ?_
      obtain ⟨a, rfl⟩ := (not_pluckerLePerm_w0_iff I).mp hI
      exact le_iSup (fun b : Fin 4 => AlgebraicGeometry.Proj.basicOpen 𝒜 (p b)) a
    · refine iSup_le fun a => ?_
      have hnot : ¬ pluckerLePerm (bigIdx a) w0 := (not_pluckerLePerm_w0_iff _).mpr ⟨a, rfl⟩
      exact le_iSup₂_of_le (bigIdx a) hnot le_rfl
  have hp_le : ∀ a : Fin 4, AlgebraicGeometry.Proj.basicOpen 𝒜 (p a) ≤ W0 := fun a => by
    rw [hW0_eq]; exact le_iSup (fun b : Fin 4 => AlgebraicGeometry.Proj.basicOpen 𝒜 (p b)) a
  let V : Fin 4 → U.Opens := fun a => (Opens.map ι.base).obj
    (AlgebraicGeometry.Proj.basicOpen 𝒜 (p a))
  have hcov : (⊤ : U.Opens) ≤ ⨆ a : Fin 4, V a := by
    intro x _
    have hx : ι.base x ∈ W0 := by
      rw [← hrange]; exact ⟨x, rfl⟩
    rw [hW0_eq] at hx
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hx
    exact Opens.mem_iSup.mpr ⟨a, ha⟩
  have haff : ∀ a : Fin 4, ∃ R : Type u, ∃ _ : CommRing R,
      Nonempty ((V a).toScheme ≅ AlgebraicGeometry.Spec (.of R)) := by
    intro a
    refine ⟨HomogeneousLocalization.Away 𝒜 (p a), inferInstance, ?_⟩
    let Pa : (AlgebraicGeometry.Proj 𝒜).Opens := AlgebraicGeometry.Proj.basicOpen 𝒜 (p a)
    have _ : AlgebraicGeometry.IsOpenImmersion ((V a).ι ≫ ι) :=
      AlgebraicGeometry.IsOpenImmersion.comp (V a).ι ι
    have _ : AlgebraicGeometry.IsOpenImmersion Pa.ι := inferInstance
    have hr : Set.range ((V a).ι ≫ ι).base = Set.range Pa.ι.base := by
      have hopen : ((V a).ι ≫ ι).opensRange = Pa.ι.opensRange := by
        rw [AlgebraicGeometry.Scheme.Hom.opensRange_comp, (V a).opensRange_ι, Pa.opensRange_ι]
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hx
          have hxW : x ∈ W0 := hp_le a hx
          rw [← hrange] at hxW
          obtain ⟨y, rfl⟩ := hxW
          exact ⟨y, hx, rfl⟩
      exact congrArg SetLike.coe hopen
    exact ⟨(AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq ((V a).ι ≫ ι) Pa.ι hr).trans
      (AlgebraicGeometry.Proj.basicOpenIsoSpec 𝒜 (p a) (hp a) zero_lt_one)⟩
  obtain ⟨mkToU, mkToU_nat⟩ := schubert_open_away_iso k
  have hbo2 : ∀ a b : Fin 4, V a ⊓ V b =
      (Opens.map ι.base).obj (AlgebraicGeometry.Proj.basicOpen 𝒜 (p a * p b)) := fun a b => by
    rw [AlgebraicGeometry.Proj.basicOpen_mul]; rfl
  have hbo3 : ∀ a b c : Fin 4, V a ⊓ V b ⊓ V c =
      (Opens.map ι.base).obj (AlgebraicGeometry.Proj.basicOpen 𝒜 (p a * p b * p c)) :=
    fun a b c => by
      rw [AlgebraicGeometry.Proj.basicOpen_mul, AlgebraicGeometry.Proj.basicOpen_mul]; rfl
  have hbo4 : V 0 ⊓ V 1 ⊓ V 2 ⊓ V 3 =
      (Opens.map ι.base).obj (AlgebraicGeometry.Proj.basicOpen 𝒜 (p 0 * p 1 * p 2 * p 3)) := by
    simp only [AlgebraicGeometry.Proj.basicOpen_mul]; rfl
  have hle2 : ∀ a b : Fin 4, AlgebraicGeometry.Proj.basicOpen 𝒜 (p a * p b) ≤ W0 := fun a b => by
    rw [AlgebraicGeometry.Proj.basicOpen_mul]; exact inf_le_left.trans (hp_le a)
  have hle3 : ∀ a b c : Fin 4, AlgebraicGeometry.Proj.basicOpen 𝒜 (p a * p b * p c) ≤ W0 :=
    fun a b c => by
      rw [AlgebraicGeometry.Proj.basicOpen_mul]; exact inf_le_left.trans (hle2 a b)
  have hle4 : AlgebraicGeometry.Proj.basicOpen 𝒜 (p 0 * p 1 * p 2 * p 3) ≤ W0 := by
    rw [AlgebraicGeometry.Proj.basicOpen_mul]; exact inf_le_left.trans (hle3 0 1 2)
  have hp2 : ∀ a b, p a * p b ∈ 𝒜 2 := fun a b => SetLike.mul_mem_graded (hp a) (hp b)
  have hp3 : ∀ a b c, p a * p b * p c ∈ 𝒜 3 :=
    fun a b c => SetLike.mul_mem_graded (hp2 a b) (hp c)
  have hp4 : p 0 * p 1 * p 2 * p 3 ∈ 𝒜 4 := SetLike.mul_mem_graded (hp3 0 1 2) (hp 3)
  let e123 := mkToU (p 1 * p 2 * p 3) (hp3 1 2 3) (by omega) _ (hbo3 1 2 3) (hle3 1 2 3)
  let e023 := mkToU (p 0 * p 2 * p 3) (hp3 0 2 3) (by omega) _ (hbo3 0 2 3) (hle3 0 2 3)
  let e013 := mkToU (p 0 * p 1 * p 3) (hp3 0 1 3) (by omega) _ (hbo3 0 1 3) (hle3 0 1 3)
  let e012 := mkToU (p 0 * p 1 * p 2) (hp3 0 1 2) (by omega) _ (hbo3 0 1 2) (hle3 0 1 2)
  let e0123 := mkToU (p 0 * p 1 * p 2 * p 3) hp4 (by omega) _ hbo4 hle4
  let e23 := mkToU (p 2 * p 3) (hp2 2 3) (by omega) _ (hbo2 2 3) (hle2 2 3)
  let e03 := mkToU (p 0 * p 3) (hp2 0 3) (by omega) _ (hbo2 0 3) (hle2 0 3)
  let e02 := mkToU (p 0 * p 2) (hp2 0 2) (by omega) _ (hbo2 0 2) (hle2 0 2)
  have hy3 : ∀ a : Fin 4, y 1 ^ 2 * y a ∈ 𝒜 (1 • 3) := fun a => by
    rw [one_smul]; exact SetLike.mul_mem_graded (SetLike.pow_mem_graded 2 (hy 1)) (hy a)
  have hy13 : y 1 ^ 3 ∈ 𝒜 (1 • 3) := by
    rw [one_smul]; exact SetLike.pow_mem_graded 3 (hy 1)
  let C123 := HomogeneousLocalization.Away.mk 𝒜 (hp3 1 2 3) 1 (y 1 ^ 2 * y 0) (hy3 0)
  let C023 := HomogeneousLocalization.Away.mk 𝒜 (hp3 0 2 3) 1 (y 1 ^ 3) hy13
  let C013 := HomogeneousLocalization.Away.mk 𝒜 (hp3 0 1 3) 1 (y 1 ^ 2 * y 2) (hy3 2)
  let C012 := HomogeneousLocalization.Away.mk 𝒜 (hp3 0 1 2) 1 (y 1 ^ 2 * y 3) (hy3 3)
  have hx123 : p 0 * p 1 * p 2 * p 3 = p 1 * p 2 * p 3 * p 0 := by
    rw [mul_comm (p 1 * p 2 * p 3), ← mul_assoc, ← mul_assoc]
  have hx023 : p 0 * p 1 * p 2 * p 3 = p 0 * p 2 * p 3 * p 1 := by
    rw [mul_right_comm (p 0) (p 1) (p 2), mul_right_comm (p 0 * p 2) (p 1) (p 3)]
  have hx013 : p 0 * p 1 * p 2 * p 3 = p 0 * p 1 * p 3 * p 2 :=
    mul_right_comm (p 0 * p 1) (p 2) (p 3)
  have hCcoc := plucker_away_cocycle k hy3 hy13 hx123 hx023 hx013
  intro cech
  have hcocU :
      let W := V 0 ⊓ V 1 ⊓ V 2 ⊓ V 3
      (U.presheaf.map (homOfLE (fun _ hx => ⟨⟨hx.1.1.2, hx.1.2⟩, hx.2⟩ :
        W ≤ V 1 ⊓ V 2 ⊓ V 3)).op).hom (e123.hom.hom C123) -
      (U.presheaf.map (homOfLE (fun _ hx => ⟨⟨hx.1.1.1, hx.1.2⟩, hx.2⟩ :
        W ≤ V 0 ⊓ V 2 ⊓ V 3)).op).hom (e023.hom.hom C023) +
      (U.presheaf.map (homOfLE (fun _ hx => ⟨⟨hx.1.1.1, hx.1.1.2⟩, hx.2⟩ :
        W ≤ V 0 ⊓ V 1 ⊓ V 3)).op).hom (e013.hom.hom C013) -
      (U.presheaf.map (homOfLE (inf_le_left :
        W ≤ V 0 ⊓ V 1 ⊓ V 2)).op).hom (e012.hom.hom C012) = 0 := by
    dsimp only
    have c1 := mkToU_nat (hp3 1 2 3) (by omega) (hp 0) hx123 hp4
      _ _ (hbo3 1 2 3) hbo4 (hle3 1 2 3) hle4 (fun _ hx => ⟨⟨hx.1.1.2, hx.1.2⟩, hx.2⟩) C123
    have c2 := mkToU_nat (hp3 0 2 3) (by omega) (hp 1) hx023 hp4
      _ _ (hbo3 0 2 3) hbo4 (hle3 0 2 3) hle4 (fun _ hx => ⟨⟨hx.1.1.1, hx.1.2⟩, hx.2⟩) C023
    have c3 := mkToU_nat (hp3 0 1 3) (by omega) (hp 2) hx013 hp4
      _ _ (hbo3 0 1 3) hbo4 (hle3 0 1 3) hle4 (fun _ hx => ⟨⟨hx.1.1.1, hx.1.1.2⟩, hx.2⟩) C013
    have c4 := mkToU_nat (hp3 0 1 2) (by omega) (hp 3) rfl hp4
      _ _ (hbo3 0 1 2) hbo4 (hle3 0 1 2) hle4 inf_le_left C012
    exact (congrArg₂ Sub.sub
      (congrArg₂ Add.add (congrArg₂ Sub.sub c1 c2) c3) c4).trans (by
        have hz : ∀ u v w z : U.presheaf.obj (op (V 0 ⊓ V 1 ⊓ V 2 ⊓ V 3)),
            u = e0123.hom.hom (HomogeneousLocalization.awayMap 𝒜 (hp 0) hx123 C123) →
            v = e0123.hom.hom (HomogeneousLocalization.awayMap 𝒜 (hp 1) hx023 C023) →
            w = e0123.hom.hom (HomogeneousLocalization.awayMap 𝒜 (hp 2) hx013 C013) →
            z = e0123.hom.hom (HomogeneousLocalization.awayMap 𝒜 (hp 3) rfl C012) →
            u - v + w - z = 0 := by
          rintro _ _ _ _ rfl rfl rfl rfl
          rw [← map_sub, ← map_add, ← map_sub, hCcoc, map_zero]
        exact hz _ _ _ _ rfl rfl rfl rfl)
  obtain ⟨b23, b03, b02, hb⟩ := cech V hcov haff
    (e123.hom.hom C123) (e023.hom.hom C023) (e013.hom.hom C013) (e012.hom.hom C012) hcocU
  let B23 : HomogeneousLocalization.Away 𝒜 (p 2 * p 3) := e23.inv.hom b23
  let B03 : HomogeneousLocalization.Away 𝒜 (p 0 * p 3) := e03.inv.hom b03
  let B02 : HomogeneousLocalization.Away 𝒜 (p 0 * p 2) := e02.inv.hom b02
  have inv_hom_app : ∀ {A B : CommRingCat.{u}} (e : A ≅ B) (x : B),
      e.hom.hom (e.inv.hom x) = x := fun e x =>
    ConcreteCategory.congr_hom e.inv_hom_id x
  have hom_inj : ∀ {A B : CommRingCat.{u}} (e : A ≅ B) {x y : A},
      e.hom.hom x = e.hom.hom y → x = y := by
    intro A B e x y h
    have h0 := congrArg e.inv.hom h
    have hx : e.inv.hom (e.hom.hom x) = x := ConcreteCategory.congr_hom e.hom_inv_id x
    have hy : e.inv.hom (e.hom.hom y) = y := ConcreteCategory.congr_hom e.hom_inv_id y
    exact hx.symm.trans (h0.trans hy)
  have hbx23 : p 0 * p 2 * p 3 = p 2 * p 3 * p 0 := by
    rw [mul_comm (p 2 * p 3), ← mul_assoc]
  have hbx03 : p 0 * p 2 * p 3 = p 0 * p 3 * p 2 := mul_right_comm (p 0) (p 2) (p 3)
  have hB : C023 =
      HomogeneousLocalization.awayMap 𝒜 (hp 0) hbx23 B23 -
      HomogeneousLocalization.awayMap 𝒜 (hp 2) hbx03 B03 +
      HomogeneousLocalization.awayMap 𝒜 (hp 3) rfl B02 := by
    apply hom_inj e023
    rw [map_add, map_sub]
    have r23 := (mkToU_nat (hp2 2 3) (by omega) (hp 0) hbx23 (hp3 0 2 3)
      _ _ (hbo2 2 3) (hbo3 0 2 3) (hle2 2 3) (hle3 0 2 3)
      (fun _ hx => ⟨hx.1.2, hx.2⟩) B23).symm.trans
      (congrArg (U.presheaf.map _).hom (inv_hom_app e23 b23))
    have r03 := (mkToU_nat (hp2 0 3) (by omega) (hp 2) hbx03 (hp3 0 2 3)
      _ _ (hbo2 0 3) (hbo3 0 2 3) (hle2 0 3) (hle3 0 2 3)
      (fun _ hx => ⟨hx.1.1, hx.2⟩) B03).symm.trans
      (congrArg (U.presheaf.map _).hom (inv_hom_app e03 b03))
    have r02 := (mkToU_nat (hp2 0 2) (by omega) (hp 3) rfl (hp3 0 2 3)
      _ _ (hbo2 0 2) (hbo3 0 2 3) (hle2 0 2) (hle3 0 2 3)
      inf_le_left B02).symm.trans
      (congrArg (U.presheaf.map _).hom (inv_hom_app e02 b02))
    change e023.hom.hom C023 = e023.hom.hom _ - e023.hom.hom _ + e023.hom.hom _
    rw [r23, r03, r02]
    exact hb
  exact contradiction_of_away_coboundary k h12 B23 B03 B02 hB

private lemma charZero_algClosure :
    CharZero (AlgebraicClosure (ULift.{u} ℚ)) :=
  ⟨fun {a b} hab => by
    have h1 : (algebraMap (ULift.{u} ℚ) (AlgebraicClosure (ULift.{u} ℚ))) (a : ULift.{u} ℚ) =
        (algebraMap (ULift.{u} ℚ) (AlgebraicClosure (ULift.{u} ℚ))) (b : ULift.{u} ℚ) := by
      simpa only [map_natCast] using hab
    have h2 : (a : ℚ) = (b : ℚ) :=
      congrArg ULift.down
        ((RingHom.injective (algebraMap (ULift.{u} ℚ) (AlgebraicClosure (ULift.{u} ℚ)))) h1)
    exact Nat.cast_injective h2⟩

private lemma twelve_ne_zero_algClosure :
    (12 : AlgebraicClosure (ULift.{u} ℚ)) ≠ 0 := by
  intro h0
  have h1 : ((12 : ℕ) : AlgebraicClosure (ULift.{u} ℚ)) = ((0 : ℕ) : _) := by
    simpa using h0
  exact absurd (charZero_algClosure.{u}.cast_injective h1) (by omega)

private lemma disproof_at :
    ¬ (∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (d n : ℕ)
        (_ : 1 ≤ d) (hdn : d ≤ n) [GradedAlgebra (pluckerGrading k d n)]
        (w : Equiv.Perm (Fin n)), w ∈ weylCoset d n →
        ∀ i : ℕ, schubertCodim hdn w ≤ i →
          Subsingleton
            (CategoryTheory.Sheaf.H.{u}
              (structureSheafAb (schubertComplementScheme k d w)) i)) := by
  intro hmain
  let K : Type u := AlgebraicClosure (ULift.{u} ℚ)
  obtain ⟨instGA⟩ := exists_pluckerGradedAlgebra K
  have hcz : CharZero K := charZero_algClosure.{u}
  have hH2 : Subsingleton
      (CategoryTheory.Sheaf.H.{u}
        (structureSheafAb (@schubertComplementScheme K _ 3 6 instGA w0)) 2) :=
    @hmain K _ _ hcz 3 6 (by omega) (by omega) instGA w0 w0_mem_weylCoset 2 w0_codim_le
  exact @schubert_cover_and_cocycle K _ instGA twelve_ne_zero_algClosure
    fun V hcov haff c123 c023 c013 c012 hcoc =>
      cech2_four_open_coboundary _ V hcov haff hH2 c123 c023 c013 c012 hcoc

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_347775.main) :=
  disproof_at
