import OMAStatements.S_mo_287708
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real

namespace Mathoverflow287708

open AlgebraicTopology CategoryTheory ContDiff Manifold Topology.Homotopy unitInterval
open OMA.S_mo_287708

/-! ### Section 1: Freely homotopic diffeomorphisms induce identical actions -/

private theorem sameInduced_of_homotopy {dF : ℕ} {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin dF)) F] {ψ₁ ψ₂ : SmoothAut dF F}
    (H : ContinuousMap.Homotopy (smoothAutToCMap ψ₁) (smoothAutToCMap ψ₂)) :
    (∀ c : ZerothHomotopy F,
      @Quotient.map' F F (pathSetoid F) (pathSetoid F) ψ₁ (fun _ _ h => Joined.map h ψ₁.continuous) c =
      @Quotient.map' F F (pathSetoid F) (pathSetoid F) ψ₂ (fun _ _ h => Joined.map h ψ₂.continuous) c) ∧
    (∀ y : F, ∃ η : Path (ψ₁ y) (ψ₂ y), ∀ n : ℕ, 1 ≤ n → ∀ γ : Ω^ (Fin n) F y,
      IsGenLoopHomotopicAlong η
        (mapGenLoop (smoothAutToCMap ψ₁) γ)
        (mapGenLoop (smoothAutToCMap ψ₂) γ)) ∧
    (∀ (A : AddCommGrpCat.{0}) (n : ℕ),
      ((singularHomologyFunctor AddCommGrpCat.{0} n).obj A).map
        (TopCat.ofHom (smoothAutToCMap ψ₁)) =
      ((singularHomologyFunctor AddCommGrpCat.{0} n).obj A).map
        (TopCat.ofHom (smoothAutToCMap ψ₂))) ∧
    (∀ (A : AddCommGrpCat.{0}) (n : ℕ),
      (singularCohomologyFunctor n A).map
        (Opposite.op (TopCat.ofHom (smoothAutToCMap ψ₁))) =
      (singularCohomologyFunctor n A).map
        (Opposite.op (TopCat.ofHom (smoothAutToCMap ψ₂)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    refine Quotient.inductionOn' c fun y => Quotient.sound' ?_
    exact ⟨{ toFun := fun t => H (t, y)
             continuous_toFun := H.continuous.comp (Continuous.prodMk_left y)
             source' := H.apply_zero y
             target' := H.apply_one y }⟩
  · intro y
    refine ⟨{ toFun := fun t => H (t, y)
              continuous_toFun := H.continuous.comp (Continuous.prodMk_left y)
              source' := H.apply_zero y
              target' := H.apply_one y }, fun n _ γ => ?_⟩
    refine ⟨⟨fun p => H (p.1, γ p.2),
      H.continuous.comp (continuous_fst.prodMk (γ.1.continuous.comp continuous_snd))⟩,
      fun s => H.apply_zero (γ s), fun s => H.apply_one (γ s),
      fun t s hs => ?_⟩
    exact congrArg (fun z => H (t, z)) (γ.2 s hs)
  · intro A n
    let f₁ : TopCat.of F ⟶ TopCat.of F := TopCat.ofHom (smoothAutToCMap ψ₁)
    let f₂ : TopCat.of F ⟶ TopCat.of F := TopCat.ofHom (smoothAutToCMap ψ₂)
    have htop : TopCat.Homotopy f₁ f₂ := H
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor htop A n
  · intro A n
    let f₁ : TopCat.of F ⟶ TopCat.of F := TopCat.ofHom (smoothAutToCMap ψ₁)
    let f₂ : TopCat.of F ⟶ TopCat.of F := TopCat.ofHom (smoothAutToCMap ψ₂)
    have htop : TopCat.Homotopy f₁ f₂ := H
    let hC := TopCat.Homotopy.singularChainComplexFunctorObjMap htop (AddCommGrpCat.of ℤ)
    exact ((preadditiveYoneda.obj A).mapHomotopy hC.op).homologyMap_eq n

/-! ### Section 2: The smooth closed 2-torus `B = T²` and its universal cover `ℝ² → T²` -/

private noncomputable def openInjToPartialHomeo {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X]
    (f : X → Y) (hf_open : IsOpenMap f) (hf_cont : Continuous f)
    (U : Set X) (hU : IsOpen U) (hinj : Set.InjOn f U) :
    OpenPartialHomeomorph X Y := by
  classical
  let g : Y → X := fun y =>
    if h : ∃ x ∈ U, f x = y then Classical.choose h else Classical.arbitrary X
  have hg_mem : ∀ {y}, y ∈ f '' U → g y ∈ U := fun {y} hy => by
    have h : ∃ x ∈ U, f x = y := hy
    dsimp only [g]; rw [dif_pos h]; exact (Classical.choose_spec h).1
  have hg_right : ∀ {y}, y ∈ f '' U → f (g y) = y := fun {y} hy => by
    have h : ∃ x ∈ U, f x = y := hy
    dsimp only [g]; rw [dif_pos h]; exact (Classical.choose_spec h).2
  have hg_left : ∀ {x}, x ∈ U → g (f x) = x := fun {x} hx =>
    hinj (hg_mem ⟨x, hx, rfl⟩) hx (hg_right ⟨x, hx, rfl⟩)
  refine
    { toFun := f
      invFun := g
      source := U
      target := f '' U
      map_source' := fun x hx => ⟨x, hx, rfl⟩
      map_target' := fun _ hy => hg_mem hy
      left_inv' := fun _ hx => hg_left hx
      right_inv' := fun _ hy => hg_right hy
      open_source := hU
      open_target := hf_open U hU
      continuousOn_toFun := hf_cont.continuousOn
      continuousOn_invFun := fun y hy => ContinuousAt.continuousWithinAt <|
        tendsto_nhds.mpr fun W hWo hgyW =>
          Filter.mem_of_superset
            ((hf_open _ (hU.inter hWo)).mem_nhds ⟨g y, ⟨hg_mem hy, hgyW⟩, hg_right hy⟩)
            (by rintro _ ⟨x, ⟨hxU, hxW⟩, rfl⟩
                change g (f x) ∈ W; rwa [hg_left hxU]) }

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)
private abbrev S1 : Type := AddCircle (1 : ℝ)
private abbrev Torus2 : Type := S1 × S1

private instance instFactOnePos : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

private theorem secondCountable_of_open_surj {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [SecondCountableTopology X]
    {f : X → Y} (hf : Continuous f) (ho : IsOpenMap f) (hs : Function.Surjective f) :
    SecondCountableTopology Y := by
  let B : Set (Set Y) := Set.image f '' TopologicalSpace.countableBasis X
  have hB : TopologicalSpace.IsTopologicalBasis B :=
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (by rintro _ ⟨U, hU, rfl⟩
          exact ho U (TopologicalSpace.isOpen_of_mem_countableBasis hU))
      (fun y V hyV hVo => by
        obtain ⟨x, rfl⟩ := hs y
        obtain ⟨U, hUB, hxU, hUV⟩ :=
          (TopologicalSpace.isBasis_countableBasis X).exists_subset_of_mem_open
            hyV (hVo.preimage hf)
        exact ⟨f '' U, ⟨U, hUB, rfl⟩, ⟨x, hxU, rfl⟩, Set.image_subset_iff.mpr hUV⟩)
  exact hB.secondCountableTopology (TopologicalSpace.countable_countableBasis X |>.image _)

private instance instPathConnS1 : PathConnectedSpace S1 :=
  ⟨⟨(0 : S1)⟩, by
    intro a b
    obtain ⟨ra, rfl⟩ := QuotientAddGroup.mk'_surjective _ a
    obtain ⟨rb, rfl⟩ := QuotientAddGroup.mk'_surjective _ b
    exact (PathConnectedSpace.joined ra rb).map
      (continuous_quotient_mk' : Continuous ((↑) : ℝ → S1))⟩

private instance instSecondCountS1 : SecondCountableTopology S1 :=
  secondCountable_of_open_surj (f := ((↑) : ℝ → S1))
    continuous_quotient_mk' QuotientAddGroup.isOpenMap_coe (QuotientAddGroup.mk'_surjective _)

private theorem s1_coe_eq_iff (a b : ℝ) : (a : S1) = (b : S1) ↔ ∃ m : ℤ, a = b + (m : ℝ) := by
  refine (QuotientAddGroup.eq (s := AddSubgroup.zmultiples (1 : ℝ))).trans ?_
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨m, hm⟩
    have hm' : (m : ℝ) = -a + b := by simpa using hm
    exact ⟨-m, by push_cast; linarith⟩
  · rintro ⟨m, rfl⟩
    exact ⟨-m, by simp⟩

private theorem s1_coe_add_int (a : ℝ) (m : ℤ) : ((a + (m : ℝ) : ℝ) : S1) = (a : S1) :=
  (s1_coe_eq_iff (a + m) a).mpr ⟨m, rfl⟩

private def torusProj (z : ℝ × ℝ) : Torus2 := ((z.1 : S1), (z.2 : S1))

private theorem torusProj_continuous : Continuous torusProj :=
  (continuous_quotient_mk'.comp continuous_fst).prodMk
    (continuous_quotient_mk'.comp continuous_snd)

private theorem torusProj_surjective : Function.Surjective torusProj := fun b =>
  let ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective _ b.1
  let ⟨y, hy⟩ := QuotientAddGroup.mk'_surjective _ b.2
  ⟨(x, y), Prod.ext hx hy⟩

private theorem torusProj_isOpenMap : IsOpenMap torusProj :=
  IsOpenMap.prodMap
    (QuotientAddGroup.isOpenMap_coe : IsOpenMap ((↑) : ℝ → S1))
    (QuotientAddGroup.isOpenMap_coe : IsOpenMap ((↑) : ℝ → S1))

private theorem torusProj_eq_iff (z w : ℝ × ℝ) :
    torusProj z = torusProj w ↔ ∃ mn : ℤ × ℤ, z = (w.1 + (mn.1 : ℝ), w.2 + (mn.2 : ℝ)) := by
  simp only [torusProj, Prod.mk.injEq, s1_coe_eq_iff]
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩; exact ⟨(m, n), Prod.ext hm hn⟩
  · rintro ⟨⟨m, n⟩, h⟩
    exact ⟨⟨m, congrArg Prod.fst h⟩, ⟨n, congrArg Prod.snd h⟩⟩

private theorem int_eq_zero_of_abs_lt_one {m : ℤ} (h : |(m : ℝ)| < 1) : m = 0 := by
  have h1 : (-1 : ℝ) < (m : ℝ) ∧ (m : ℝ) < 1 := abs_lt.mp h
  have h2 : (-1 : ℤ) < m := by exact_mod_cast h1.1
  have h3 : m < (1 : ℤ) := by exact_mod_cast h1.2
  omega

private def r2Box (z₀ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {z | |z.1 - z₀.1| < 1 / 3 ∧ |z.2 - z₀.2| < 1 / 3}

private theorem r2Box_isOpen (z₀ : ℝ × ℝ) : IsOpen (r2Box z₀) :=
  (isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const).inter
    (isOpen_lt (continuous_abs.comp (continuous_snd.sub continuous_const)) continuous_const)

private theorem mem_r2Box_self (z₀ : ℝ × ℝ) : z₀ ∈ r2Box z₀ := by
  simp only [r2Box, Set.mem_ofPred, sub_self, abs_zero]; constructor <;> norm_num

private theorem torusProj_injOn_r2Box (z₀ : ℝ × ℝ) : Set.InjOn torusProj (r2Box z₀) := by
  intro z hz w hw hzw
  obtain ⟨⟨m, n⟩, hmn⟩ := (torusProj_eq_iff z w).mp hzw
  have h1 : z.1 = w.1 + m := congrArg Prod.fst hmn
  have h2 : z.2 = w.2 + n := congrArg Prod.snd hmn
  have hm : m = 0 := int_eq_zero_of_abs_lt_one <| by
    rw [abs_lt]; constructor <;> linarith [(abs_lt.mp hz.1).1, (abs_lt.mp hz.1).2,
      (abs_lt.mp hw.1).1, (abs_lt.mp hw.1).2]
  have hn : n = 0 := int_eq_zero_of_abs_lt_one <| by
    rw [abs_lt]; constructor <;> linarith [(abs_lt.mp hz.2).1, (abs_lt.mp hz.2).2,
      (abs_lt.mp hw.2).1, (abs_lt.mp hw.2).2]
  subst hm; subst hn; simp at h1 h2; exact Prod.ext h1 h2

private theorem isCoveringMap_prod {E₁ E₂ X₁ X₂ : Type}
    [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace X₁] [TopologicalSpace X₂]
    {p₁ : E₁ → X₁} {p₂ : E₂ → X₂} (h₁ : IsCoveringMap p₁) (h₂ : IsCoveringMap p₂) :
    IsCoveringMap (Prod.map p₁ p₂) := by
  intro ⟨x₁, x₂⟩
  obtain ⟨hd₁, U₁, hx₁, ho₁, hpo₁, H₁, hH₁⟩ := h₁ x₁
  obtain ⟨hd₂, U₂, hx₂, ho₂, hpo₂, H₂, hH₂⟩ := h₂ x₂
  have : DiscreteTopology (p₁ ⁻¹' {x₁}) := hd₁
  have : DiscreteTopology (p₂ ⁻¹' {x₂}) := hd₂
  let H : Prod.map p₁ p₂ ⁻¹' (U₁ ×ˢ U₂) ≃ₜ (U₁ ×ˢ U₂) × (p₁ ⁻¹' {x₁} × p₂ ⁻¹' {x₂}) :=
    { toFun := fun z =>
        let a := H₁ ⟨z.1.1, z.2.1⟩
        let b := H₂ ⟨z.1.2, z.2.2⟩
        (⟨(a.1.1, b.1.1), ⟨a.1.2, b.1.2⟩⟩, (a.2, b.2))
      invFun := fun w =>
        let a := H₁.symm (⟨w.1.1.1, w.1.2.1⟩, w.2.1)
        let b := H₂.symm (⟨w.1.1.2, w.1.2.2⟩, w.2.2)
        ⟨(a.1, b.1), ⟨a.2, b.2⟩⟩
      left_inv := fun ⟨⟨e₁, e₂⟩, ⟨he₁, he₂⟩⟩ => by
        apply Subtype.ext; dsimp only
        exact Prod.ext (congrArg Subtype.val (H₁.left_inv ⟨e₁, he₁⟩))
          (congrArg Subtype.val (H₂.left_inv ⟨e₂, he₂⟩))
      right_inv := fun ⟨⟨⟨y₁, y₂⟩, ⟨hy₁, hy₂⟩⟩, ⟨i₁, i₂⟩⟩ => by
        dsimp only
        have e1 : H₁ (H₁.symm (⟨y₁, hy₁⟩, i₁)) = (⟨y₁, hy₁⟩, i₁) := H₁.apply_symm_apply _
        have e2 : H₂ (H₂.symm (⟨y₂, hy₂⟩, i₂)) = (⟨y₂, hy₂⟩, i₂) := H₂.apply_symm_apply _
        simp only [e1, e2]
      continuous_toFun := by
        have ca : Continuous (fun z : ↥(Prod.map p₁ p₂ ⁻¹' (U₁ ×ˢ U₂)) => H₁ ⟨z.1.1, z.2.1⟩) :=
          H₁.continuous.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
        have cb : Continuous (fun z : ↥(Prod.map p₁ p₂ ⁻¹' (U₁ ×ˢ U₂)) => H₂ ⟨z.1.2, z.2.2⟩) :=
          H₂.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
        exact (((continuous_subtype_val.comp (continuous_fst.comp ca)).prodMk
          (continuous_subtype_val.comp (continuous_fst.comp cb))).subtype_mk _).prodMk
          ((continuous_snd.comp ca).prodMk (continuous_snd.comp cb))
      continuous_invFun := by
        have ca : Continuous (fun w : ↥(U₁ ×ˢ U₂) × (↥(p₁ ⁻¹' {x₁}) × ↥(p₂ ⁻¹' {x₂})) =>
            H₁.symm (⟨w.1.1.1, w.1.2.1⟩, w.2.1)) :=
          H₁.symm.continuous.comp
            (((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
              (continuous_fst.comp continuous_snd))
        have cb : Continuous (fun w : ↥(U₁ ×ˢ U₂) × (↥(p₁ ⁻¹' {x₁}) × ↥(p₂ ⁻¹' {x₂})) =>
            H₂.symm (⟨w.1.1.2, w.1.2.2⟩, w.2.2)) :=
          H₂.symm.continuous.comp
            (((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
              (continuous_snd.comp continuous_snd))
        exact ((continuous_subtype_val.comp ca).prodMk (continuous_subtype_val.comp cb)).subtype_mk _ }
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage
    ⟨inferInstance, U₁ ×ˢ U₂, ⟨hx₁, hx₂⟩, ho₁.prod ho₂, hpo₁.prod hpo₂, H,
     fun z => Prod.ext (hH₁ ⟨z.1.1, z.2.1⟩) (hH₂ ⟨z.1.2, z.2.2⟩)⟩

private theorem torus_isCovering : IsCoveringMap torusProj :=
  isCoveringMap_prod (AddCircle.isCoveringMap_coe (1 : ℝ)) (AddCircle.isCoveringMap_coe (1 : ℝ))

private noncomputable def e2ToProd : E2 ≃ₜ ℝ × ℝ where
  toFun v := (v 0, v 1)
  invFun z := WithLp.toLp 2 ![z.1, z.2]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv z := by ext <;> rfl
  continuous_toFun :=
    ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).prodMk
      ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _))
  continuous_invFun :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd)

private noncomputable def torusLocalHomeo (v₀ : E2) : OpenPartialHomeomorph E2 Torus2 :=
  openInjToPartialHomeo (torusProj ∘ e2ToProd)
    (torusProj_isOpenMap.comp e2ToProd.isOpenMap)
    (torusProj_continuous.comp e2ToProd.continuous)
    (e2ToProd ⁻¹' r2Box (e2ToProd v₀))
    ((r2Box_isOpen (e2ToProd v₀)).preimage e2ToProd.continuous)
    ((torusProj_injOn_r2Box (e2ToProd v₀)).comp e2ToProd.injective.injOn fun _ h => h)

private noncomputable instance instChartedTorus2 : ChartedSpace E2 Torus2 where
  atlas := Set.range fun v₀ : E2 => (torusLocalHomeo v₀).symm
  chartAt b :=
    (torusLocalHomeo (e2ToProd.symm (Classical.choose (torusProj_surjective b)))).symm
  mem_chart_source b := by
    let z := Classical.choose (torusProj_surjective b)
    have hz : torusProj z = b := Classical.choose_spec (torusProj_surjective b)
    change b ∈ (torusLocalHomeo (e2ToProd.symm z)).target
    refine ⟨e2ToProd.symm z, ?_, ?_⟩
    · change e2ToProd (e2ToProd.symm z) ∈ r2Box (e2ToProd (e2ToProd.symm z))
      exact mem_r2Box_self _
    · simp [hz]
  chart_mem_atlas _ := ⟨_, rfl⟩

private instance instManifoldTorus2 : IsManifold (𝓡 2) ∞ Torus2 := by
  have hsmooth : ∀ a b : E2, ContDiffOn ℝ ∞
      ((torusLocalHomeo a).symm.symm ≫ₕ (torusLocalHomeo b).symm)
      ((torusLocalHomeo a).symm.symm ≫ₕ (torusLocalHomeo b).symm).source := by
    intro a b w hw
    refine ContDiffAt.contDiffWithinAt ?_
    let f := (torusLocalHomeo a).trans (torusLocalHomeo b).symm
    have hsrc : IsOpen f.source := f.open_source
    have hwf : w ∈ f.source := hw
    have hproj : ∀ u ∈ f.source, torusProj (e2ToProd (f u)) = torusProj (e2ToProd u) := by
      intro u hu
      exact (torusLocalHomeo b).right_inv hu.2
    obtain ⟨⟨m, n⟩, hmn⟩ := (torusProj_eq_iff _ _).mp (hproj w hwf)
    let c : E2 := e2ToProd.symm ((m : ℝ), (n : ℝ))
    have hfc : ContinuousAt f w := f.continuousOn.continuousAt (hsrc.mem_nhds hwf)
    have heq : f =ᶠ[nhds w] fun u => u + c := by
      have h0 : ContinuousAt (fun u => e2ToProd (f u) - e2ToProd u) w :=
        (e2ToProd.continuous.continuousAt.comp hfc).sub e2ToProd.continuous.continuousAt
      have hw0 : e2ToProd (f w) - e2ToProd w = ((m : ℝ), (n : ℝ)) := by
        ext
        · have := congrArg Prod.fst hmn; dsimp at this ⊢; linarith
        · have := congrArg Prod.snd hmn; dsimp at this ⊢; linarith
      have hopen : IsOpen (r2Box ((m : ℝ), (n : ℝ))) := r2Box_isOpen _
      have hmem : e2ToProd (f w) - e2ToProd w ∈ r2Box ((m : ℝ), (n : ℝ)) := by
        rw [hw0]; exact mem_r2Box_self _
      filter_upwards [hsrc.mem_nhds hwf, h0.preimage_mem_nhds (hopen.mem_nhds hmem)] with u hu hnb
      obtain ⟨⟨m', n'⟩, hmn'⟩ := (torusProj_eq_iff _ _).mp (hproj u hu)
      have h1 : (e2ToProd (f u)).1 = (e2ToProd u).1 + m' := congrArg Prod.fst hmn'
      have h2 : (e2ToProd (f u)).2 = (e2ToProd u).2 + n' := congrArg Prod.snd hmn'
      have hm' : m' - m = 0 := int_eq_zero_of_abs_lt_one <| by
        have : |((m' - m : ℤ) : ℝ)| < 1 / 3 := by
          push_cast
          have hnb1 : |(e2ToProd (f u)).1 - (e2ToProd u).1 - (m : ℝ)| < 1 / 3 := hnb.1
          rwa [h1, add_sub_cancel_left] at hnb1
        linarith
      have hn' : n' - n = 0 := int_eq_zero_of_abs_lt_one <| by
        have : |((n' - n : ℤ) : ℝ)| < 1 / 3 := by
          push_cast
          have hnb2 : |(e2ToProd (f u)).2 - (e2ToProd u).2 - (n : ℝ)| < 1 / 3 := hnb.2
          rwa [h2, add_sub_cancel_left] at hnb2
        linarith
      have hmm : m' = m := sub_eq_zero.mp hm'
      have hnn : n' = n := sub_eq_zero.mp hn'
      subst hmm; subst hnn
      ext i; fin_cases i
      · simpa [e2ToProd, c] using h1
      · simpa [e2ToProd, c] using h2
    exact (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq heq
  exact isManifold_of_contDiffOn (𝓡 2) ∞ Torus2 (by
    rintro _ _ ⟨v₁, rfl⟩ ⟨v₂, rfl⟩
    simpa [Function.comp_id, Function.id_comp] using hsmooth v₁ v₂)

private def torusBase : Torus2 := ((0 : S1), (0 : S1))

private theorem torusBase_eq : torusBase = torusProj (0, 0) := by
  simp [torusBase, torusProj]

private noncomputable def rawLoopLift (γ : Path torusBase torusBase) : C(I, ℝ × ℝ) :=
  torus_isCovering.liftPath γ.toContinuousMap (0, 0) (γ.source.trans torusBase_eq)

private noncomputable def rawWind (γ : Path torusBase torusBase) : ℤ × ℤ :=
  (Int.floor (rawLoopLift γ 1).1, Int.floor (rawLoopLift γ 1).2)

private theorem rawLoopLift_one (γ : Path torusBase torusBase) :
    rawLoopLift γ 1 = (((rawWind γ).1 : ℝ), ((rawWind γ).2 : ℝ)) := by
  have hp : torusProj (rawLoopLift γ 1) = torusBase := by
    have := congrFun (torus_isCovering.liftPath_lifts γ.toContinuousMap (0, 0) (γ.source.trans torusBase_eq)) 1
    exact this.trans γ.target
  obtain ⟨⟨m, n⟩, hmn⟩ := (torusProj_eq_iff _ (0, 0)).mp (hp.trans torusBase_eq)
  simp only [zero_add] at hmn
  rw [rawWind, hmn]; simp

private theorem rawWind_homotopic {γ₀ γ₁ : Path torusBase torusBase}
    (h : Path.Homotopic γ₀ γ₁) : rawWind γ₀ = rawWind γ₁ := by
  have h1 : rawLoopLift γ₀ 1 = rawLoopLift γ₁ 1 :=
    torus_isCovering.liftPath_apply_one_eq_of_homotopicRel h (0, 0) (γ₀.source.trans torusBase_eq) (γ₁.source.trans torusBase_eq)
  simp only [rawWind, h1]

private noncomputable def quotWind : Path.Homotopic.Quotient torusBase torusBase → ℤ × ℤ :=
  Quotient.lift rawWind fun _ _ => rawWind_homotopic

private noncomputable def torusWind (g : FundamentalGroup Torus2 torusBase) : ℤ × ℤ :=
  quotWind (FundamentalGroup.toPath g)

private theorem torusWind_one : torusWind 1 = (0, 0) := by
  change rawWind (Path.refl torusBase) = (0, 0)
  have hconst : rawLoopLift (Path.refl torusBase) = ContinuousMap.const I (0, 0) :=
    torus_isCovering.liftPath_const torusBase_eq
  simp [rawWind, hconst]

private theorem rawWind_trans (γ₂ γ₁ : Path torusBase torusBase) :
    rawWind (γ₂.trans γ₁) = rawWind γ₁ + rawWind γ₂ := by
  let Γ₂ := rawLoopLift γ₂
  let Γ₁ := rawLoopLift γ₁
  let p₂ : Path (0, 0) (Γ₂ 1) :=
    { toFun := Γ₂
      continuous_toFun := Γ₂.continuous
      source' := torus_isCovering.liftPath_zero _ _ _
      target' := rfl }
  let p₁ : Path (Γ₂ 1) (Γ₂ 1 + Γ₁ 1) :=
    { toFun := fun t => Γ₂ 1 + Γ₁ t
      continuous_toFun := continuous_const.add Γ₁.continuous
      source' := by simp [Γ₁, rawLoopLift, torus_isCovering.liftPath_zero]
      target' := rfl }
  have hΓ : (p₂.trans p₁).toContinuousMap = rawLoopLift (γ₂.trans γ₁) := by
    dsimp only [rawLoopLift]; rw [torus_isCovering.eq_liftPath_iff']
    refine ⟨?_, by simp [p₂, Γ₂, rawLoopLift]⟩
    refine funext fun t => ?_
    simp only [Function.comp_apply, Path.coe_toContinuousMap]
    have hl₂ : ∀ s, torusProj (Γ₂ s) = γ₂ s :=
      congrFun (torus_isCovering.liftPath_lifts γ₂.toContinuousMap (0, 0) (γ₂.source.trans torusBase_eq))
    have hl₁ : ∀ s, torusProj (Γ₁ s) = γ₁ s :=
      congrFun (torus_isCovering.liftPath_lifts γ₁.toContinuousMap (0, 0) (γ₁.source.trans torusBase_eq))
    have hshift : ∀ z : ℝ × ℝ, torusProj (Γ₂ 1 + z) = torusProj z := fun z => by
      rw [rawLoopLift_one γ₂]
      refine Prod.ext ?_ ?_
      · change ((↑(rawWind γ₂).1 + z.1 : ℝ) : S1) = (z.1 : S1)
        rw [add_comm]; exact s1_coe_add_int z.1 (rawWind γ₂).1
      · change ((↑(rawWind γ₂).2 + z.2 : ℝ) : S1) = (z.2 : S1)
        rw [add_comm]; exact s1_coe_add_int z.2 (rawWind γ₂).2
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs with ht
    · exact hl₂ _
    · change torusProj (Γ₂ 1 + Γ₁ _) = γ₁ _
      exact (hshift _).trans (hl₁ _)
  have hone : rawLoopLift (γ₂.trans γ₁) 1 =
      ((((rawWind γ₁).1 + (rawWind γ₂).1 : ℤ) : ℝ),
       (((rawWind γ₁).2 + (rawWind γ₂).2 : ℤ) : ℝ)) := by
    rw [← hΓ]
    change (p₂.trans p₁) 1 = _
    rw [(p₂.trans p₁).target, rawLoopLift_one γ₂, rawLoopLift_one γ₁]
    push_cast; ext <;> dsimp <;> ring
  rw [rawWind, hone, Int.floor_intCast, Int.floor_intCast]; rfl

private theorem torusWind_mul (g h : FundamentalGroup Torus2 torusBase) :
    torusWind (g * h) = torusWind g + torusWind h := by
  change quotWind (FundamentalGroup.toPath (g * h)) =
    quotWind (FundamentalGroup.toPath g) + quotWind (FundamentalGroup.toPath h)
  have hmul : FundamentalGroup.toPath (g * h) =
      (FundamentalGroup.toPath h).trans (FundamentalGroup.toPath g) := rfl
  rw [hmul]
  refine Quotient.inductionOn₂ (FundamentalGroup.toPath h) (FundamentalGroup.toPath g)
    fun γ₂ γ₁ => rawWind_trans γ₂ γ₁

private noncomputable instance instSimplyConnR2 : SimplyConnectedSpace (ℝ × ℝ) := inferInstance

private noncomputable def torusUC : UniversalCoverData Torus2 torusBase where
  Bt := ℝ × ℝ
  proj := torusProj
  isCovering := torus_isCovering
  base := (0, 0)
  proj_base := torusBase_eq.symm
  deck z g := (z.1 + (torusWind g).1, z.2 + (torusWind g).2)
  continuous_deck g :=
    (continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)
  proj_deck z g := Prod.ext (s1_coe_add_int z.1 (torusWind g).1)
    (s1_coe_add_int z.2 (torusWind g).2)
  deck_one z := by rw [torusWind_one]; simp
  deck_mul z g h := by
    simp only [torusWind_mul, Prod.fst_add, Prod.snd_add, Int.cast_add, add_assoc]
  deck_base γ := by
    have hfp : torusWind (FundamentalGroup.fromPath ⟦γ⟧) = rawWind γ := rfl
    refine ⟨{ toFun := rawLoopLift γ
              continuous_toFun := (rawLoopLift γ).continuous
              source' := torus_isCovering.liftPath_zero _ _ _
              target' := by rw [rawLoopLift_one, hfp]; simp },
      congrFun (torus_isCovering.liftPath_lifts γ.toContinuousMap (0, 0) (γ.source.trans torusBase_eq))⟩

private def torusLoop1 : Path torusBase torusBase where
  toFun t := (((t : ℝ) : S1), (0 : S1))
  continuous_toFun :=
    (continuous_quotient_mk'.comp continuous_subtype_val).prodMk continuous_const
  source' := rfl
  target' := Prod.ext (by have h := s1_coe_add_int 0 1; simp only [Int.cast_one, zero_add] at h; exact h) rfl

private def torusLoop2 : Path torusBase torusBase where
  toFun t := ((0 : S1), ((t : ℝ) : S1))
  continuous_toFun :=
    continuous_const.prodMk (continuous_quotient_mk'.comp continuous_subtype_val)
  source' := rfl
  target' := Prod.ext rfl (by have h := s1_coe_add_int 0 1; simp only [Int.cast_one, zero_add] at h; exact h)

private def torusGen1 : FundamentalGroup Torus2 torusBase :=
  FundamentalGroup.fromPath ⟦torusLoop1⟧

private def torusGen2 : FundamentalGroup Torus2 torusBase :=
  FundamentalGroup.fromPath ⟦torusLoop2⟧

private theorem torusWind_gen1 : torusWind torusGen1 = (1, 0) := by
  change rawWind torusLoop1 = (1, 0)
  have hΓ : (⟨fun t : I => ((t : ℝ), (0 : ℝ)),
      continuous_subtype_val.prodMk continuous_const⟩ : C(I, ℝ × ℝ)) =
      rawLoopLift torusLoop1 := by
    dsimp only [rawLoopLift]; rw [torus_isCovering.eq_liftPath_iff']
    exact ⟨rfl, rfl⟩
  rw [rawWind, ← hΓ]; simp

private theorem torusWind_gen2 : torusWind torusGen2 = (0, 1) := by
  change rawWind torusLoop2 = (0, 1)
  have hΓ : (⟨fun t : I => ((0 : ℝ), (t : ℝ)),
      continuous_const.prodMk continuous_subtype_val⟩ : C(I, ℝ × ℝ)) =
      rawLoopLift torusLoop2 := by
    dsimp only [rawLoopLift]; rw [torus_isCovering.eq_liftPath_iff']
    exact ⟨rfl, rfl⟩
  rw [rawWind, ← hΓ]; simp

private theorem torusWind_zpow_gen (m n : ℤ) :
    torusWind (torusGen1 ^ m * torusGen2 ^ n) = (m, n) := by
  let windHom : FundamentalGroup Torus2 torusBase →* Multiplicative (ℤ × ℤ) :=
    { toFun := fun g => Multiplicative.ofAdd (torusWind g)
      map_one' := by change Multiplicative.ofAdd (torusWind 1) = 1; rw [torusWind_one]; rfl
      map_mul' := fun g h => by rw [torusWind_mul, ofAdd_add] }
  have h : Multiplicative.toAdd (windHom (torusGen1 ^ m * torusGen2 ^ n)) = (m, n) := by
    simp only [map_mul, map_zpow, toAdd_mul, toAdd_zpow]
    change m • torusWind torusGen1 + n • torusWind torusGen2 = (m, n)
    rw [torusWind_gen1, torusWind_gen2]
    ext <;> simp
  exact h

/-! ### Section 3: The smooth closed 3-manifold `F = ℝP³ = S³/{±1}` and quaternion action -/

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)
private abbrev S3 : Type := Metric.sphere (0 : E4) 1

private instance instFactDimE4 : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

private def mkE4 (a b c d : ℝ) : E4 := WithLp.toLp 2 ![a, b, c, d]

private def qMul (u v : E4) : E4 :=
  mkE4
    (u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3)
    (u 0 * v 1 + u 1 * v 0 + u 2 * v 3 - u 3 * v 2)
    (u 0 * v 2 - u 1 * v 3 + u 2 * v 0 + u 3 * v 1)
    (u 0 * v 3 + u 1 * v 2 - u 2 * v 1 + u 3 * v 0)

private def qConj (u : E4) : E4 := mkE4 (u 0) (-u 1) (-u 2) (-u 3)

private theorem e4_norm_sq (u : E4) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]

private theorem qMul_assoc (u v w : E4) : qMul (qMul u v) w = qMul u (qMul v w) := by
  ext i; fin_cases i <;> simp [qMul, mkE4] <;> ring

private theorem qMul_norm_sq (u v : E4) : ‖qMul u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [e4_norm_sq, e4_norm_sq, e4_norm_sq]
  simp only [qMul, mkE4, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private theorem qMul_norm (u v : E4) : ‖qMul u v‖ = ‖u‖ * ‖v‖ := by
  have h1 : 0 ≤ ‖qMul u v‖ := norm_nonneg _
  have h2 : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [qMul_norm_sq u v, sq_nonneg (‖qMul u v‖ - ‖u‖ * ‖v‖)]

private theorem qConj_norm_sq (u : E4) : ‖qConj u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [e4_norm_sq, e4_norm_sq]; simp [qConj, mkE4]

private theorem qConj_mul_self (u v : E4) (hu : ‖u‖ = 1) :
    qMul (qConj u) (qMul u v) = v := by
  have hsq : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 + u.ofLp 2 ^ 2 + u.ofLp 3 ^ 2 = 1 := by
    have := e4_norm_sq u; rw [hu, one_pow] at this; exact this.symm
  ext i; fin_cases i
  · change (qMul _ _).ofLp 0 = v.ofLp 0
    simp only [qMul, qConj, mkE4, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; linear_combination v.ofLp 0 * hsq
  · change (qMul _ _).ofLp 1 = v.ofLp 1
    simp only [qMul, qConj, mkE4, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; linear_combination v.ofLp 1 * hsq
  · change (qMul _ _).ofLp 2 = v.ofLp 2
    simp only [qMul, qConj, mkE4, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; linear_combination v.ofLp 2 * hsq
  · change (qMul _ _).ofLp 3 = v.ofLp 3
    simp only [qMul, qConj, mkE4, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; linear_combination v.ofLp 3 * hsq

private theorem qMul_conj_self (u v : E4) (hu : ‖u‖ = 1) :
    qMul u (qMul (qConj u) v) = v := by
  have hsq : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 + u.ofLp 2 ^ 2 + u.ofLp 3 ^ 2 = 1 := by
    have := e4_norm_sq u; rw [hu, one_pow] at this; exact this.symm
  ext i; fin_cases i
  · change (qMul _ _).ofLp 0 = v.ofLp 0
    simp only [qMul, qConj, mkE4, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; linear_combination v.ofLp 0 * hsq
  · change (qMul _ _).ofLp 1 = v.ofLp 1
    simp only [qMul, qConj, mkE4, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; linear_combination v.ofLp 1 * hsq
  · change (qMul _ _).ofLp 2 = v.ofLp 2
    simp only [qMul, qConj, mkE4, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; linear_combination v.ofLp 2 * hsq
  · change (qMul _ _).ofLp 3 = v.ofLp 3
    simp only [qMul, qConj, mkE4, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; linear_combination v.ofLp 3 * hsq

private theorem qMul_neg_right (u v : E4) : qMul u (-v) = -qMul u v := by
  ext i; fin_cases i <;> simp [qMul, mkE4] <;> ring

private theorem qMul_neg_left (u v : E4) : qMul (-u) v = -qMul u v := by
  ext i; fin_cases i <;> simp [qMul, mkE4] <;> ring

private noncomputable def qLeftCLM (u : E4) : E4 →L[ℝ] E4 :=
  LinearMap.toContinuousLinearMap
    { toFun := qMul u
      map_add' := fun v w => by ext i; fin_cases i <;> simp [qMul, mkE4] <;> ring
      map_smul' := fun r v => by ext i; fin_cases i <;> simp [qMul, mkE4] <;> ring }

private theorem s3_norm (x : S3) : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2

private def s3Mul (u v : S3) : S3 :=
  ⟨qMul u.1 v.1, mem_sphere_zero_iff_norm.mpr (by rw [qMul_norm, s3_norm, s3_norm, one_mul])⟩

private def s3Conj (u : S3) : S3 :=
  ⟨qConj u.1, mem_sphere_zero_iff_norm.mpr <| by
    have h := qConj_norm_sq u.1; rw [s3_norm u, one_pow] at h
    nlinarith [norm_nonneg (qConj u.1)]⟩

private def s3Neg (x : S3) : S3 :=
  ⟨-x.1, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, s3_norm])⟩

private theorem s3Left_smooth (u : S3) : ContMDiff (𝓡 3) (𝓡 3) ∞ (s3Mul u) := by
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, E4) ∞ (fun x : S3 => qLeftCLM u.1 x.1) :=
    (qLeftCLM u.1).contDiff.contMDiff.comp contMDiff_coe_sphere
  exact h1.codRestrict_sphere _

private theorem s3Neg_smooth : ContMDiff (𝓡 3) (𝓡 3) ∞ s3Neg :=
  (contDiff_neg.contMDiff.comp (contMDiff_coe_sphere (E := E4) (n := 3))).codRestrict_sphere _

private def q1 : S3 := ⟨mkE4 1 0 0 0, mem_sphere_zero_iff_norm.mpr <| by
  have h : ‖mkE4 1 0 0 0‖ ^ 2 = 1 := by rw [e4_norm_sq]; simp [mkE4]
  nlinarith [norm_nonneg (mkE4 1 0 0 0)]⟩

private def qi : S3 := ⟨mkE4 0 1 0 0, mem_sphere_zero_iff_norm.mpr <| by
  have h : ‖mkE4 0 1 0 0‖ ^ 2 = 1 := by rw [e4_norm_sq]; simp [mkE4]
  nlinarith [norm_nonneg (mkE4 0 1 0 0)]⟩

private def qj : S3 := ⟨mkE4 0 0 1 0, mem_sphere_zero_iff_norm.mpr <| by
  have h : ‖mkE4 0 0 1 0‖ ^ 2 = 1 := by rw [e4_norm_sq]; simp [mkE4]
  nlinarith [norm_nonneg (mkE4 0 0 1 0)]⟩

private def qk : S3 := ⟨mkE4 0 0 0 1, mem_sphere_zero_iff_norm.mpr <| by
  have h : ‖mkE4 0 0 0 1‖ ^ 2 = 1 := by rw [e4_norm_sq]; simp [mkE4]
  nlinarith [norm_nonneg (mkE4 0 0 0 1)]⟩

private theorem qMul_q1 (v : E4) : qMul q1.1 v = v := by
  ext i; fin_cases i <;> simp [qMul, q1, mkE4]

private theorem qi_sq : qMul qi.1 qi.1 = -q1.1 := by
  ext i; fin_cases i <;> simp [qMul, qi, q1, mkE4]

private theorem qj_sq : qMul qj.1 qj.1 = -q1.1 := by
  ext i; fin_cases i <;> simp [qMul, qj, q1, mkE4]

private theorem qi_mul_qj : qMul qi.1 qj.1 = qk.1 := by
  ext i; fin_cases i <;> simp [qMul, qi, qj, qk, mkE4]

private theorem qj_mul_qi : qMul qj.1 qi.1 = -qk.1 := by
  ext i; fin_cases i <;> simp [qMul, qi, qj, qk, mkE4]

private def rp3Setoid : Setoid S3 where
  r x y := x = y ∨ x = s3Neg y
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by
        rintro x y (rfl | rfl)
        · exact Or.inl rfl
        · right; ext; simp [s3Neg]
      trans := by
        rintro x y z (rfl | rfl) (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · left; ext; simp [s3Neg] }

private abbrev RP3 : Type := Quotient rp3Setoid

private def qRP3 : S3 → RP3 := Quotient.mk rp3Setoid

private theorem qRP3_continuous : Continuous qRP3 := continuous_quot_mk

private theorem qRP3_surjective : Function.Surjective qRP3 := Quotient.mk_surjective

private theorem qRP3_neg (x : S3) : qRP3 (s3Neg x) = qRP3 x :=
  Quotient.sound (Or.inr rfl)

private theorem qRP3_eq_iff (x y : S3) : qRP3 x = qRP3 y ↔ x = y ∨ x = s3Neg y :=
  Quotient.eq

private theorem qRP3_preimage_image (U : Set S3) :
    qRP3 ⁻¹' (qRP3 '' U) = U ∪ s3Neg ⁻¹' U := by
  ext x
  simp only [Set.mem_preimage, Set.mem_image, qRP3_eq_iff, Set.mem_union]
  constructor
  · rintro ⟨y, hy, rfl | h⟩
    · exact Or.inl hy
    · rw [h] at hy; exact Or.inr hy
  · rintro (hx | hx)
    · exact ⟨x, hx, Or.inl rfl⟩
    · exact ⟨s3Neg x, hx, Or.inr (by ext; simp [s3Neg])⟩

private theorem qRP3_isOpenMap : IsOpenMap qRP3 := fun U hU =>
  isOpen_coinduced.mpr <| by
    change IsOpen (qRP3 ⁻¹' (qRP3 '' U))
    rw [qRP3_preimage_image]
    exact hU.union (hU.preimage s3Neg_smooth.continuous)

private instance instNonemptyRP3 : Nonempty RP3 := ⟨qRP3 q1⟩

private instance instCompactRP3 : CompactSpace RP3 :=
  ⟨by rw [← Set.range_eq_univ.mpr qRP3_surjective]
      exact isCompact_range qRP3_continuous⟩

private instance instSecondCountRP3 : SecondCountableTopology RP3 :=
  secondCountable_of_open_surj qRP3_continuous qRP3_isOpenMap qRP3_surjective

private instance instT2RP3 : T2Space RP3 := by
  refine ⟨fun a b hab => ?_⟩
  obtain ⟨x, rfl⟩ := qRP3_surjective a
  obtain ⟨y, rfl⟩ := qRP3_surjective b
  have h1 : x ≠ y := fun h => hab (congrArg qRP3 h)
  have h2 : x ≠ s3Neg y := fun h => hab (Quotient.sound (Or.inr h))
  let r : ℝ := min (dist x y) (dist x (s3Neg y)) / 2
  have hr : 0 < r := half_pos (lt_min (dist_pos.mpr h1) (dist_pos.mpr h2))
  refine ⟨qRP3 '' Metric.ball x r, qRP3 '' Metric.ball y r,
    qRP3_isOpenMap _ Metric.isOpen_ball, qRP3_isOpenMap _ Metric.isOpen_ball,
    ⟨x, Metric.mem_ball_self hr, rfl⟩, ⟨y, Metric.mem_ball_self hr, rfl⟩,
    Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
  rw [Metric.mem_ball] at hu hv
  have hdv : dist (s3Neg v) (s3Neg y) = dist v y := by
    simp [Subtype.dist_eq, s3Neg, dist_neg_neg]
  rcases (qRP3_eq_iff u v).mp huv.symm with rfl | rfl
  · have hlt : dist x y < 2 * r := by linarith [dist_triangle_right x y u, dist_comm x u, dist_comm y u]
    have hle : 2 * r ≤ dist x y := by
      have : min (dist x y) (dist x (s3Neg y)) ≤ dist x y := min_le_left _ _
      dsimp only [r]; linarith
    linarith
  · have hlt : dist x (s3Neg y) < 2 * r := by
      have ht := dist_triangle_right x (s3Neg y) (s3Neg v)
      have hv' : dist (s3Neg v) (s3Neg y) < r := hdv.symm ▸ hv
      have hu' : dist x (s3Neg v) < r := by rw [dist_comm]; exact hu
      linarith [dist_comm (s3Neg v) (s3Neg y), dist_comm (s3Neg v) x]
    have hle : 2 * r ≤ dist x (s3Neg y) := by
      have : min (dist x y) (dist x (s3Neg y)) ≤ dist x (s3Neg y) := min_le_right _ _
      dsimp only [r]; linarith
    linarith

private def s3Hemi (x₀ : S3) : Set S3 := {x : S3 | 0 < @inner ℝ E4 _ x.1 x₀.1}

private theorem s3Hemi_isOpen (x₀ : S3) : IsOpen (s3Hemi x₀) :=
  isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)

private theorem mem_s3Hemi_self (x₀ : S3) : x₀ ∈ s3Hemi x₀ := by
  change 0 < @inner ℝ E4 _ x₀.1 x₀.1
  rw [real_inner_self_eq_norm_sq, s3_norm]; norm_num

private theorem qRP3_injOn_s3Hemi (x₀ : S3) : Set.InjOn qRP3 (s3Hemi x₀) := by
  intro x hx y hy hxy
  rcases (qRP3_eq_iff x y).mp hxy with rfl | rfl
  · rfl
  · exfalso
    have hx' : 0 < @inner ℝ E4 _ (s3Neg y).1 x₀.1 := hx
    simp only [s3Neg, inner_neg_left, Left.neg_pos_iff] at hx'
    exact lt_asymm hx' hy

private noncomputable instance instNonemptyS3 : Nonempty S3 := ⟨q1⟩

private noncomputable def rp3HemiHomeo (x₀ : S3) : OpenPartialHomeomorph S3 RP3 :=
  openInjToPartialHomeo qRP3 qRP3_isOpenMap qRP3_continuous (s3Hemi x₀)
    (s3Hemi_isOpen x₀) (qRP3_injOn_s3Hemi x₀)

private theorem rp3Hemi_disjoint (x₀ : S3) :
    Disjoint (s3Hemi x₀) (s3Hemi (s3Neg x₀)) :=
  Set.disjoint_left.mpr fun x h1 h2 => by
    have h2' : 0 < @inner ℝ E4 _ x.1 (-x₀.1) := h2
    rw [inner_neg_right, Left.neg_pos_iff] at h2'
    exact lt_asymm h1 h2'

private theorem rp3_isCovering : IsCoveringMap qRP3 := by
  intro p
  obtain ⟨x₀, rfl⟩ := qRP3_surjective p
  let hPos := rp3HemiHomeo x₀
  let hNeg := rp3HemiHomeo (s3Neg x₀)
  let B := qRP3 '' s3Hemi x₀
  have hBopen : IsOpen B := qRP3_isOpenMap _ (s3Hemi_isOpen x₀)
  have hNegTgt : hNeg.target = B := by
    ext q; simp only [hNeg, rp3HemiHomeo, openInjToPartialHomeo, B,
      Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨s3Neg x, ?_, qRP3_neg x⟩
      change 0 < @inner ℝ E4 _ (-x.1) x₀.1
      have : 0 < @inner ℝ E4 _ x.1 (-x₀.1) := hx
      rwa [inner_neg_left, ← inner_neg_right]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨s3Neg x, ?_, qRP3_neg x⟩
      change 0 < @inner ℝ E4 _ (-x.1) (-x₀.1)
      rwa [inner_neg_left, inner_neg_right, neg_neg]
  have hpre : qRP3 ⁻¹' B = s3Hemi x₀ ∪ s3Hemi (s3Neg x₀) := by
    rw [qRP3_preimage_image]
    ext x; simp only [Set.mem_union, Set.mem_preimage, s3Hemi, Set.mem_ofPred, s3Neg,
      inner_neg_left, inner_neg_right]
  classical
  let trivB : Bundle.Trivialization Bool qRP3 :=
    { toFun := fun x => (qRP3 x, if x ∈ s3Hemi x₀ then true else false)
      invFun := fun qb => if qb.2 then hPos.symm qb.1 else hNeg.symm qb.1
      source := qRP3 ⁻¹' B
      target := B ×ˢ Set.univ
      map_source' := fun x hx => ⟨hx, trivial⟩
      map_target' := fun ⟨q, b⟩ ⟨hq, _⟩ => by
        cases b
        · have hr : qRP3 (hNeg.symm q) = q := hNeg.right_inv (hNegTgt.symm ▸ hq)
          change qRP3 (hNeg.symm q) ∈ B; rwa [hr]
        · have hr : qRP3 (hPos.symm q) = q := hPos.right_inv hq
          change qRP3 (hPos.symm q) ∈ B; rwa [hr]
      left_inv' := fun x hx => by
        rw [hpre] at hx
        by_cases hx1 : x ∈ s3Hemi x₀
        · simp only [hx1, ↓reduceIte]; exact hPos.left_inv hx1
        · have hx2 : x ∈ s3Hemi (s3Neg x₀) := hx.resolve_left hx1
          simp only [hx1, ↓reduceIte, Bool.false_eq_true]; exact hNeg.left_inv hx2
      right_inv' := fun ⟨q, b⟩ ⟨hq, _⟩ => by
        cases b
        · have hq' : q ∈ hNeg.target := hNegTgt.symm ▸ hq
          have hm : hNeg.symm q ∈ s3Hemi (s3Neg x₀) := hNeg.map_target hq'
          have hnm : hNeg.symm q ∉ s3Hemi x₀ :=
            Set.disjoint_right.mp (rp3Hemi_disjoint x₀) hm
          simp [hnm, (show qRP3 (hNeg.symm q) = q from hNeg.right_inv hq')]
        · have hm : hPos.symm q ∈ s3Hemi x₀ := hPos.map_target hq
          simp [hm, (show qRP3 (hPos.symm q) = q from hPos.right_inv hq)]
      open_source := hBopen.preimage qRP3_continuous
      open_target := hBopen.prod isOpen_univ
      continuousOn_toFun := by
        refine qRP3_continuous.continuousOn.prodMk (fun x hx => ?_)
        rw [hpre] at hx
        rcases hx with hx1 | hx2
        · refine ContinuousAt.continuousWithinAt ((@continuousAt_const S3 Bool _ _ x true).congr_of_eventuallyEq ?_)
          filter_upwards [(s3Hemi_isOpen x₀).mem_nhds hx1] with y hy
          simp [hy]
        · refine ContinuousAt.continuousWithinAt ((@continuousAt_const S3 Bool _ _ x false).congr_of_eventuallyEq ?_)
          filter_upwards [(s3Hemi_isOpen (s3Neg x₀)).mem_nhds hx2] with y hy
          have hny : y ∉ s3Hemi x₀ := Set.disjoint_right.mp (rp3Hemi_disjoint x₀) hy
          simp [hny]
      continuousOn_invFun := by
        rintro ⟨q, b⟩ ⟨hq, _⟩
        cases b
        · have hopen : IsOpen (B ×ˢ ({false} : Set Bool)) := hBopen.prod (isOpen_discrete _)
          have hc : ContinuousOn (fun qb : RP3 × Bool => hNeg.symm qb.1)
              (B ×ˢ ({false} : Set Bool)) :=
            hNeg.continuousOn_invFun.comp continuous_fst.continuousOn
              (fun _ h => hNegTgt.symm ▸ h.1)
          exact ((hc.continuousAt (hopen.mem_nhds ⟨hq, rfl⟩)).congr_of_eventuallyEq <| by
            filter_upwards [hopen.mem_nhds ⟨hq, rfl⟩] with ⟨q', b'⟩ ⟨_, hb'⟩
            cases hb'; rfl).continuousWithinAt
        · have hopen : IsOpen (B ×ˢ ({true} : Set Bool)) := hBopen.prod (isOpen_discrete _)
          have hc : ContinuousOn (fun qb : RP3 × Bool => hPos.symm qb.1)
              (B ×ˢ ({true} : Set Bool)) :=
            hPos.continuousOn_invFun.comp continuous_fst.continuousOn (fun _ h => h.1)
          exact ((hc.continuousAt (hopen.mem_nhds ⟨hq, rfl⟩)).congr_of_eventuallyEq <| by
            filter_upwards [hopen.mem_nhds ⟨hq, rfl⟩] with ⟨q', b'⟩ ⟨_, hb'⟩
            cases hb'; rfl).continuousWithinAt
      baseSet := B
      open_baseSet := hBopen
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun _ _ => rfl }
  exact (IsEvenlyCovered.of_trivialization (t := trivB) ⟨x₀, mem_s3Hemi_self x₀, rfl⟩).to_isEvenlyCovered_preimage

private noncomputable def rp3Chart (x₀ : S3) : OpenPartialHomeomorph RP3 E3 :=
  (rp3HemiHomeo x₀).symm.trans (chartAt E3 x₀)

private noncomputable instance instChartedRP3 : ChartedSpace E3 RP3 where
  atlas := Set.range rp3Chart
  chartAt p := rp3Chart (Classical.choose (qRP3_surjective p))
  mem_chart_source p := by
    let x₀ := Classical.choose (qRP3_surjective p)
    have hx₀ : qRP3 x₀ = p := Classical.choose_spec (qRP3_surjective p)
    have hp : p ∈ (rp3HemiHomeo x₀).target := ⟨x₀, mem_s3Hemi_self x₀, hx₀⟩
    refine ⟨hp, ?_⟩
    have hsym : (rp3HemiHomeo x₀).symm p = x₀ := by
      rw [← hx₀]; exact (rp3HemiHomeo x₀).left_inv (mem_s3Hemi_self x₀)
    change (rp3HemiHomeo x₀).symm p ∈ (chartAt E3 x₀).source
    rw [hsym]; exact mem_chart_source E3 x₀
  chart_mem_atlas _ := ⟨_, rfl⟩

private theorem rp3Hemi_transition_smooth (x₁ x₂ : S3) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ ((rp3HemiHomeo x₁).trans (rp3HemiHomeo x₂).symm)
      ((rp3HemiHomeo x₁).trans (rp3HemiHomeo x₂).symm).source := by
  intro x hx
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hopen := ((rp3HemiHomeo x₁).trans (rp3HemiHomeo x₂).symm).open_source
  let y := (rp3HemiHomeo x₂).symm (qRP3 x)
  have hy : y ∈ s3Hemi x₂ := (rp3HemiHomeo x₂).map_target hx.2
  have hqy : qRP3 y = qRP3 x := (rp3HemiHomeo x₂).right_inv hx.2
  rcases (qRP3_eq_iff y x).mp hqy with hxy | hxy
  · have hx2 : x ∈ s3Hemi x₂ := hxy ▸ hy
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(s3Hemi_isOpen x₂).mem_nhds hx2] with z hz
    exact (rp3HemiHomeo x₂).left_inv hz
  · have hx2 : s3Neg x ∈ s3Hemi x₂ := by
      have : s3Neg x = y := hxy.symm
      rwa [this]
    refine s3Neg_smooth.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(s3Hemi_isOpen x₂).preimage s3Neg_smooth.continuous |>.mem_nhds hx2] with z hz
    change (rp3HemiHomeo x₂).symm (qRP3 z) = s3Neg z
    rw [← qRP3_neg z]
    exact (rp3HemiHomeo x₂).left_inv hz

private instance instManifoldRP3 : IsManifold (𝓡 3) ∞ RP3 := by
  have hdir : ∀ x₁ x₂ : S3, ContDiffOn ℝ ∞
      ((rp3Chart x₁).symm ≫ₕ rp3Chart x₂)
      ((rp3Chart x₁).symm ≫ₕ rp3Chart x₂).source := by
    intro x₁ x₂ u hu
    refine ContDiffAt.contDiffWithinAt ?_
    let tr := (rp3HemiHomeo x₁).trans (rp3HemiHomeo x₂).symm
    let y₁ := (chartAt E3 x₁).symm u
    have hu1 : u ∈ (chartAt E3 x₁).target := hu.1.1
    have hy1_tr : y₁ ∈ tr.source := ⟨hu.1.2, hu.2.1⟩
    have hy2_ch : tr y₁ ∈ (chartAt E3 x₂).source := hu.2.2
    have hc1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (chartAt E3 x₁).symm u :=
      contMDiffOn_chart_symm.contMDiffAt ((chartAt E3 x₁).open_target.mem_nhds hu1)
    have hc2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ tr y₁ :=
      (rp3Hemi_transition_smooth x₁ x₂ y₁ hy1_tr).contMDiffAt (tr.open_source.mem_nhds hy1_tr)
    have hc3 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (chartAt E3 x₂) (tr y₁) :=
      contMDiffOn_chart.contMDiffAt ((chartAt E3 x₂).open_source.mem_nhds hy2_ch)
    have hcomp : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ((chartAt E3 x₂) ∘ tr ∘ (chartAt E3 x₁).symm) u :=
      hc3.comp u (hc2.comp u hc1)
    exact contMDiffAt_iff_contDiffAt.mp hcomp
  exact isManifold_of_contDiffOn (𝓡 3) ∞ RP3 (by
    rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
    simpa [Function.comp_id, Function.id_comp] using hdir x₁ x₂)

private theorem qRP3_smooth : ContMDiff (𝓡 3) (𝓡 3) ∞ qRP3 := by
  intro x
  let p := qRP3 x
  let x₀ := Classical.choose (qRP3_surjective p)
  have hx₀ : qRP3 x₀ = p := Classical.choose_spec (qRP3_surjective p)
  have hch : chartAt E3 p = rp3Chart x₀ := rfl
  have hp : p ∈ (chartAt E3 p).source := mem_chart_source E3 p
  rw [hch] at hp
  have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ((rp3HemiHomeo x).trans (rp3HemiHomeo x₀).symm) x := by
    have hxs : x ∈ ((rp3HemiHomeo x).trans (rp3HemiHomeo x₀).symm).source :=
      ⟨mem_s3Hemi_self x, hp.1⟩
    exact (rp3Hemi_transition_smooth x x₀ x hxs).contMDiffAt
      (((rp3HemiHomeo x).trans (rp3HemiHomeo x₀).symm).open_source.mem_nhds hxs)
  have h2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (chartAt E3 x₀) ((rp3HemiHomeo x₀).symm p) :=
    contMDiffOn_chart.contMDiffAt ((chartAt E3 x₀).open_source.mem_nhds hp.2)
  have h3 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (rp3Chart x₀ ∘ qRP3) x :=
    ContMDiffAt.comp (g := chartAt E3 x₀) (f := (rp3HemiHomeo x).trans (rp3HemiHomeo x₀).symm) x h2 h1
  have h4 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (rp3Chart x₀).symm (rp3Chart x₀ p) := by
    have hpt : rp3Chart x₀ p ∈ (chartAt E3 p).target :=
      (chartAt E3 p).map_source (mem_chart_source E3 p)
    simpa only [hch] using
      (contMDiffOn_chart_symm (x := p)).contMDiffAt ((chartAt E3 p).open_target.mem_nhds hpt)
  refine (h4.comp x h3).congr_of_eventuallyEq ?_
  have hsrc : IsOpen (rp3Chart x₀).source := (rp3Chart x₀).open_source
  filter_upwards [hsrc.preimage qRP3_continuous |>.mem_nhds hp] with z hz
  exact ((rp3Chart x₀).left_inv hz).symm

private theorem rp3Hemi_symm_smooth (x₀ : S3) {p : RP3} (hp : p ∈ (rp3HemiHomeo x₀).target) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (rp3HemiHomeo x₀).symm p := by
  let x₁ := Classical.choose (qRP3_surjective p)
  have hch : chartAt E3 p = rp3Chart x₁ := rfl
  have hps : p ∈ (rp3Chart x₁).source := mem_chart_source E3 p
  have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (rp3Chart x₁) p := by
    simpa only [hch] using contMDiffOn_chart.contMDiffAt ((chartAt E3 p).open_source.mem_nhds hps)
  have h2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (chartAt E3 x₁).symm (rp3Chart x₁ p) :=
    contMDiffOn_chart_symm.contMDiffAt
      ((chartAt E3 x₁).open_target.mem_nhds ((chartAt E3 x₁).map_source hps.2))
  let y := (rp3HemiHomeo x₁).symm p
  have hys : y ∈ ((rp3HemiHomeo x₁).trans (rp3HemiHomeo x₀).symm).source :=
    ⟨(rp3HemiHomeo x₁).map_target hps.1, by
      change qRP3 y ∈ (rp3HemiHomeo x₀).target
      have hry : qRP3 y = p := (rp3HemiHomeo x₁).right_inv hps.1
      rw [hry]; exact hp⟩
  have h3 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ((rp3HemiHomeo x₁).trans (rp3HemiHomeo x₀).symm) y :=
    (rp3Hemi_transition_smooth x₁ x₀ y hys).contMDiffAt
      (((rp3HemiHomeo x₁).trans (rp3HemiHomeo x₀).symm).open_source.mem_nhds hys)
  have h21 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ((chartAt E3 x₁).symm ∘ rp3Chart x₁) p := h2.comp p h1
  have h21y : ((chartAt E3 x₁).symm ∘ rp3Chart x₁) p = y := (chartAt E3 x₁).left_inv hps.2
  have h3' : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ((rp3HemiHomeo x₁).trans (rp3HemiHomeo x₀).symm)
      (((chartAt E3 x₁).symm ∘ rp3Chart x₁) p) := h21y.symm ▸ h3
  refine (h3'.comp p h21).congr_of_eventuallyEq ?_
  filter_upwards [(rp3Chart x₁).open_source.mem_nhds hps] with q hq
  change (rp3HemiHomeo x₀).symm q = (rp3HemiHomeo x₀).symm (qRP3 ((chartAt E3 x₁).symm
    (chartAt E3 x₁ ((rp3HemiHomeo x₁).symm q))))
  have hq1 : (chartAt E3 x₁).symm (chartAt E3 x₁ ((rp3HemiHomeo x₁).symm q)) =
      (rp3HemiHomeo x₁).symm q := (chartAt E3 x₁).left_inv hq.2
  have hq2 : qRP3 ((rp3HemiHomeo x₁).symm q) = q := (rp3HemiHomeo x₁).right_inv hq.1
  rw [hq1, hq2]

private def rp3LeftFun (u : S3) : RP3 → RP3 :=
  Quotient.lift (fun x => qRP3 (s3Mul u x)) <| by
    rintro x y (rfl | rfl)
    · rfl
    · refine Quotient.sound (Or.inr ?_)
      ext; simp [s3Mul, s3Neg, qMul_neg_right]

private theorem rp3LeftFun_smooth (u : S3) : ContMDiff (𝓡 3) (𝓡 3) ∞ (rp3LeftFun u) := by
  intro p
  obtain ⟨x₀, rfl⟩ := qRP3_surjective p
  have hp : qRP3 x₀ ∈ (rp3HemiHomeo x₀).target := ⟨x₀, mem_s3Hemi_self x₀, rfl⟩
  have h1 := rp3Hemi_symm_smooth x₀ hp
  have h2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (qRP3 ∘ s3Mul u) ((rp3HemiHomeo x₀).symm (qRP3 x₀)) :=
    (qRP3_smooth.comp (s3Left_smooth u)).contMDiffAt
  refine (h2.comp (qRP3 x₀) h1).congr_of_eventuallyEq ?_
  filter_upwards [(rp3HemiHomeo x₀).open_target.mem_nhds hp] with q hq
  change rp3LeftFun u q = qRP3 (s3Mul u ((rp3HemiHomeo x₀).symm q))
  have hqr : qRP3 ((rp3HemiHomeo x₀).symm q) = q := (rp3HemiHomeo x₀).right_inv hq
  conv_lhs => rw [← hqr]
  rfl

private noncomputable def rp3Left (u : S3) : SmoothAut 3 RP3 where
  toFun := rp3LeftFun u
  invFun := rp3LeftFun (s3Conj u)
  left_inv := Quotient.ind fun x => Quotient.sound <| Or.inl <|
    Subtype.ext (qConj_mul_self u.1 x.1 (s3_norm u))
  right_inv := Quotient.ind fun x => Quotient.sound <| Or.inl <|
    Subtype.ext (qMul_conj_self u.1 x.1 (s3_norm u))
  contMDiff_toFun := rp3LeftFun_smooth u
  contMDiff_invFun := rp3LeftFun_smooth (s3Conj u)

private theorem rp3Left_mk (u x : S3) : rp3Left u (qRP3 x) = qRP3 (s3Mul u x) := rfl

private theorem rp3Left_mul (u v : S3) : rp3Left (s3Mul u v) = rp3Left u * rp3Left v :=
  Diffeomorph.ext <| Quotient.ind fun x => Quotient.sound <| Or.inl <|
    Subtype.ext (qMul_assoc u.1 v.1 x.1)

private theorem rp3Left_neg (u : S3) : rp3Left (s3Neg u) = rp3Left u :=
  Diffeomorph.ext <| Quotient.ind fun x => Quotient.sound <| Or.inr <|
    Subtype.ext (qMul_neg_left u.1 x.1)

private theorem rp3Left_q1 : rp3Left q1 = 1 :=
  Diffeomorph.ext <| Quotient.ind fun x => Quotient.sound <| Or.inl <|
    Subtype.ext (qMul_q1 x.1)

private noncomputable def alphaAut : SmoothAut 3 RP3 := rp3Left qi
private noncomputable def betaAut : SmoothAut 3 RP3 := rp3Left qj
private noncomputable def gammaAut : SmoothAut 3 RP3 := rp3Left qk

private theorem alpha_sq : alphaAut * alphaAut = 1 := by
  dsimp only [alphaAut]; rw [← rp3Left_mul]
  have h : s3Mul qi qi = s3Neg q1 := Subtype.ext qi_sq
  rw [h, rp3Left_neg, rp3Left_q1]

private theorem beta_sq : betaAut * betaAut = 1 := by
  dsimp only [betaAut]; rw [← rp3Left_mul]
  have h : s3Mul qj qj = s3Neg q1 := Subtype.ext qj_sq
  rw [h, rp3Left_neg, rp3Left_q1]

private theorem alpha_mul_beta : alphaAut * betaAut = gammaAut := by
  dsimp only [alphaAut, betaAut, gammaAut]; rw [← rp3Left_mul]
  exact congrArg rp3Left (Subtype.ext qi_mul_qj)

private theorem alpha_comm_beta : alphaAut * betaAut = betaAut * alphaAut := by
  dsimp only [alphaAut, betaAut]; rw [← rp3Left_mul, ← rp3Left_mul]
  have h1 : s3Mul qi qj = qk := Subtype.ext qi_mul_qj
  have h2 : s3Mul qj qi = s3Neg qk := Subtype.ext qj_mul_qi
  rw [h1, h2, rp3Left_neg]

private theorem rp3Left_homotopic_one (u : S3) (hu0 : u.1 0 = 0) :
    Nonempty (ContinuousMap.Homotopy (smoothAutToCMap (rp3Left u))
      (smoothAutToCMap (1 : SmoothAut 3 RP3))) := by
  let arc : I → S3 := fun t =>
    let θ : ℝ := Real.pi / 2 * (1 - (t : ℝ))
    ⟨Real.cos θ • q1.1 + Real.sin θ • u.1, mem_sphere_zero_iff_norm.mpr <| by
      have hsq : ‖Real.cos θ • q1.1 + Real.sin θ • u.1‖ ^ 2 = 1 := by
        have husq : u.1 1 ^ 2 + u.1 2 ^ 2 + u.1 3 ^ 2 = 1 := by
          have := e4_norm_sq u.1; rw [s3_norm u, hu0] at this; linarith
        rw [e4_norm_sq]
        have hc0 : (Real.cos θ • q1.1 + Real.sin θ • u.1) 0 = Real.cos θ := by
          simp [q1, mkE4, hu0]
        have hc1 : (Real.cos θ • q1.1 + Real.sin θ • u.1) 1 = Real.sin θ * u.1 1 := by
          simp [q1, mkE4]
        have hc2 : (Real.cos θ • q1.1 + Real.sin θ • u.1) 2 = Real.sin θ * u.1 2 := by
          simp [q1, mkE4]
        have hc3 : (Real.cos θ • q1.1 + Real.sin θ • u.1) 3 = Real.sin θ * u.1 3 := by
          simp [q1, mkE4]
        rw [hc0, hc1, hc2, hc3]
        calc Real.cos θ ^ 2 + (Real.sin θ * u.1 1) ^ 2 + (Real.sin θ * u.1 2) ^ 2 +
              (Real.sin θ * u.1 3) ^ 2
            = Real.cos θ ^ 2 + Real.sin θ ^ 2 * (u.1 1 ^ 2 + u.1 2 ^ 2 + u.1 3 ^ 2) := by ring
          _ = Real.cos θ ^ 2 + Real.sin θ ^ 2 := by rw [husq, mul_one]
          _ = 1 := Real.cos_sq_add_sin_sq θ
      nlinarith [norm_nonneg (Real.cos θ • q1.1 + Real.sin θ • u.1)]⟩
  have harc : Continuous arc := by
    have hθ : Continuous (fun t : I => Real.pi / 2 * (1 - (t : ℝ))) :=
      continuous_const.mul (continuous_const.sub continuous_subtype_val)
    exact (((Real.continuous_cos.comp hθ).smul continuous_const).add
      ((Real.continuous_sin.comp hθ).smul continuous_const)).subtype_mk _
  have hup : Continuous (fun p : I × S3 => qRP3 (s3Mul (arc p.1) p.2)) := by
    have hbil : Continuous (fun ab : E4 × E4 => qMul ab.1 ab.2) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (continuous_pi fun i => ?_)
      have ha : ∀ j : Fin 4, Continuous (fun ab : E4 × E4 => ab.1.ofLp j) :=
        fun j => (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
      have hb : ∀ j : Fin 4, Continuous (fun ab : E4 × E4 => ab.2.ofLp j) :=
        fun j => (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
      fin_cases i <;> dsimp only [qMul, mkE4, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
    exact qRP3_continuous.comp <| (hbil.comp
      ((continuous_subtype_val.comp (harc.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hqprod : Topology.IsQuotientMap (Prod.map (id : I → I) qRP3) :=
    (IsOpenQuotientMap.prodMap IsOpenQuotientMap.id
      (IsOpenQuotientMap.mk qRP3_surjective qRP3_continuous qRP3_isOpenMap)).isQuotientMap
  let Hfun : I × RP3 → RP3 := fun p => rp3Left (arc p.1) p.2
  have hHcont : Continuous Hfun := hqprod.continuous_iff.mpr hup
  refine ⟨{ toContinuousMap := ⟨Hfun, hHcont⟩
            map_zero_left := fun y => by
              change rp3Left (arc 0) y = rp3Left u y
              congr 2; ext i
              simp [arc, Real.cos_pi_div_two, Real.sin_pi_div_two]
            map_one_left := fun y => by
              change rp3Left (arc 1) y = (1 : SmoothAut 3 RP3) y
              have ha1 : arc 1 = q1 := by ext i; simp [arc]
              rw [ha1, rp3Left_q1] }⟩

private noncomputable def parityPow (ψ : SmoothAut 3 RP3) (m : ℤ) : SmoothAut 3 RP3 :=
  if m % 2 = 0 then 1 else ψ

private theorem parityPow_add {ψ : SmoothAut 3 RP3} (hsq : ψ * ψ = 1) (m₁ m₂ : ℤ) :
    parityPow ψ (m₁ + m₂) = parityPow ψ m₁ * parityPow ψ m₂ := by
  have hm1 : m₁ % 2 = 0 ∨ m₁ % 2 = 1 := Int.emod_two_eq_zero_or_one m₁
  have hm2 : m₂ % 2 = 0 ∨ m₂ % 2 = 1 := Int.emod_two_eq_zero_or_one m₂
  have hadd : (m₁ + m₂) % 2 = (m₁ % 2 + m₂ % 2) % 2 := Int.add_emod m₁ m₂ 2
  rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2 <;>
    simp [parityPow, hadd, h1, h2, hsq]

private noncomputable def kleinAct (mn : ℤ × ℤ) : SmoothAut 3 RP3 :=
  parityPow alphaAut mn.1 * parityPow betaAut mn.2

private theorem kleinAct_zero : kleinAct (0, 0) = 1 := by simp [kleinAct, parityPow]

private theorem kleinAct_add (a b : ℤ × ℤ) :
    kleinAct (a + b) = kleinAct a * kleinAct b := by
  have hcomm : ∀ m n : ℤ,
      parityPow betaAut n * parityPow alphaAut m =
      parityPow alphaAut m * parityPow betaAut n := by
    intro m n
    by_cases hm : m % 2 = 0 <;> by_cases hn : n % 2 = 0 <;>
      simp [parityPow, hm, hn, alpha_comm_beta]
  simp only [kleinAct, Prod.fst_add, Prod.snd_add, parityPow_add alpha_sq,
    parityPow_add beta_sq]
  calc parityPow alphaAut a.1 * parityPow alphaAut b.1 *
        (parityPow betaAut a.2 * parityPow betaAut b.2)
      = parityPow alphaAut a.1 * (parityPow alphaAut b.1 * parityPow betaAut a.2) *
          parityPow betaAut b.2 := by group
    _ = parityPow alphaAut a.1 * (parityPow betaAut a.2 * parityPow alphaAut b.1) *
          parityPow betaAut b.2 := by rw [hcomm]
    _ = parityPow alphaAut a.1 * parityPow betaAut a.2 *
          (parityPow alphaAut b.1 * parityPow betaAut b.2) := by group

private noncomputable def phi1 : FundamentalGroup Torus2 torusBase →* SmoothAut 3 RP3 where
  toFun g := kleinAct (torusWind g)
  map_one' := by rw [torusWind_one, kleinAct_zero]
  map_mul' g h := by rw [torusWind_mul, kleinAct_add]

private noncomputable def phi2 : FundamentalGroup Torus2 torusBase →* SmoothAut 3 RP3 where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := (mul_one 1).symm

private theorem phi1_phi2_sameInduced : HaveSameInducedActions phi1 phi2 := by
  intro g
  suffices h : Nonempty (ContinuousMap.Homotopy (smoothAutToCMap (phi1 g))
      (smoothAutToCMap (1 : SmoothAut 3 RP3))) by
    exact sameInduced_of_homotopy (Classical.choice h)
  change Nonempty (ContinuousMap.Homotopy
    (smoothAutToCMap (parityPow alphaAut (torusWind g).1 * parityPow betaAut (torusWind g).2))
    (smoothAutToCMap (1 : SmoothAut 3 RP3)))
  by_cases h1 : (torusWind g).1 % 2 = 0 <;> by_cases h2 : (torusWind g).2 % 2 = 0
  · simp only [parityPow, h1, h2, ↓reduceIte, mul_one]
    exact ⟨ContinuousMap.Homotopy.refl _⟩
  · simp only [parityPow, h1, h2, ↓reduceIte, one_mul]
    exact rp3Left_homotopic_one qj rfl
  · simp only [parityPow, h1, h2, ↓reduceIte, mul_one]
    exact rp3Left_homotopic_one qi rfl
  · simp only [parityPow, h1, h2, ↓reduceIte, alpha_mul_beta]
    exact rp3Left_homotopic_one qk rfl

/-! ### Section 4: Section obstruction on `E_{φ₁}` and refutation of Statement 2 -/

private theorem no_continuous_section
    (s : C(Torus2, FlatBundle torusUC phi1))
    (hs : ∀ b, flatBundleProj torusUC phi1 (s b) = b) : False := by
  let qB : (ℝ × ℝ) × RP3 → FlatBundle torusUC phi1 := Quotient.mk (flatBundleSetoid torusUC phi1)
  have hex : ∀ z : ℝ × ℝ, ∃ y : RP3, s (torusProj z) = qB (z, y) := by
    intro z
    obtain ⟨⟨z', y'⟩, hz'⟩ := Quotient.exists_rep (s (torusProj z))
    have hp : torusProj z' = torusProj z := by
      have := hs (torusProj z); rw [← hz'] at this; exact this
    obtain ⟨⟨m, n⟩, hmn⟩ := (torusProj_eq_iff z' z).mp hp
    let g := torusGen1 ^ m * torusGen2 ^ n
    refine ⟨phi1 g y', hz'.symm.trans (Quotient.sound ⟨g, Prod.ext ?_ ?_⟩)⟩
    · change z' = (z.1 + (torusWind g).1, z.2 + (torusWind g).2)
      rw [torusWind_zpow_gen]; exact hmn
    · exact ((phi1 g).left_inv y').symm
  have huniq : ∀ (z : ℝ × ℝ) (y₁ y₂ : RP3), qB (z, y₁) = qB (z, y₂) → y₁ = y₂ := by
    intro z y₁ y₂ h
    obtain ⟨g, hg⟩ := Quotient.exact h
    have h1 : z.1 = z.1 + (torusWind g).1 := congrArg (fun p : (ℝ × ℝ) × RP3 => p.1.1) hg
    have h2 : z.2 = z.2 + (torusWind g).2 := congrArg (fun p : (ℝ × ℝ) × RP3 => p.1.2) hg
    have hm : (torusWind g).1 = 0 := by exact_mod_cast (by linarith : ((torusWind g).1 : ℝ) = 0)
    have hn : (torusWind g).2 = 0 := by exact_mod_cast (by linarith : ((torusWind g).2 : ℝ) = 0)
    have hwg : torusWind g = (0, 0) := Prod.ext hm hn
    have hpg : phi1 g = 1 := by change kleinAct (torusWind g) = 1; rw [hwg, kleinAct_zero]
    have hy : y₁ = (phi1 g)⁻¹ y₂ := congrArg Prod.snd hg
    rw [hpg, inv_one] at hy; exact hy
  let secF : ℝ × ℝ → RP3 := fun z => Classical.choose (hex z)
  have hsecF : ∀ z, s (torusProj z) = qB (z, secF z) := fun z => Classical.choose_spec (hex z)
  have hsecF_cont : Continuous secF := by
    classical
    rw [continuous_iff_continuousAt]
    intro z₀
    let W := r2Box z₀
    let V := torusProj '' W
    have hVopen : IsOpen V := torusProj_isOpenMap W (r2Box_isOpen z₀)
    let Uraw : Set ((ℝ × ℝ) × RP3) := {p | torusProj p.1 ∈ V}
    let Ubun : Set (FlatBundle torusUC phi1) := {e | flatBundleProj torusUC phi1 e ∈ V}
    have hUbun_open : IsOpen Ubun :=
      isOpen_coinduced.mpr (hVopen.preimage (torusProj_continuous.comp continuous_fst))
    have hmn_ex : ∀ z : ℝ × ℝ, torusProj z ∈ V →
        ∃ mn : ℤ × ℤ, (z.1 - (mn.1 : ℝ), z.2 - (mn.2 : ℝ)) ∈ W := by
      rintro z ⟨w, hw, hzw⟩
      obtain ⟨⟨m, n⟩, hmn⟩ := (torusProj_eq_iff z w).mp hzw.symm
      refine ⟨(m, n), ?_⟩
      have heq : (z.1 - (m : ℝ), z.2 - (n : ℝ)) = w := by
        ext
        · have := congrArg Prod.fst hmn; dsimp at this ⊢; linarith
        · have := congrArg Prod.snd hmn; dsimp at this ⊢; linarith
      rwa [heq]
    have hmn_uniq : ∀ (z : ℝ × ℝ) (a b : ℤ × ℤ),
        (z.1 - (a.1 : ℝ), z.2 - (a.2 : ℝ)) ∈ W →
        (z.1 - (b.1 : ℝ), z.2 - (b.2 : ℝ)) ∈ W → a = b := by
      intro z a b ha hb
      have h1 : a.1 - b.1 = 0 := int_eq_zero_of_abs_lt_one <| by
        rw [abs_lt]; push_cast
        constructor <;> linarith [(abs_lt.mp ha.1).1, (abs_lt.mp ha.1).2,
          (abs_lt.mp hb.1).1, (abs_lt.mp hb.1).2]
      have h2 : a.2 - b.2 = 0 := int_eq_zero_of_abs_lt_one <| by
        rw [abs_lt]; push_cast
        constructor <;> linarith [(abs_lt.mp ha.2).1, (abs_lt.mp ha.2).2,
          (abs_lt.mp hb.2).1, (abs_lt.mp hb.2).2]
      exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
    let rawTriv : (ℝ × ℝ) × RP3 → RP3 := fun p =>
      if hp : torusProj p.1 ∈ V then
        kleinAct (Classical.choose (hmn_ex p.1 hp)) p.2
      else qRP3 q1
    have hraw_inv : ∀ p q : (ℝ × ℝ) × RP3, (flatBundleSetoid torusUC phi1).r p q →
        rawTriv p = rawTriv q := by
      rintro p q ⟨g, rfl⟩
      have hpr : torusProj (torusUC.deck q.1 g) = torusProj q.1 := torusUC.proj_deck q.1 g
      by_cases hq : torusProj q.1 ∈ V
      · have hp : torusProj (torusUC.deck q.1 g) ∈ V := hpr.symm ▸ hq
        simp only [rawTriv, hp, hq, ↓reduceDIte]
        let mn := Classical.choose (hmn_ex q.1 hq)
        have hmn := Classical.choose_spec (hmn_ex q.1 hq)
        have hsum : Classical.choose (hmn_ex (torusUC.deck q.1 g) hp) = mn + torusWind g := by
          refine hmn_uniq (torusUC.deck q.1 g) _ _
            (Classical.choose_spec (hmn_ex (torusUC.deck q.1 g) hp)) ?_
          convert hmn using 1
          simp only [torusUC, Prod.fst_add, Prod.snd_add, Int.cast_add]; ext <;> dsimp <;> ring
        rw [hsum, kleinAct_add]
        have hrinv : (kleinAct (torusWind g)) ((kleinAct (torusWind g))⁻¹ q.2) = q.2 :=
          (kleinAct (torusWind g)).right_inv q.2
        exact congrArg (kleinAct mn) hrinv
      · have hp : torusProj (torusUC.deck q.1 g) ∉ V := fun h => hq (hpr ▸ h)
        simp [rawTriv, hp, hq]
    let bunTriv : FlatBundle torusUC phi1 → RP3 := Quotient.lift rawTriv hraw_inv
    have hbun_cont : ContinuousOn bunTriv Ubun := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hqres : Topology.IsQuotientMap
          (fun p : Uraw => (⟨qB p.1, p.2⟩ : Ubun)) :=
        isQuotientMap_quot_mk.restrictPreimage_isOpen hUbun_open
      refine hqres.continuous_iff.mpr ?_
      rw [continuous_iff_continuousAt]
      rintro ⟨⟨z, y⟩, hz⟩
      let mn := Classical.choose (hmn_ex z hz)
      have hmn : (z.1 - mn.1, z.2 - mn.2) ∈ W := Classical.choose_spec (hmn_ex z hz)
      let Wshift : Set (ℝ × ℝ) := {w | (w.1 - mn.1, w.2 - mn.2) ∈ W}
      have hWs_open : IsOpen Wshift := (r2Box_isOpen z₀).preimage
        ((continuous_fst.sub continuous_const).prodMk (continuous_snd.sub continuous_const))
      have hsub_open : IsOpen {p : Uraw | p.1.1 ∈ Wshift} :=
        hWs_open.preimage (continuous_fst.comp continuous_subtype_val)
      have hc : ContinuousAt (fun p : Uraw => kleinAct mn p.1.2) ⟨(z, y), hz⟩ :=
        (kleinAct mn).continuous.continuousAt.comp
          (continuous_snd.comp continuous_subtype_val).continuousAt
      refine hc.congr_of_eventuallyEq ?_
      filter_upwards [hsub_open.mem_nhds hmn] with ⟨⟨w, y'⟩, hw⟩ hws
      change (if h : torusProj w ∈ V then kleinAct (Classical.choose (hmn_ex w h)) y'
        else qRP3 q1) = kleinAct mn y'
      have hw' : torusProj w ∈ V := hw
      rw [dif_pos hw', hmn_uniq w _ mn (Classical.choose_spec (hmn_ex w hw')) hws]
    have hz₀V : flatBundleProj torusUC phi1 (s (torusProj z₀)) ∈ V := by
      rw [hs]; exact ⟨z₀, mem_r2Box_self z₀, rfl⟩
    have hcomp : ContinuousAt (bunTriv ∘ (s ∘ torusProj)) z₀ :=
      ContinuousAt.comp (hbun_cont.continuousAt (hUbun_open.mem_nhds hz₀V))
        (s.continuous.comp torusProj_continuous).continuousAt
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [(r2Box_isOpen z₀).mem_nhds (mem_r2Box_self z₀)] with z hz
    symm
    change bunTriv (s (torusProj z)) = secF z
    rw [hsecF z]
    have hzV : torusProj z ∈ V := ⟨z, hz, rfl⟩
    change rawTriv (z, secF z) = secF z
    simp only [rawTriv, hzV, ↓reduceDIte]
    have h0 : Classical.choose (hmn_ex z hzV) = (0, 0) :=
      hmn_uniq z _ (0, 0) (Classical.choose_spec (hmn_ex z hzV)) (by simpa using hz)
    rw [h0, kleinAct_zero]; rfl
  have hsecF1 : ∀ x y : ℝ, secF (x + 1, y) = alphaAut (secF (x, y)) := by
    intro x y
    have hproj : torusProj (x + 1, y) = torusProj (x, y) :=
      Prod.ext (by have := s1_coe_add_int x 1; push_cast at this; exact this) rfl
    have hrel : qB ((x + 1, y), secF (x + 1, y)) = qB ((x + 1, y), (phi1 torusGen1)⁻¹ (secF (x, y))) := by
      rw [← hsecF (x + 1, y), hproj, hsecF (x, y)]
      symm
      refine Quotient.sound ⟨torusGen1, Prod.ext ?_ rfl⟩
      simp [torusUC, torusWind_gen1]
    have hpg : phi1 torusGen1 = alphaAut := by
      change kleinAct (torusWind torusGen1) = alphaAut
      simp [torusWind_gen1, kleinAct, parityPow]
    have hinv : alphaAut⁻¹ = alphaAut := inv_eq_of_mul_eq_one_right alpha_sq
    exact (huniq (x + 1, y) _ _ hrel).trans (by rw [hpg, hinv])
  have hsecF2 : ∀ x y : ℝ, secF (x, y + 1) = betaAut (secF (x, y)) := by
    intro x y
    have hproj : torusProj (x, y + 1) = torusProj (x, y) :=
      Prod.ext rfl (by have := s1_coe_add_int y 1; push_cast at this; exact this)
    have hrel : qB ((x, y + 1), secF (x, y + 1)) = qB ((x, y + 1), (phi1 torusGen2)⁻¹ (secF (x, y))) := by
      rw [← hsecF (x, y + 1), hproj, hsecF (x, y)]
      symm
      refine Quotient.sound ⟨torusGen2, Prod.ext ?_ rfl⟩
      simp [torusUC, torusWind_gen2]
    have hpg : phi1 torusGen2 = betaAut := by
      change kleinAct (torusWind torusGen2) = betaAut
      simp [torusWind_gen2, kleinAct, parityPow]
    have hinv : betaAut⁻¹ = betaAut := inv_eq_of_mul_eq_one_right beta_sq
    exact (huniq (x, y + 1) _ _ hrel).trans (by rw [hpg, hinv])
  obtain ⟨x0, hx0⟩ := qRP3_surjective (secF (0, 0))
  obtain ⟨secFt, ⟨_, hsecFt_lift⟩, _⟩ :=
    rp3_isCovering.existsUnique_continuousMap_lifts ⟨secF, hsecF_cont⟩ (0, 0) x0 hx0
  have hlift : ∀ z : ℝ × ℝ, qRP3 (secFt z) = secF z := congrFun hsecFt_lift
  have hconst_sign : ∀ (sh : ℝ × ℝ) (u : S3),
      (∀ z : ℝ × ℝ, secF (z + sh) = rp3Left u (secF z)) →
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ z : ℝ × ℝ, (secFt (z + sh)).1 = ε • qMul u.1 (secFt z).1 := by
    intro sh u heq
    have hpt : ∀ z : ℝ × ℝ,
        (secFt (z + sh)).1 = qMul u.1 (secFt z).1 ∨ (secFt (z + sh)).1 = -qMul u.1 (secFt z).1 := by
      intro z
      have hq : qRP3 (secFt (z + sh)) = qRP3 (s3Mul u (secFt z)) := by
        rw [hlift, heq, ← hlift, rp3Left_mk]
      rcases (qRP3_eq_iff _ _).mp hq with h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (congrArg Subtype.val h)
    let A : Set (ℝ × ℝ) := {z | (secFt (z + sh)).1 = qMul u.1 (secFt z).1}
    let B : Set (ℝ × ℝ) := {z | (secFt (z + sh)).1 = -qMul u.1 (secFt z).1}
    have hcL : Continuous (fun z : ℝ × ℝ => (secFt (z + sh)).1) :=
      continuous_subtype_val.comp (secFt.continuous.comp (continuous_id.add continuous_const))
    have hcR : Continuous (fun z : ℝ × ℝ => qMul u.1 (secFt z).1) :=
      (qLeftCLM u.1).continuous.comp (continuous_subtype_val.comp secFt.continuous)
    have hA : IsClosed A := isClosed_eq hcL hcR
    have hB : IsClosed B := isClosed_eq hcL hcR.neg
    have huniv : Set.univ ⊆ A ∪ B := fun z _ => hpt z
    have hdisj : Disjoint A B := Set.disjoint_left.mpr fun z hza hzb => by
      have hzero : qMul u.1 (secFt z).1 = 0 := by
        ext i
        have heq : (qMul u.1 (secFt z).1) i = -((qMul u.1 (secFt z).1) i) := by
          have := congrArg (fun v : E4 => v i) (hza.symm.trans hzb)
          rwa [PiLp.neg_apply] at this
        change (qMul u.1 (secFt z).1) i = 0
        linarith
      have hn : ‖qMul u.1 (secFt z).1‖ = 1 := by rw [qMul_norm, s3_norm, s3_norm, one_mul]
      rw [hzero, norm_zero] at hn; norm_num at hn
    have hAc : Aᶜ = B := Set.Subset.antisymm
      (fun z hz => (hpt z).resolve_left hz)
      (fun z hzb hza => Set.disjoint_left.mp hdisj hza hzb)
    have hAo : IsOpen A := isClosed_compl_iff.mp (by rw [hAc]; exact hB)
    have hclop : IsClopen A := ⟨hA, hAo⟩
    rcases isClopen_iff.mp hclop with hA0 | hA1
    · refine ⟨-1, Or.inr rfl, fun z => ?_⟩
      have hna : z ∉ A := by rw [hA0]; exact Set.notMem_empty z
      rw [neg_one_smul]; exact (hpt z).resolve_left hna
    · refine ⟨1, Or.inl rfl, fun z => ?_⟩
      have hza : z ∈ A := hA1 ▸ Set.mem_univ z
      simpa [A] using hza
  obtain ⟨ε₁, hε₁, h1⟩ := hconst_sign (1, 0) qi (fun z => by change secF (z.1 + 1, z.2 + 0) = rp3Left qi (secF (z.1, z.2)); rw [add_zero]; exact hsecF1 z.1 z.2)
  obtain ⟨ε₂, hε₂, h2⟩ := hconst_sign (0, 1) qj (fun z => by change secF (z.1 + 0, z.2 + 1) = rp3Left qj (secF (z.1, z.2)); rw [add_zero]; exact hsecF2 z.1 z.2)
  have h11a : (secFt (1, 1)).1 = (ε₁ * ε₂) • qMul qk.1 (secFt (0, 0)).1 := by
    have ha := h1 (0, 1)
    have hb := h2 (0, 0)
    simp only [Prod.mk_add_mk, zero_add, add_zero] at ha hb
    rw [ha, hb]
    have hsm : qMul qi.1 (ε₂ • qMul qj.1 (secFt (0, 0)).1) =
        ε₂ • qMul qi.1 (qMul qj.1 (secFt (0, 0)).1) := (qLeftCLM qi.1).map_smul ε₂ _
    rw [hsm, smul_smul, ← qMul_assoc, qi_mul_qj]
  have h11b : (secFt (1, 1)).1 = -(ε₁ * ε₂) • qMul qk.1 (secFt (0, 0)).1 := by
    have ha := h2 (1, 0)
    have hb := h1 (0, 0)
    simp only [Prod.mk_add_mk, zero_add, add_zero] at ha hb
    rw [ha, hb]
    have hsm : qMul qj.1 (ε₁ • qMul qi.1 (secFt (0, 0)).1) =
        ε₁ • qMul qj.1 (qMul qi.1 (secFt (0, 0)).1) := (qLeftCLM qj.1).map_smul ε₁ _
    rw [hsm, smul_smul, mul_comm ε₂ ε₁, ← qMul_assoc, qj_mul_qi, qMul_neg_left, smul_neg,
      neg_smul]
  have hε_ne : ε₁ * ε₂ ≠ 0 :=
    mul_ne_zero (by rcases hε₁ with rfl | rfl <;> norm_num)
      (by rcases hε₂ with rfl | rfl <;> norm_num)
  have hzero : qMul qk.1 (secFt (0, 0)).1 = 0 := by
    have h2s : ((2 : ℝ) * (ε₁ * ε₂)) • qMul qk.1 (secFt (0, 0)).1 = 0 := by
      have heq : (ε₁ * ε₂) • qMul qk.1 (secFt (0, 0)).1 =
          -(ε₁ * ε₂) • qMul qk.1 (secFt (0, 0)).1 := h11a.symm.trans h11b
      calc ((2 : ℝ) * (ε₁ * ε₂)) • qMul qk.1 (secFt (0, 0)).1
          = (ε₁ * ε₂) • qMul qk.1 (secFt (0, 0)).1 +
              (ε₁ * ε₂) • qMul qk.1 (secFt (0, 0)).1 := by rw [two_mul, add_smul]
        _ = (ε₁ * ε₂) • qMul qk.1 (secFt (0, 0)).1 +
              (-(ε₁ * ε₂) • qMul qk.1 (secFt (0, 0)).1) := by conv_rhs => rw [← heq]
        _ = 0 := by rw [neg_smul, add_neg_cancel]
    exact (smul_eq_zero.mp h2s).resolve_left (mul_ne_zero two_ne_zero hε_ne)
  have hn : ‖qMul qk.1 (secFt (0, 0)).1‖ = 1 := by rw [qMul_norm, s3_norm, s3_norm, one_mul]
  rw [hzero, norm_zero] at hn; norm_num at hn

private theorem not_areEquivalent_phi1_phi2 : ¬ AreEquivalentActions torusUC phi1 phi2 := by
  rintro ⟨_, g, _, hg, _, _⟩
  let qB2 : (ℝ × ℝ) × RP3 → FlatBundle torusUC phi2 := Quotient.mk (flatBundleSetoid torusUC phi2)
  have htriv_open : Topology.IsQuotientMap torusProj :=
    (IsOpenQuotientMap.mk torusProj_surjective torusProj_continuous torusProj_isOpenMap).isQuotientMap
  have hs2_ex : ∃ s2 : Torus2 → FlatBundle torusUC phi2,
      ∀ z : ℝ × ℝ, s2 (torusProj z) = qB2 (z, qRP3 q1) := by
    refine ⟨fun b => qB2 (Classical.choose (torusProj_surjective b), qRP3 q1), fun z => ?_⟩
    let w := Classical.choose (torusProj_surjective (torusProj z))
    have hw : torusProj w = torusProj z := Classical.choose_spec (torusProj_surjective (torusProj z))
    obtain ⟨⟨m, n⟩, hmn⟩ := (torusProj_eq_iff w z).mp hw
    refine Quotient.sound ⟨torusGen1 ^ m * torusGen2 ^ n, Prod.ext ?_ rfl⟩
    change w = (z.1 + (torusWind (torusGen1 ^ m * torusGen2 ^ n)).1,
      z.2 + (torusWind (torusGen1 ^ m * torusGen2 ^ n)).2)
    rw [torusWind_zpow_gen]; exact hmn
  obtain ⟨s2, hs2⟩ := hs2_ex
  have hs2_cont : Continuous s2 := htriv_open.continuous_iff.mpr <| by
    have : s2 ∘ torusProj = fun z : ℝ × ℝ => qB2 (z, qRP3 q1) := funext hs2
    rw [this]
    exact continuous_quot_mk.comp (continuous_id.prodMk continuous_const)
  have hs2_proj : ∀ b : Torus2, flatBundleProj torusUC phi2 (s2 b) = b := fun b => by
    obtain ⟨z, rfl⟩ := torusProj_surjective b
    rw [hs2]; rfl
  exact no_continuous_section (g.comp ⟨s2, hs2_cont⟩) fun b => (hg (s2 b)).trans (hs2_proj b)

private theorem not_secondStatement : ¬ SecondStatement := fun h =>
  not_areEquivalent_phi1_phi2
    (h 2 3 Torus2 RP3 torusBase torusUC phi1 phi2 phi1_phi2_sameInduced)

theorem not_main : ¬ (FirstStatement ∧ SecondStatement) := fun h =>
  not_secondStatement h.2

end Mathoverflow287708

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287708.main) :=
  Mathoverflow287708.not_main
