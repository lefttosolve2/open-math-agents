import OMAStatements.S_mo_333984
import Mathlib.Geometry.Manifold.Instances.Sphere

open scoped Manifold ContDiff

namespace OMA.P_mo_333984

noncomputable section

private instance : TopologicalSpace ℤˣ := ⊥

private instance : DiscreteTopology ℤˣ := ⟨rfl⟩

private def unitsChart (g : ℤˣ) : OpenPartialHomeomorph ℤˣ (EuclideanSpace ℝ (Fin 0)) where
  toFun _ := 0
  invFun _ := g
  source := {g}
  target := Set.univ
  map_source' _ _ := trivial
  map_target' _ _ := rfl
  left_inv' _ hx := hx.symm
  right_inv' _ _ := Subsingleton.elim _ _
  open_source := isOpen_discrete _
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_const
  continuousOn_invFun := continuousOn_const

private instance : ChartedSpace (EuclideanSpace ℝ (Fin 0)) ℤˣ where
  atlas := Set.range unitsChart
  chartAt g := unitsChart g
  mem_chart_source _ := rfl
  chart_mem_atlas g := ⟨g, rfl⟩

private instance : IsManifold (𝓡 0) ∞ ℤˣ where
  compatible {e e'} he he' := by
    rcases he with ⟨g, rfl⟩
    rcases he' with ⟨h, rfl⟩
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    refine ⟨?_, ?_⟩
    · exact (contDiffOn_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).congr
        fun _ _ => Subsingleton.elim _ _
    · exact (contDiffOn_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).congr
        fun _ _ => Subsingleton.elim _ _

private lemma contMDiff_to_units {M H : Type*} [TopologicalSpace M] [TopologicalSpace H]
    [ChartedSpace H M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : ModelWithCorners ℝ E H} {f : M → ℤˣ} (hf : Continuous f) :
    ContMDiff I (𝓡 0) ∞ f := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨hf.continuousAt, ?_⟩
  exact (contDiffWithinAt_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).congr
    (fun _ _ => Subsingleton.elim _ _) (Subsingleton.elim _ _)

private instance : LieGroup (𝓡 0) ∞ ℤˣ where
  contMDiff_mul := contMDiff_to_units continuous_of_discreteTopology
  contMDiff_inv := contMDiff_to_units continuous_of_discreteTopology

private def boolCircleChart (b : Bool)
    (e : OpenPartialHomeomorph Circle (EuclideanSpace ℝ (Fin 1))) :
    OpenPartialHomeomorph (Bool × Circle) (EuclideanSpace ℝ (Fin 1)) where
  toFun p := e p.2
  invFun y := (b, e.symm y)
  source := {b} ×ˢ e.source
  target := e.target
  map_source' _ hp := e.map_source hp.2
  map_target' _ hy := ⟨rfl, e.map_target hy⟩
  left_inv' _ hp := Prod.ext hp.1.symm (e.left_inv hp.2)
  right_inv' _ hy := e.right_inv hy
  open_source := (isOpen_discrete _).prod e.open_source
  open_target := e.open_target
  continuousOn_toFun := e.continuousOn_toFun.comp continuousOn_snd (fun _ hp => hp.2)
  continuousOn_invFun := continuousOn_const.prodMk e.continuousOn_invFun

private instance : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (Bool × Circle) where
  atlas := {c | ∃ b e, e ∈ atlas (EuclideanSpace ℝ (Fin 1)) Circle ∧ c = boolCircleChart b e}
  chartAt p := boolCircleChart p.1 (chartAt (EuclideanSpace ℝ (Fin 1)) p.2)
  mem_chart_source p := ⟨rfl, mem_chart_source _ p.2⟩
  chart_mem_atlas p := ⟨p.1, chartAt _ p.2, chart_mem_atlas _ p.2, rfl⟩

private lemma boolCircleChart_trans_eq (b : Bool)
    (e₁ e₂ : OpenPartialHomeomorph Circle (EuclideanSpace ℝ (Fin 1))) :
    (boolCircleChart b e₁).symm.trans (boolCircleChart b e₂) = e₁.symm.trans e₂ := by
  ext y
  · rfl
  · rfl
  · simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      Set.mem_inter_iff, Set.mem_preimage]
    exact and_congr_right fun _ => by
      change (b = b ∧ e₁.symm y ∈ e₂.source) ↔ e₁.symm y ∈ e₂.source
      simp

private instance : IsManifold (𝓡 1) ∞ (Bool × Circle) where
  compatible {c₁ c₂} hc₁ hc₂ := by
    rcases hc₁ with ⟨b₁, e₁, he₁, rfl⟩
    rcases hc₂ with ⟨b₂, e₂, he₂, rfl⟩
    by_cases h : b₁ = b₂
    · subst h
      rw [boolCircleChart_trans_eq]
      exact StructureGroupoid.compatible (contDiffGroupoid ∞ (𝓡 1)) he₁ he₂
    · rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
      refine ⟨fun _ hx => ?_, fun _ hx => ?_⟩
      · exact absurd hx.1.2.1 h
      · exact absurd hx.1.2.1 (Ne.symm h)

private instance unitsCircleAction : MulAction ℤˣ Circle where
  smul g z := if g = 1 then z else (-1 : Circle) * z
  one_smul z := if_pos rfl
  mul_smul g h z := by
    rcases Int.units_eq_one_or g with rfl | rfl <;>
    rcases Int.units_eq_one_or h with rfl | rfl
    · change (if (1 : ℤˣ) * 1 = 1 then z else (-1 : Circle) * z) =
        (if (1 : ℤˣ) = 1 then (if (1 : ℤˣ) = 1 then z else (-1 : Circle) * z)
          else (-1 : Circle) * (if (1 : ℤˣ) = 1 then z else (-1 : Circle) * z))
      simp
    · change (if (1 : ℤˣ) * (-1) = 1 then z else (-1 : Circle) * z) =
        (if (1 : ℤˣ) = 1 then (if (-1 : ℤˣ) = 1 then z else (-1 : Circle) * z)
          else (-1 : Circle) * (if (-1 : ℤˣ) = 1 then z else (-1 : Circle) * z))
      simp
    · change (if (-1 : ℤˣ) * 1 = 1 then z else (-1 : Circle) * z) =
        (if (-1 : ℤˣ) = 1 then (if (1 : ℤˣ) = 1 then z else (-1 : Circle) * z)
          else (-1 : Circle) * (if (1 : ℤˣ) = 1 then z else (-1 : Circle) * z))
      simp
    · change (if (-1 : ℤˣ) * (-1) = 1 then z else (-1 : Circle) * z) =
        (if (-1 : ℤˣ) = 1 then (if (-1 : ℤˣ) = 1 then z else (-1 : Circle) * z)
          else (-1 : Circle) * (if (-1 : ℤˣ) = 1 then z else (-1 : Circle) * z))
      simp

private instance unitsBoolCircleAction : MulAction ℤˣ (Bool × Circle) where
  smul g p := (if g = 1 then p.1 else !p.1, p.2)
  one_smul p := by
    change (if (1 : ℤˣ) = 1 then p.1 else !p.1, p.2) = p
    simp
  mul_smul g h p := by
    rcases Int.units_eq_one_or g with rfl | rfl <;>
    rcases Int.units_eq_one_or h with rfl | rfl
    · change (if (1 : ℤˣ) * 1 = 1 then p.1 else !p.1, p.2) =
        (if (1 : ℤˣ) = 1 then (if (1 : ℤˣ) = 1 then p.1 else !p.1)
          else !(if (1 : ℤˣ) = 1 then p.1 else !p.1), p.2)
      simp
    · change (if (1 : ℤˣ) * (-1) = 1 then p.1 else !p.1, p.2) =
        (if (1 : ℤˣ) = 1 then (if (-1 : ℤˣ) = 1 then p.1 else !p.1)
          else !(if (-1 : ℤˣ) = 1 then p.1 else !p.1), p.2)
      simp
    · change (if (-1 : ℤˣ) * 1 = 1 then p.1 else !p.1, p.2) =
        (if (-1 : ℤˣ) = 1 then (if (1 : ℤˣ) = 1 then p.1 else !p.1)
          else !(if (1 : ℤˣ) = 1 then p.1 else !p.1), p.2)
      simp
    · change (if (-1 : ℤˣ) * (-1) = 1 then p.1 else !p.1, p.2) =
        (if (-1 : ℤˣ) = 1 then (if (-1 : ℤˣ) = 1 then p.1 else !p.1)
          else !(if (-1 : ℤˣ) = 1 then p.1 else !p.1), p.2)
      simp

private lemma contMDiff_mkBool (b : Bool) :
    ContMDiff (𝓡 1) (𝓡 1) ∞ (fun z : Circle => (b, z)) := by
  intro z
  rw [contMDiffAt_iff]
  refine ⟨(continuous_const.prodMk continuous_id).continuousAt, ?_⟩
  exact (contMDiffAt_iff.mp (contMDiffAt_id (I := 𝓡 1) (x := z))).2

private lemma contMDiff_sndBoolCircle :
    ContMDiff (𝓡 1) (𝓡 1) ∞ (fun p : Bool × Circle => p.2) := by
  intro p
  rw [contMDiffAt_iff]
  refine ⟨continuous_snd.continuousAt, ?_⟩
  exact (contMDiffAt_iff.mp (contMDiffAt_id (I := 𝓡 1) (x := p.2))).2

private lemma contMDiff_unitsCircleAction :
    ContMDiff ((𝓡 0).prod (𝓡 1)) (𝓡 1) ∞ (fun p : ℤˣ × Circle => p.1 • p.2) := by
  intro ⟨g, z⟩
  have hnbhd : ({g} : Set ℤˣ) ×ˢ (Set.univ : Set Circle) ∈ nhds (g, z) :=
    ((isOpen_discrete _).prod isOpen_univ).mem_nhds ⟨rfl, trivial⟩
  have heq : (fun p : ℤˣ × Circle => p.1 • p.2) =ᶠ[nhds (g, z)]
      (fun p : ℤˣ × Circle => (if g = 1 then (1 : Circle) else -1) * p.2) := by
    filter_upwards [hnbhd] with ⟨g', z'⟩ ⟨hg', _⟩
    have hg'' : g' = g := hg'
    rw [hg'']
    change (if g = 1 then z' else (-1 : Circle) * z') =
      (if g = 1 then (1 : Circle) else -1) * z'
    by_cases h : g = 1 <;> simp [h]
  have hsmooth : ContMDiffAt ((𝓡 0).prod (𝓡 1)) (𝓡 1) ∞
      (fun p : ℤˣ × Circle => (if g = 1 then (1 : Circle) else -1) * p.2) (g, z) :=
    (contMDiff_const.mul contMDiff_snd).contMDiffAt
  exact hsmooth.congr_of_eventuallyEq heq

private lemma contMDiff_unitsBoolCircleAction :
    ContMDiff ((𝓡 0).prod (𝓡 1)) (𝓡 1) ∞ (fun p : ℤˣ × (Bool × Circle) => p.1 • p.2) := by
  intro ⟨g, b, z⟩
  have hnbhd : ({g} : Set ℤˣ) ×ˢ (({b} : Set Bool) ×ˢ (Set.univ : Set Circle)) ∈
      nhds (g, (b, z)) :=
    ((isOpen_discrete _).prod ((isOpen_discrete _).prod isOpen_univ)).mem_nhds
      ⟨rfl, ⟨rfl, trivial⟩⟩
  have heq : (fun p : ℤˣ × (Bool × Circle) => p.1 • p.2) =ᶠ[nhds (g, (b, z))]
      (fun p : ℤˣ × (Bool × Circle) => (if g = 1 then b else !b, p.2.2)) := by
    filter_upwards [hnbhd] with ⟨g', b', z'⟩ ⟨hg', hb', _⟩
    have hg'' : g' = g := hg'
    have hb'' : b' = b := hb'
    rw [hg'', hb'']
    rfl
  have hsmooth : ContMDiffAt ((𝓡 0).prod (𝓡 1)) (𝓡 1) ∞
      (fun p : ℤˣ × (Bool × Circle) => (if g = 1 then b else !b, p.2.2)) (g, (b, z)) :=
    ((contMDiff_mkBool (if g = 1 then b else !b)).comp
      (contMDiff_sndBoolCircle.comp contMDiff_snd)).contMDiffAt
  exact hsmooth.congr_of_eventuallyEq heq

end

end OMA.P_mo_333984

theorem OMA.solution : type_of% @OMA.S_mo_333984.main := by
  refine ⟨ℤˣ, Circle, Bool × Circle, 0, 1, 1,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    Nat.zero_lt_one, Nat.zero_lt_one,
    OMA.P_mo_333984.contMDiff_unitsCircleAction,
    OMA.P_mo_333984.contMDiff_unitsBoolCircleAction,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro g z hgz
    by_contra hg
    have hmul : (-1 : Circle) * z = 1 * z := by
      have h' : (if g = 1 then z else (-1 : Circle) * z) = z := hgz
      rw [if_neg hg] at h'
      simpa using h'
    have hneg : (-1 : Circle) = 1 := mul_right_cancel hmul
    have hval : ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) := congrArg Subtype.val hneg
    norm_num at hval
  · intro g ⟨b, z⟩ hgp
    by_contra hg
    have hb : (!b) = b := by
      have h' : (if g = 1 then b else !b) = b := congrArg Prod.fst hgp
      rwa [if_neg hg] at h'
    cases b <;> simp at hb
  · exact (OMA.P_mo_333984.contMDiff_unitsCircleAction.continuous.prodMk
      continuous_snd).isProperMap
  · exact (OMA.P_mo_333984.contMDiff_unitsBoolCircleAction.continuous.prodMk
      continuous_snd).isProperMap
  · refine ⟨Set.univ, Set.univ, fun z => (false, z),
      isOpen_univ, Set.univ_nonempty, isOpen_univ, Set.univ_nonempty,
      fun _ _ => trivial,
      (OMA.P_mo_333984.contMDiff_mkBool false).contMDiffOn, ?_⟩
    intro U V s _ _ hU₁ _ _ _ _ hcont heq
    have hs : Continuous s := continuousOn_univ.mp (hcont.mono hU₁)
    have hf : Continuous (fun t : ℝ => (s (Circle.exp t)).1) :=
      continuous_fst.comp (hs.comp Circle.exp.continuous)
    have hconst : (s (Circle.exp Real.pi)).1 = (s (Circle.exp 0)).1 := by
      have hcl : IsClopen {t : ℝ | (s (Circle.exp t)).1 = (s (Circle.exp 0)).1} :=
        (isClopen_discrete {(s (Circle.exp 0)).1}).preimage hf
      have hne : {t : ℝ | (s (Circle.exp t)).1 = (s (Circle.exp 0)).1}.Nonempty := ⟨0, rfl⟩
      have huniv : {t : ℝ | (s (Circle.exp t)).1 = (s (Circle.exp 0)).1} = Set.univ :=
        isClopen_iff.mp hcl |>.resolve_left (Set.nonempty_iff_ne_empty.mp hne)
      exact Set.ext_iff.mp huniv Real.pi |>.mpr trivial
    have hexp0 : Circle.exp 0 = (1 : Circle) := by
      ext
      change Complex.exp ((0 : ℝ) * Complex.I) = 1
      simp
    have hexppi : Circle.exp Real.pi = (-1 : ℤˣ) • (1 : Circle) := by
      have hne : (-1 : ℤˣ) ≠ 1 := by decide
      ext
      change Complex.exp (Real.pi * Complex.I) =
        ((if (-1 : ℤˣ) = 1 then (1 : Circle) else (-1 : Circle) * 1 : Circle) : ℂ)
      rw [if_neg hne]
      simp [Complex.exp_pi_mul_I]
    rw [hexp0, hexppi] at hconst
    have hflip : (s ((-1 : ℤˣ) • (1 : Circle))).1 = !(s 1).1 := by
      have hne : (-1 : ℤˣ) ≠ 1 := by decide
      have h1 := congrArg Prod.fst (heq (-1 : ℤˣ) (1 : Circle) (hU₁ trivial))
      change (s ((-1 : ℤˣ) • (1 : Circle))).1 = (if (-1 : ℤˣ) = 1 then (s 1).1 else !(s 1).1) at h1
      rwa [if_neg hne] at h1
    rw [hflip] at hconst
    cases (s 1).1 <;> simp at hconst
