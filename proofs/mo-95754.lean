import OMAStatements.S_mo_95754
import Mathlib

namespace W283b

abbrev HH : Type := lp (fun _ : ℕ => ℝ) 2

lemma single_eq_smul (i : ℕ) (a : ℝ) :
    lp.single 2 i a = a • (lp.single 2 i (1:ℝ) : HH) := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

lemma sep : TopologicalSpace.SeparableSpace HH := by
  set S : Submodule ℝ HH := Submodule.span ℝ (Set.range (fun k : ℕ => (lp.single 2 k (1:ℝ) : HH)))
  have hS : TopologicalSpace.IsSeparable (S : Set HH) :=
    TopologicalSpace.IsSeparable.span (Set.countable_range _).isSeparable
  rw [← TopologicalSpace.isSeparable_univ_iff]
  refine hS.closure.mono ?_
  intro f _
  have hs := lp.hasSum_single (E := fun _ : ℕ => ℝ) (p := 2) (by simp) f
  refine mem_closure_of_tendsto hs (Filter.Eventually.of_forall fun s => ?_)
  apply Submodule.sum_mem
  intro i _
  rw [single_eq_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma notfin : ¬ FiniteDimensional ℝ HH := by
  intro hfin
  have hli : LinearIndependent ℝ (fun k : ℕ => (lp.single 2 k (1:ℝ) : HH)) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have := congrArg (fun v : HH => v i) hg
    rw [lp.coeFn_sum, Finset.sum_apply] at this
    simpa [lp.coeFn_smul, lp.coeFn_single, Pi.single_apply, hi] using this
  exact (Module.Finite.not_linearIndependent_of_infinite _ hli)


lemma emb (n : ℤ) : Topology.IsOpenEmbedding (fun y : HH => ((n, y) : ℤ × HH)) := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (by fun_prop)
    (fun a b h => (Prod.ext_iff.1 h).2) ?_
  intro U hU
  rw [← Set.singleton_prod]
  exact (isOpen_discrete _).prod hU

noncomputable def chartN (n : ℤ) : OpenPartialHomeomorph (ℤ × HH) HH :=
  ((emb n).toOpenPartialHomeomorph _).symm

noncomputable def cs : ChartedSpace HH (ℤ × HH) where
  atlas := Set.range chartN
  chartAt x := chartN x.1
  mem_chart_source x := by
    simp only [chartN, OpenPartialHomeomorph.symm_source,
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact ⟨x.2, rfl⟩
  chart_mem_atlas x := ⟨x.1, rfl⟩

noncomputable def fibEquiv (b : Circle) (t0 : ℝ) (ht : Circle.exp t0 = b) :
    ℤ ≃ (Circle.exp ⁻¹' {b}) :=
  Equiv.ofBijective (fun k => ⟨t0 + k * (2 * Real.pi), by
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [← ht, Circle.exp_eq_exp]; exact ⟨k, rfl⟩⟩) (by
    constructor
    · intro k l hkl
      have := congrArg Subtype.val hkl
      simp only at this
      have h2 : (k:ℝ) = l := by
        have hp : (2 * Real.pi) ≠ 0 := by positivity
        have := mul_right_cancel₀ hp (add_left_cancel this)
        exact this
      exact_mod_cast h2
    · rintro ⟨t, htt⟩
      have : Circle.exp t = Circle.exp t0 := by rw [ht]; exact htt
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 this
      exact ⟨m, Subtype.ext hm.symm⟩)

noncomputable def trivZ (b : Circle) : Bundle.Trivialization ℤ Circle.exp :=
  haveI : Nonempty (Circle.exp ⁻¹' {b}) :=
    ⟨⟨_, Classical.choose_spec (Circle.exp_surjective b)⟩⟩
  haveI := (Circle.isCoveringMap_exp b).discreteTopology_fiber
  (Circle.isCoveringMap_exp b).toTrivialization.transFiberHomeomorph
    (fibEquiv b _ (Classical.choose_spec (Circle.exp_surjective b))).symm.toHomeomorphOfDiscrete

lemma trivZ_mem (b : Circle) : b ∈ (trivZ b).baseSet := by
  haveI : Nonempty (Circle.exp ⁻¹' {b}) :=
    ⟨⟨_, Classical.choose_spec (Circle.exp_surjective b)⟩⟩
  exact IsEvenlyCovered.mem_toTrivialization_baseSet (Circle.isCoveringMap_exp b)

noncomputable def trivP (e : Bundle.Trivialization ℤ Circle.exp) :
    Bundle.Trivialization (ℤ × HH) (fun z : ℝ × HH => Circle.exp z.1) where
  toOpenPartialHomeomorph :=
    (e.toOpenPartialHomeomorph.prod (OpenPartialHomeomorph.refl HH)).transHomeomorph
      (Homeomorph.prodAssoc Circle ℤ HH)
  baseSet := e.baseSet
  open_baseSet := e.open_baseSet
  source_eq := by
    simp [e.source_eq, Set.prod_univ]
    rfl
  target_eq := by
    ext ⟨c, k, y⟩
    simp [e.target_eq] <;> rfl
  proj_toFun := by
    intro z hz
    simp only [OpenPartialHomeomorph.transHomeomorph_apply, OpenPartialHomeomorph.prod_apply]
    simp only [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.prod_source] at hz
    exact e.proj_toFun z.1 hz.1

end W283b

open Bundle in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_95754.main) := by
  intro h
  have : TopologicalSpace.SeparableSpace W283b.HH := W283b.sep
  have : SecondCountableTopology W283b.HH := UniformSpace.secondCountable_of_separable _
  let _ := W283b.cs
  obtain ⟨hom, -⟩ := h (EuclideanSpace ℝ (Fin 1)) W283b.HH Circle (ℤ × W283b.HH) (ℝ × W283b.HH)
    (fun z => Circle.exp z.1)
    W283b.notfin (by fun_prop)
    (fun c => ⟨(Classical.choose (Circle.exp_surjective c), 0),
      Classical.choose_spec (Circle.exp_surjective c)⟩)
    (fun b => ⟨W283b.trivP (W283b.trivZ b), W283b.trivZ_mem b⟩)
  have hcont : Continuous (fun z : ℝ × W283b.HH => (hom z).2.1) := by fun_prop
  obtain ⟨z0, hz0⟩ := hom.surjective (1, (0, 0))
  obtain ⟨z1, hz1⟩ := hom.surjective (1, (1, 0))
  have := PreconnectedSpace.constant inferInstance hcont (x := z0) (y := z1)
  simp only [hz0, hz1] at this
  exact absurd this (by decide)
