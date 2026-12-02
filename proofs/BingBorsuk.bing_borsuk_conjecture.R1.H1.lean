import OMAReductions.R_BingBorsuk_bing_borsuk_conjecture_R1
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Order.IntermediateValue

/-!
# Proof of BingBorsuk.bing_borsuk_conjecture.R1.H1

Proves the 0-dimensional case of the Bing–Borsuk conjecture: every 0-dimensional metrizable
absolute neighborhood retract `X` is discrete, and hence admits a `ChartedSpace (Fin 0 → ℝ) X`
structure.

1. Equip `X` with a compatible metric via `TopologicalSpace.metrizableSpaceMetric X` and
   fix a basepoint `x₀ : X` (the empty case is immediate).
2. Embed `X` isometrically into `E := X →ᵇ ℝ` via the Kuratowski map
   `e(x)(z) = dist x z - dist x₀ z`.
3. Embed `X` as a closed subspace of the normal (metric) space
   `Y := (Set.range e ×ˢ {0}) ∪ (Set.univ ×ˢ Set.Ioi 0) ⊆ E × ℝ` via `e₀(x) = (e x, 0)`.
   Here `Set.range e₀ = {p : Y | p.1.2 = 0}` is immediately closed in `Y`.
4. Obtain an open neighborhood `U ⊆ Y` of `Set.range e₀` and a continuous retraction
   `r : Y → X` on `U` from `IsAbsoluteNeighborhoodRetract X`.
5. For any `x : X`, pick `ε > 0` with `Metric.ball (e₀ x) ε ⊆ U`. For any `y : X` with
   `dist y x < ε`, the parabolic path `γ(t) = ((1 - t) • e x + t • e y, (ε / 2) * t * (1 - t))`
   maps `[0, 1]` continuously into `Metric.ball (e₀ x) ε ⊆ U`, so `r ∘ γ` joins `x` to `y`
   by a continuous path in `X`.
6. If `y ≠ x`, applying `HasLebesgueCoveringDimensionLE X 0` to the two-set open cover
   `{{y}ᶜ, {x}ᶜ}` yields a clopen set `V₀` containing `x` and omitting `y`, contradicting
   connectedness of `[0, 1]`. Hence `{x} = Metric.ball x ε` is open for all `x`, so `X` is
   discrete and admits trivial singleton charts to `Fin 0 → ℝ`.

Credit: @IvanWest33
-/

namespace OMA

open TopologicalSpace

private noncomputable def kuratowskiEmbed {X : Type} [MetricSpace X] (x₀ : X) (x : X) :
    BoundedContinuousFunction X ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => dist x z - dist x₀ z,
      (continuous_const.dist continuous_id).sub (continuous_const.dist continuous_id)⟩
    (2 * dist x x₀)
    (fun z w => by
      rw [Real.dist_eq]
      have hz : |dist x z - dist x₀ z| ≤ dist x x₀ := abs_dist_sub_le x x₀ z
      have hw : |dist x w - dist x₀ w| ≤ dist x x₀ := abs_dist_sub_le x x₀ w
      have htri : |(dist x z - dist x₀ z) - (dist x w - dist x₀ w)| ≤
          |dist x z - dist x₀ z| + |dist x w - dist x₀ w| := abs_sub _ _
      change |(dist x z - dist x₀ z) - (dist x w - dist x₀ w)| ≤ 2 * dist x x₀
      linarith)

private lemma isometry_kuratowskiEmbed {X : Type} [MetricSpace X] (x₀ : X) :
    Isometry (kuratowskiEmbed x₀) := by
  rw [isometry_iff_dist_eq]
  intro x y
  apply le_antisymm
  · rw [BoundedContinuousFunction.dist_le dist_nonneg]
    intro z
    change |((dist x z - dist x₀ z) - (dist y z - dist x₀ z))| ≤ dist x y
    have : (dist x z - dist x₀ z) - (dist y z - dist x₀ z) = dist x z - dist y z := by ring
    rw [this]
    exact abs_dist_sub_le x y z
  · have hle := BoundedContinuousFunction.dist_coe_le_dist
      (f := kuratowskiEmbed x₀ x) (g := kuratowskiEmbed x₀ y) y
    have heq : dist (kuratowskiEmbed x₀ x y) (kuratowskiEmbed x₀ y y) = dist x y := by
      change |(dist x y - dist x₀ y) - (dist y y - dist x₀ y)| = dist x y
      rw [dist_self]
      have : (dist x y - dist x₀ y) - (0 - dist x₀ y) = dist x y := by ring
      rw [this, abs_of_nonneg dist_nonneg]
    rwa [heq] at hle

private lemma clopen_sep_of_dim_zero {X : Type} [TopologicalSpace X] [T1Space X]
    (hdim : HasLebesgueCoveringDimensionLE X 0) {x y : X} (hxy : x ≠ y) :
    ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ y ∉ V := by
  let 𝓤 : Set (Set X) := {({y}ᶜ : Set X), ({x}ᶜ : Set X)}
  have hUfin : 𝓤.Finite := (Set.finite_singleton _).insert _
  have hUopen : ∀ U ∈ 𝓤, IsOpen U := by
    intro U hU
    rcases hU with rfl | rfl <;> exact isClosed_singleton.isOpen_compl
  have hUcov : ⋃₀ 𝓤 = Set.univ := by
    ext z
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    by_cases hzy : z = y
    · exact ⟨{x}ᶜ, Or.inr rfl, by simp [hzy, hxy.symm]⟩
    · exact ⟨{y}ᶜ, Or.inl rfl, by simp [hzy]⟩
  obtain ⟨𝓥, _hVfin, hVopen, hVcov, hVref, hVord⟩ := hdim 𝓤 hUfin hUopen hUcov
  have hxmem : x ∈ ⋃₀ 𝓥 := by rw [hVcov]; trivial
  rcases Set.mem_sUnion.mp hxmem with ⟨V₀, hV₀mem, hxV₀⟩
  have hy_not : y ∉ V₀ := by
    obtain ⟨U, hU, hV₀U⟩ := hVref V₀ hV₀mem
    rcases hU with rfl | rfl
    · intro hyV₀; exact hV₀U hyV₀ rfl
    · exact absurd (hV₀U hxV₀) (by simp)
  have hV₀_closed : IsClosed V₀ := by
    rw [← isOpen_compl_iff]
    have hcompl_eq : V₀ᶜ = ⋃₀ (𝓥 \ {V₀}) := by
      ext z
      simp only [Set.mem_compl_iff, Set.mem_sUnion, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · intro hznot
        have hzmem : z ∈ ⋃₀ 𝓥 := by rw [hVcov]; trivial
        rcases Set.mem_sUnion.mp hzmem with ⟨V, hVmem, hzV⟩
        refine ⟨V, ⟨hVmem, ?_⟩, hzV⟩
        rintro rfl
        exact hznot hzV
      · rintro ⟨V, ⟨hVmem, hVne⟩, hzV⟩ hzV₀
        have hsub : ({V₀, V} : Set (Set X)) ⊆ {W ∈ 𝓥 | z ∈ W} := by
          intro W hW
          rcases hW with rfl | rfl
          · exact ⟨hV₀mem, hzV₀⟩
          · exact ⟨hVmem, hzV⟩
        have hcard2 : ({V₀, V} : Set (Set X)).encard = 2 :=
          Set.encard_pair (Ne.symm hVne)
        have hle1 : ({V₀, V} : Set (Set X)).encard ≤ 1 :=
          (Set.encard_le_encard hsub).trans (by simpa using hVord z)
        rw [hcard2] at hle1
        exact absurd hle1 (by decide)
    rw [hcompl_eq]
    exact isOpen_sUnion fun V hV => hVopen V hV.1
  exact ⟨V₀, ⟨hV₀_closed, hVopen V₀ hV₀mem⟩, hxV₀, hy_not⟩

private lemma discrete_of_anr_dim_zero {X : Type} [TopologicalSpace X] [MetrizableSpace X]
    [IsAbsoluteNeighborhoodRetract X] (hdim : HasLebesgueCoveringDimensionLE X 0) :
    DiscreteTopology X := by
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
    let E := BoundedContinuousFunction X ℝ
    let e : X → E := kuratowskiEmbed x₀
    have he_iso : Isometry e := isometry_kuratowskiEmbed x₀
    let S : Set (E × ℝ) := (Set.range e ×ˢ ({0} : Set ℝ)) ∪ (Set.univ ×ˢ Set.Ioi (0 : ℝ))
    let Y := {p : E × ℝ // p ∈ S}
    let e₀ : X → Y := fun x => ⟨(e x, 0), Or.inl ⟨⟨x, rfl⟩, rfl⟩⟩
    have he₀_iso : Isometry e₀ := by
      rw [isometry_iff_dist_eq]
      intro x y
      change dist (e x, (0 : ℝ)) (e y, (0 : ℝ)) = dist x y
      rw [Prod.dist_eq, dist_self, he_iso.dist_eq, max_eq_left dist_nonneg]
    have hrange_eq : Set.range e₀ = (fun p : Y => p.1.2) ⁻¹' ({0} : Set ℝ) := by
      ext p
      simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, rfl⟩; rfl
      · intro hp0
        rcases p.2 with ⟨⟨x, hx⟩, _⟩ | ⟨_, hpos⟩
        · refine ⟨x, Subtype.ext (Prod.ext hx hp0.symm)⟩
        · exfalso
          exact absurd hp0 (ne_of_gt hpos)
    have he₀_closed : Topology.IsClosedEmbedding e₀ := by
      refine ⟨⟨he₀_iso.isUniformInducing.isInducing, he₀_iso.injective⟩, ?_⟩
      rw [hrange_eq]
      exact isClosed_singleton.preimage (continuous_snd.comp continuous_subtype_val)
    obtain ⟨U, r, hU_open, hrange_sub, hr_cont, hre⟩ :=
      IsAbsoluteNeighborhoodRetract.exists_neighborhood_retract Y e₀ he₀_closed
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hxU : e₀ x ∈ U := hrange_sub ⟨x, rfl⟩
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hU_open (e₀ x) hxU
    have hball_eq : Metric.ball x ε = {x} := by
      ext y
      simp only [Metric.mem_ball, Set.mem_singleton_iff]
      constructor
      · intro hyx
        by_contra hne_yx
        obtain ⟨V, hVclopen, hxV, hyV⟩ := clopen_sep_of_dim_zero hdim (Ne.symm hne_yx)
        -- Parabolic path in E × ℝ from (e x, 0) to (e y, 0) staying inside Y ∩ ball (e₀ x) ε
        let γ : ℝ → E × ℝ := fun t => ((1 - t) • e x + t • e y, (ε / 2) * (t * (1 - t)))
        have hγ_cont : Continuous γ := by
          refine Continuous.prodMk ?_ ?_
          · exact ((continuous_const.sub continuous_id).smul continuous_const).add
              (continuous_id.smul continuous_const)
          · exact continuous_const.mul (continuous_id.mul (continuous_const.sub continuous_id))
        have hγ_mem : ∀ t : Set.Icc (0 : ℝ) 1, γ t.1 ∈ S := by
          intro ⟨t, ht0, ht1⟩
          by_cases h0 : t = 0
          · left; subst h0; simp [γ]
          · by_cases h1 : t = 1
            · left; subst h1; simp [γ]
            · right
              have ht0' : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
              have ht1' : 0 < 1 - t := by
                have : t < 1 := lt_of_le_of_ne ht1 h1
                linarith
              refine ⟨trivial, ?_⟩
              show 0 < (ε / 2) * (t * (1 - t))
              positivity
        let γY : Set.Icc (0 : ℝ) 1 → Y := fun t => ⟨γ t.1, hγ_mem t⟩
        have hγY_cont : Continuous γY :=
          Continuous.subtype_mk (hγ_cont.comp continuous_subtype_val) hγ_mem
        have hγY_in_U : ∀ t : Set.Icc (0 : ℝ) 1, γY t ∈ U := by
          intro ⟨t, ht0, ht1⟩
          apply hball
          rw [Metric.mem_ball]
          change dist (γ t) (e x, (0 : ℝ)) < ε
          rw [Prod.dist_eq]
          apply max_lt
          · rw [dist_eq_norm]
            have hdiff : ((1 - t) • e x + t • e y) - e x = t • (e y - e x) := by
              ext z
              change ((1 - t) * e x z + t * e y z) - e x z = t * (e y z - e x z)
              ring
            rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, ← dist_eq_norm,
              he_iso.dist_eq]
            nlinarith [dist_nonneg (x := y) (y := x)]
          · rw [Real.dist_eq]
            change |(ε / 2) * (t * (1 - t)) - 0| < ε
            have hnonneg : 0 ≤ (ε / 2) * (t * (1 - t)) :=
              mul_nonneg (by linarith) (mul_nonneg ht0 (by linarith))
            rw [sub_zero, abs_of_nonneg hnonneg]
            have hprod : t * (1 - t) ≤ 1 := by nlinarith
            nlinarith
        let f : Set.Icc (0 : ℝ) 1 → X := fun t => r (γY t)
        have hf_cont : Continuous f :=
          hr_cont.comp_continuous hγY_cont hγY_in_U
        have hf0 : f ⟨0, le_refl 0, zero_le_one⟩ = x := by
          have hγ0 : γY ⟨0, le_refl 0, zero_le_one⟩ = e₀ x := by
            apply Subtype.ext; apply Prod.ext <;> simp [γY, γ, e₀]
          show r (γY ⟨0, le_refl 0, zero_le_one⟩) = x
          rw [hγ0, hre x]
        have hf1 : f ⟨1, zero_le_one, le_refl 1⟩ = y := by
          have hγ1 : γY ⟨1, zero_le_one, le_refl 1⟩ = e₀ y := by
            apply Subtype.ext; apply Prod.ext <;> simp [γY, γ, e₀]
          show r (γY ⟨1, zero_le_one, le_refl 1⟩) = y
          rw [hγ1, hre y]
        have hclop : IsClopen (f ⁻¹' V) := hVclopen.preimage hf_cont
        have : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
          Subtype.connectedSpace ⟨⟨0, le_refl 0, zero_le_one⟩, isPreconnected_Icc⟩
        rcases isClopen_iff.mp hclop with hemp | huniv
        · have h0in : (⟨0, le_refl 0, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∈ f ⁻¹' V := by
            simp [hf0, hxV]
          rw [hemp] at h0in
          exact h0in
        · have h1in : (⟨1, zero_le_one, le_refl 1⟩ : Set.Icc (0 : ℝ) 1) ∈ f ⁻¹' V := by
            rw [huniv]; trivial
          simp [hf1] at h1in
          exact hyV h1in
      · rintro rfl
        simpa using hε_pos
    rw [← hball_eq]
    exact Metric.isOpen_ball
  · have : IsEmpty X := not_nonempty_iff.mp hne
    infer_instance

private def chartedSpaceFinZero {X : Type} [TopologicalSpace X] [DiscreteTopology X] :
    ChartedSpace (Fin 0 → ℝ) X :=
  let mkChart : X → OpenPartialHomeomorph X (Fin 0 → ℝ) := fun x =>
    { toFun := fun _ => 0
      invFun := fun _ => x
      source := {x}
      target := Set.univ
      map_source' := fun _ _ => Set.mem_univ _
      map_target' := fun _ _ => Set.mem_singleton x
      left_inv' := fun _ hy => (Set.mem_singleton_iff.mp hy).symm
      right_inv' := fun v _ => Subsingleton.elim 0 v
      open_source := isOpen_discrete {x}
      open_target := isOpen_univ
      continuousOn_toFun := continuous_const.continuousOn
      continuousOn_invFun := continuous_const.continuousOn }
  { atlas := Set.range mkChart
    chartAt := mkChart
    mem_chart_source := fun x => Set.mem_singleton x
    chart_mem_atlas := fun x => ⟨x, rfl⟩ }

end OMA

theorem OMA.solution : OMA.R_BingBorsuk_bing_borsuk_conjecture_R1.H1 := by
  intro X _ _ _ _ hdim
  have : DiscreteTopology X := OMA.discrete_of_anr_dim_zero hdim.1
  exact ⟨OMA.chartedSpaceFinZero⟩
