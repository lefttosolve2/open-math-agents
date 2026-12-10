import OMAStatements.S_mo_334968

open OMA.S_mo_334968
open scoped BoundedContinuousFunction

lemma ind_top {X Y : Type*} [MetricSpace X] [MetricSpace Y] (ι : X → Y)
    (hinj : Function.Injective ι) (hind : Topology.IsInducing ι) :
    (MetricSpace.induced ι hinj inferInstance).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      = (inferInstance : MetricSpace X).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  exact hind.eq_induced.symm

section Core

variable {X : Type*} [MetricSpace X]

/-- The bounded function `z ↦ min (d x z) 1`. -/
noncomputable def kfun (x : X) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => min (dist x z) 1, by fun_prop⟩ 1 (by
      intro a b
      have h1 : 0 ≤ min (dist x a) 1 := le_min dist_nonneg zero_le_one
      have h2 : 0 ≤ min (dist x b) 1 := le_min dist_nonneg zero_le_one
      have h3 : min (dist x a) 1 ≤ 1 := min_le_right _ _
      have h4 : min (dist x b) 1 ≤ 1 := min_le_right _ _
      rw [Real.dist_eq, abs_le]
      constructor <;> simp only [ContinuousMap.coe_mk] <;> linarith)

lemma kfun_apply (x z : X) : kfun x z = min (dist x z) 1 := rfl

lemma kfun_norm_le (x : X) : ‖kfun x‖ ≤ 1 := by
  refine (BoundedContinuousFunction.norm_le zero_le_one).2 fun z => ?_
  rw [kfun_apply, Real.norm_eq_abs, abs_of_nonneg (le_min dist_nonneg zero_le_one)]
  exact min_le_right _ _

lemma kfun_dist_le (x y : X) : dist (kfun x) (kfun y) ≤ dist x y := by
  refine (BoundedContinuousFunction.dist_le dist_nonneg).2 fun z => ?_
  rw [kfun_apply, kfun_apply, Real.dist_eq]
  calc |min (dist x z) 1 - min (dist y z) 1|
      ≤ max |dist x z - dist y z| |1 - 1| := abs_min_sub_min_le_max _ _ _ _
    _ ≤ dist x y := by
      refine max_le ?_ (by simp [dist_nonneg])
      exact abs_dist_sub_le x y z

lemma kfun_lower (x y : X) : min (dist x y) 1 ≤ dist (kfun x) (kfun y) := by
  have h := BoundedContinuousFunction.dist_coe_le_dist (f := kfun x) (g := kfun y) y
  rw [kfun_apply, kfun_apply, dist_self, min_eq_left zero_le_one, Real.dist_eq, sub_zero,
    abs_of_nonneg (le_min dist_nonneg zero_le_one)] at h
  exact h


theorem core {X : Type*} [d : MetricSpace X] (γ : C(unitInterval, X))
    (hγ : Function.Injective γ) :
    ∃ m : MetricSpace X, m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        = d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace ∧
      ∀ s r : unitInterval,
        @dist X m.toPseudoMetricSpace.toDist (γ s) (γ r) = |(s : ℝ) - (r : ℝ)| := by
  have hAc : IsCompact (Set.range γ) := isCompact_range γ.continuous
  have hAcl : IsClosed (Set.range γ) := hAc.isClosed
  have hne : (Set.range γ).Nonempty := ⟨γ 0, 0, rfl⟩
  let he : unitInterval ≃ₜ Set.range γ :=
    (γ.continuous.isClosedEmbedding hγ).isEmbedding.toHomeomorph
  have : CompactSpace (Set.range γ) := isCompact_iff_compactSpace.1 hAc
  let p : C(Set.range γ, ℝ) :=
    ⟨fun a => ((he.symm a : unitInterval) : ℝ), continuous_subtype_val.comp he.symm.continuous⟩
  obtain ⟨φ, -, hφ⟩ := BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed
    (BoundedContinuousFunction.mkOfCompact p) hAcl
  have hφγ : ∀ s : unitInterval, φ (γ s) = (s : ℝ) := by
    intro s
    have h := congrArg (fun g => g ⟨γ s, s, rfl⟩) hφ
    have h2 : he.symm ⟨γ s, s, rfl⟩ = s := by
      have := he.symm_apply_apply s
      exact this
    simpa [p, h2] using h
  set δ : X → ℝ := fun x => Metric.infDist x (Set.range γ) with hδ
  have hδc : Continuous δ := Metric.continuous_infDist_pt _
  have hδ0 : ∀ x, δ x = 0 ↔ x ∈ Set.range γ := fun x =>
    (hAcl.mem_iff_infDist_zero hne).symm
  have hkc : Continuous (kfun : X → X →ᵇ ℝ) :=
    (LipschitzWith.mk_one kfun_dist_le).continuous
  let ι : X → ℝ × ℝ × (X →ᵇ ℝ) := fun x => (φ x, δ x, δ x • kfun x)
  have hιc : Continuous ι :=
    φ.continuous.prodMk (hδc.prodMk (hδc.smul hkc))
  have hιγ : ∀ s : unitInterval, ι (γ s) = ((s : ℝ), 0, 0) := by
    intro s
    have : δ (γ s) = 0 := (hδ0 _).2 ⟨s, rfl⟩
    simp [ι, hφγ, this]
  have hinj : Function.Injective ι := by
    intro x y hxy
    simp only [ι, Prod.mk.injEq] at hxy
    obtain ⟨h1, h2, h3⟩ := hxy
    by_cases hx0 : δ x = 0
    · have hy0 : δ y = 0 := by rw [← h2]; exact hx0
      obtain ⟨s, rfl⟩ := (hδ0 x).1 hx0
      obtain ⟨r, rfl⟩ := (hδ0 y).1 hy0
      rw [hφγ, hφγ] at h1
      rw [Subtype.ext h1]
    · rw [← h2] at h3
      have h4 : kfun x = kfun y := smul_right_injective _ hx0 h3
      have h5 := kfun_lower x y
      rw [h4, dist_self] at h5
      have h6 : dist x y ≤ 0 := by
        by_contra hc
        push Not at hc
        have : 0 < min (dist x y) 1 := lt_min hc zero_lt_one
        linarith
      exact dist_le_zero.1 h6
  have hdist : ∀ y x : X, ∀ η : ℝ, dist (ι y) (ι x) < η →
      |φ y - φ x| < η ∧ |δ y - δ x| < η ∧ dist (δ y • kfun y) (δ x • kfun x) < η := by
    intro y x η h
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff] at h
    exact ⟨by simpa [ι, Real.dist_eq] using h.1, by simpa [ι, Real.dist_eq] using h.2.1,
      by simpa [ι] using h.2.2⟩
  have hfar : ∀ x : X, δ x ≠ 0 → ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ y, dist (ι y) (ι x) < η → dist y x < ε := by
    intro x hx ε hε
    have hxpos : 0 < δ x := lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hx)
    set ε' := min ε 1 with hε'
    have hε'pos : 0 < ε' := lt_min hε zero_lt_one
    refine ⟨δ x * ε' / 4, by positivity, fun y hy => ?_⟩
    obtain ⟨_, h2, h3⟩ := hdist y x _ hy
    have hk : dist (kfun y) (kfun x) < ε' := by
      have hnorm : ‖δ x • (kfun x - kfun y)‖ ≤ δ x * ε' / 2 := by
        have e : δ x • (kfun x - kfun y)
            = (δ x • kfun x - δ y • kfun y) + (δ y - δ x) • kfun y := by
          module
        rw [e]
        refine (norm_add_le _ _).trans ?_
        have a1 : ‖δ x • kfun x - δ y • kfun y‖ ≤ δ x * ε' / 4 := by
          rw [← dist_eq_norm, dist_comm]; exact h3.le
        have a2 : ‖(δ y - δ x) • kfun y‖ ≤ δ x * ε' / 4 := by
          rw [norm_smul, Real.norm_eq_abs]
          calc |δ y - δ x| * ‖kfun y‖ ≤ (δ x * ε' / 4) * 1 :=
                mul_le_mul h2.le (kfun_norm_le y) (norm_nonneg _) (by positivity)
            _ = δ x * ε' / 4 := mul_one _
        linarith
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hxpos] at hnorm
      have : δ x * ‖kfun x - kfun y‖ ≤ δ x * (ε' / 2) := by
        calc δ x * ‖kfun x - kfun y‖ ≤ δ x * ε' / 2 := hnorm
          _ = δ x * (ε' / 2) := by ring
      have h7 := le_of_mul_le_mul_left this hxpos
      rw [dist_comm, dist_eq_norm]
      linarith
    have h8 := kfun_lower y x
    have h9 : min (dist y x) 1 < ε' := lt_of_le_of_lt h8 hk
    have h10 : min (dist y x) 1 < 1 := lt_of_lt_of_le h9 (min_le_right _ _)
    have h11 : dist y x < 1 := by
      rcases min_lt_iff.1 h10 with h | h
      · exact h
      · exact absurd h (lt_irrefl _)
    rw [min_eq_left h11.le] at h9
    exact lt_of_lt_of_le h9 (min_le_left _ _)
  have hnear : ∀ x : X, δ x = 0 → ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ y, dist (ι y) (ι x) < η → dist y x < ε := by
    intro x hx ε hε
    obtain ⟨t, rfl⟩ := (hδ0 x).1 hx
    by_contra hcon
    push Not at hcon
    choose y hy1 hy2 using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
    have hδy : ∀ n, δ (y n) < 1 / ((n : ℝ) + 1) := by
      intro n
      have := (hdist _ _ _ (hy1 n)).2.1
      rw [hx, sub_zero] at this
      exact lt_of_le_of_lt (le_abs_self _) this
    have hφy : ∀ n, |φ (y n) - φ (γ t)| < 1 / ((n : ℝ) + 1) := fun n =>
      (hdist _ _ _ (hy1 n)).1
    choose a haA hya using fun n : ℕ => hAc.exists_infDist_eq_dist hne (y n)
    obtain ⟨a', ha'A, ψ, hψ, hψt⟩ := hAc.tendsto_subseq haA
    have hz : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hzψ : Filter.Tendsto (fun k : ℕ => 1 / ((ψ k : ℝ) + 1)) Filter.atTop (nhds 0) :=
      hz.comp hψ.tendsto_atTop
    have h1 : Filter.Tendsto (fun k : ℕ => dist (y (ψ k)) (a (ψ k))) Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hzψ
      have := hδy (ψ k)
      have h' : δ (y (ψ k)) = dist (y (ψ k)) (a (ψ k)) := hya (ψ k)
      linarith
    have h2 : Filter.Tendsto (fun k : ℕ => y (ψ k)) Filter.atTop (nhds a') := by
      rw [tendsto_iff_dist_tendsto_zero]
      have h3 : Filter.Tendsto (fun k : ℕ => dist (a (ψ k)) a') Filter.atTop (nhds 0) :=
        tendsto_iff_dist_tendsto_zero.1 hψt
      have h4 := h1.add h3
      rw [add_zero] at h4
      exact squeeze_zero (fun k => dist_nonneg) (fun k => dist_triangle _ _ _) h4
    have h5 : Filter.Tendsto (fun k : ℕ => φ (y (ψ k))) Filter.atTop (nhds (φ a')) :=
      (φ.continuous.tendsto _).comp h2
    have h6 : Filter.Tendsto (fun k : ℕ => φ (y (ψ k))) Filter.atTop (nhds (φ (γ t))) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hzψ
      rw [Real.dist_eq]
      exact (hφy (ψ k)).le
    have h7 : φ a' = φ (γ t) := tendsto_nhds_unique h5 h6
    obtain ⟨s, rfl⟩ := ha'A
    rw [hφγ, hφγ] at h7
    have h8 : s = t := Subtype.ext h7
    subst h8
    have h9 := (tendsto_iff_dist_tendsto_zero.1 h2).eventually (gt_mem_nhds hε)
    obtain ⟨k, hk⟩ := h9.exists
    exact absurd (hy2 (ψ k)) (not_le.2 hk)
  have hind : Topology.IsInducing ι := by
    refine Topology.isInducing_iff_nhds.2 fun x => le_antisymm ?_ ?_
    · exact Filter.tendsto_iff_comap.1 (hιc.tendsto x)
    · rw [(Metric.nhds_basis_ball.comap ι).le_basis_iff Metric.nhds_basis_ball]
      intro ε hε
      obtain ⟨η, hη, h⟩ : ∃ η : ℝ, 0 < η ∧ ∀ y, dist (ι y) (ι x) < η → dist y x < ε := by
        by_cases hx : δ x = 0
        · exact hnear x hx ε hε
        · exact hfar x hx ε hε
      exact ⟨η, hη, fun y hy => h y hy⟩
  refine ⟨MetricSpace.induced ι hinj inferInstance, ?_, fun s r => ?_⟩
  · exact ind_top ι hinj hind
  show dist (ι (γ s)) (ι (γ r)) = _
  rw [hιγ, hιγ, Prod.dist_eq, Prod.dist_eq]
  simp [Real.dist_eq]

end Core

theorem OMA.solution : type_of% @OMA.S_mo_334968.main := by
  intro X t _ γ hγ
  obtain ⟨m, hm, h⟩ := @core X (TopologicalSpace.metrizableSpaceMetric X) γ hγ
  refine ⟨m, hm.trans ?_, h⟩
  rfl
