import OMAStatements.S_mo_285978

open Filter Topology OMA.S_mo_285978

private lemma closed_graph : IsClosed Z := by
  have he : Z = {w : ℕ × ℝ | level w.1 = w.2} := by
    ext w
    constructor
    · rintro ⟨n, rfl⟩
      rfl
    · intro hw
      exact ⟨w.1, Prod.ext rfl hw⟩
  rw [he]
  exact isClosed_eq ((continuous_of_discreteTopology (f := level)).comp continuous_fst) continuous_snd

private lemma first_injective : Function.Injective (fun z : Z => z.val.1) := by
  rintro ⟨z, ⟨n, rfl⟩⟩ ⟨z', ⟨m, rfl⟩⟩ h
  change n = m at h
  subst m
  rfl

private lemma second_injective : Function.Injective (fun z : Z => z.val.2) := by
  rintro ⟨z, ⟨n, rfl⟩⟩ ⟨z', ⟨m, rfl⟩⟩ h
  have he : (n : ℝ) + 1 = (m : ℝ) + 1 := inv_injective h
  have hs : (n : ℝ) = (m : ℝ) := add_right_cancel he
  have hn : n = m := by exact_mod_cast hs
  subst m
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_285978.main := by
  let f := fun z : Z => z.val.1 ^ 2
  have hf : Function.Injective f := by
    intro z z' h
    apply first_injective
    exact Nat.mul_self_inj.mp (by simpa [f, pow_two] using h)
  have : DiscreteTopology Z :=
    DiscreteTopology.of_continuous_injective continuous_subtype_val.fst first_injective
  let d := MetricSpace.induced f hf inferInstance
  refine ⟨closed_graph, d, ?_, ?_, ?_⟩
  · change TopologicalSpace.induced f (inferInstance : TopologicalSpace ℕ) = _
    have hbot : TopologicalSpace.induced f (inferInstance : TopologicalSpace ℕ) = ⊥ := by
      apply eq_bot_of_singletons_open
      intro z
      have hs : f ⁻¹' {f z} = {z} := by ext w; simp [hf.eq_iff]
      rw [← hs]
      exact isOpen_induced_iff.mpr ⟨_, isOpen_discrete _, rfl⟩
    exact hbot.trans DiscreteTopology.eq_bot.symm
  · intro z z' h
    obtain rfl := second_injective h
    simp
  · rintro ⟨D, hc, hs, hdom⟩
    let z (n : ℕ) : Z := ⟨graphPoint n, ⟨n, rfl⟩⟩
    let g (t : ℝ) := @dist (ℕ × ℝ) D.toDist (0, t) (graphPoint 0)
    have hg : Continuous g := hc.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)
    have hl : Tendsto level atTop (𝓝 0) := by
      change Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0)
      simpa [Function.comp_def] using (tendsto_mul_add_inv_atTop_nhds_zero 1 1 (by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
    have hb : ∀ᶠ n in atTop, g (level n) < g 0 + 1 :=
      (hg.continuousAt.tendsto.comp hl).eventually (gt_mem_nhds (by linarith))
    have hn : ∀ᶠ n : ℕ in atTop, max 2 (g 0 + 1) < (n : ℝ) :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop _
    obtain ⟨n, hn₁, hn₂⟩ := (hb.and hn).exists
    have hh := hdom (z n) (z 0)
    change dist (n ^ 2) (0 : ℕ) ≤ @dist (ℕ × ℝ) D.toDist (graphPoint n) (graphPoint 0) at hh
    have htri := @dist_triangle (ℕ × ℝ) D.toPseudoMetricSpace
      (graphPoint n) (0, level n) (graphPoint 0)
    change @dist (ℕ × ℝ) D.toDist (graphPoint n) (graphPoint 0) ≤
      @dist (ℕ × ℝ) D.toDist (n, level n) (0, level n) + g (level n) at htri
    rw [hs, Nat.dist_eq] at htri
    rw [Nat.dist_eq] at hh
    push_cast at htri hh
    rw [sub_zero, abs_of_nonneg (Nat.cast_nonneg n)] at htri
    rw [sub_zero, abs_of_nonneg (sq_nonneg (n : ℝ))] at hh
    have htwo := (le_max_left (2 : ℝ) (g 0 + 1)).trans_lt hn₂
    have hlarge := (le_max_right (2 : ℝ) (g 0 + 1)).trans_lt hn₂
    have hmul : 0 ≤ ((n : ℝ) - 2) * n :=
      mul_nonneg (sub_nonneg.mpr htwo.le) (Nat.cast_nonneg n)
    nlinarith
