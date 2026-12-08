import OMAStatements.S_mo_178664

open OMA.S_mo_178664 MeasureTheory Filter Topology

lemma tight_aux {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : ℝ) (hT : 0 < T) (B : ℝ → Ω → ℝ) (hBc : ∀ ω, Continuous fun t => B t ω)
    (hBm : ∀ t, Measurable (B t)) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : ℝ, 0 < x ∧ ∃ D : Set Ω, MeasurableSet D ∧ P D ≤ ENNReal.ofReal ε ∧
      ∀ ω, ω ∉ D → ∀ s ∈ Set.Icc 0 T, |B s ω| ≤ x := by
  have : Nonempty (Set.Icc (0:ℝ) T) := ⟨⟨0, Set.left_mem_Icc.2 hT.le⟩⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (Set.Icc (0:ℝ) T)
  let Dn : ℕ → Set Ω := fun k => ⋃ i, {ω | (k:ℝ) + 1 < |B (d i : ℝ) ω|}
  have hDm : ∀ k, MeasurableSet (Dn k) := fun k =>
    MeasurableSet.iUnion fun i => measurableSet_lt measurable_const (hBm _).abs
  have hanti : Antitone Dn := by
    intro a b hab ω hω
    simp only [Dn, Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
    obtain ⟨i, hi⟩ := hω
    refine ⟨i, lt_of_le_of_lt ?_ hi⟩
    have : (a:ℝ) ≤ b := by exact_mod_cast hab
    linarith
  have hempty : (⋂ k, Dn k) = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro h
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
      (hBc ω).continuousOn
    obtain ⟨k, hk⟩ := exists_nat_gt C
    have := h k
    simp only [Dn, Set.mem_iUnion, Set.mem_ofPred_eq] at this
    obtain ⟨i, hi⟩ := this
    have := hC (d i : ℝ) (d i).2
    rw [Real.norm_eq_abs] at this
    linarith
  have ht := tendsto_measure_iInter_atTop (μ := P) (s := Dn)
    (fun k => (hDm k).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at ht
  have hev : ∀ᶠ k in atTop, (P ∘ Dn) k < ENNReal.ofReal ε :=
    ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))
  obtain ⟨k, hk⟩ := hev.exists
  refine ⟨(k:ℝ) + 1, by positivity, Dn k, hDm k, hk.le, ?_⟩
  intro ω hω s hs
  have hall : ∀ i, |B (d i : ℝ) ω| ≤ (k:ℝ) + 1 := by
    intro i
    by_contra hcon
    push Not at hcon
    exact hω (Set.mem_iUnion.2 ⟨i, hcon⟩)
  have hclosed : IsClosed {y : Set.Icc (0:ℝ) T | |B (y : ℝ) ω| ≤ (k:ℝ) + 1} :=
    isClosed_le ((hBc ω).comp continuous_subtype_val).abs continuous_const
  exact hd.induction_on (p := fun y : Set.Icc (0:ℝ) T => |B (y : ℝ) ω| ≤ (k:ℝ) + 1)
    ⟨s, hs⟩ hclosed hall

lemma meas_int {Ω : Type} [MeasurableSpace Ω] (Z : ℝ → Ω → ℝ)
    (hZ : Measurable (fun p : ℝ × Ω => Z p.1 p.2)) (s : Set ℝ) :
    Measurable (fun ω => ∫ t in s, Z t ω) := by
  have := (hZ.stronglyMeasurable).integral_prod_left (μ := volume.restrict s)
  exact this.measurable

lemma agree_aux {Ω : Type} (T : ℝ) (B : ℝ → Ω → ℝ) (Z : ℝ → Ω → ℝ)
    (hs : ∀ ω t, t ∉ Set.Icc (sInf ((fun s => B s ω) '' Set.Icc 0 T))
        (sSup ((fun s => B s ω) '' Set.Icc 0 T)) → Z t ω = 0)
    (hT : 0 < T) (ω : Ω) (x : ℝ) (hx : ∀ s ∈ Set.Icc 0 T, |B s ω| ≤ x) :
    ∫ t in Set.Icc (-x) x, Z t ω = ∫ t, Z t ω := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  apply hs
  intro hmem
  apply ht
  have hne : ((fun s => B s ω) '' Set.Icc 0 T).Nonempty :=
    ⟨B 0 ω, 0, Set.left_mem_Icc.2 hT.le, rfl⟩
  have hup : sSup ((fun s => B s ω) '' Set.Icc 0 T) ≤ x := by
    apply csSup_le hne
    rintro _ ⟨s, hs', rfl⟩
    exact (le_abs_self _).trans (hx s hs')
  have hlo : -x ≤ sInf ((fun s => B s ω) '' Set.Icc 0 T) := by
    apply le_csInf hne
    rintro _ ⟨s, hs', rfl⟩
    have := hx s hs'
    have := neg_abs_le (B s ω)
    linarith
  exact ⟨hlo.trans hmem.1, hmem.2.trans hup⟩

lemma close_aux {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : BoundedContinuousFunction ℝ ℝ) (S U : Ω → ℝ) (hS : Measurable S) (hU : Measurable U)
    (D : Set Ω) (hD : MeasurableSet D) (hag : ∀ ω, ω ∉ D → S ω = U ω) :
    |(∫ ω, f (S ω) ∂P) - ∫ ω, f (U ω) ∂P| ≤ 2 * ‖f‖ * (P D).toReal := by
  have h1 : Integrable (fun ω => f (S ω)) P :=
    f.continuous.measurable.comp hS |>.aestronglyMeasurable |> fun h =>
      Integrable.of_bound h ‖f‖ (Eventually.of_forall fun ω => by
        simpa using f.norm_coe_le_norm (S ω))
  have h2 : Integrable (fun ω => f (U ω)) P :=
    f.continuous.measurable.comp hU |>.aestronglyMeasurable |> fun h =>
      Integrable.of_bound h ‖f‖ (Eventually.of_forall fun ω => by
        simpa using f.norm_coe_le_norm (U ω))
  rw [← integral_sub h1 h2]
  have hg : Integrable (D.indicator (fun _ => 2 * ‖f‖)) P :=
    (integrable_const (2 * ‖f‖)).indicator hD
  have := norm_integral_le_of_norm_le hg (f := fun ω => f (S ω) - f (U ω))
    (Eventually.of_forall fun ω => by
      by_cases h : ω ∈ D
      · rw [Set.indicator_of_mem h]
        have a := f.norm_coe_le_norm (S ω)
        have b := f.norm_coe_le_norm (U ω)
        calc ‖f (S ω) - f (U ω)‖ ≤ ‖f (S ω)‖ + ‖f (U ω)‖ := norm_sub_le _ _
          _ ≤ 2 * ‖f‖ := by linarith
      · rw [Set.indicator_of_notMem h, hag ω h, sub_self]; simp)
  rw [Real.norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  rw [integral_indicator hD]
  rw [setIntegral_const, smul_eq_mul, mul_comm]
  rfl

lemma tri_aux (p q r s : ℝ) : |p - s| ≤ |p - q| + |q - r| + |r - s| := by
  have h1 := abs_sub_le p q s
  have h2 := abs_sub_le q r s
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_178664.main := by
  intro Ω _ P _ T hT B hBc hBm X Y hXm hXc hX0 hXs hYm hYc hYs h f
  have mX : ∀ n s, Measurable (fun ω => ∫ t in s, X n t ω) := fun n s => meas_int (X n) (hXm n) s
  have mY : ∀ s, Measurable (fun ω => ∫ t in s, Y t ω) := fun s => meas_int Y hYm s
  have mX' : ∀ n, Measurable (fun ω => ∫ t, X n t ω) := fun n => by
    have := meas_int (X n) (hXm n) Set.univ
    simpa using this
  have mY' : Measurable (fun ω => ∫ t, Y t ω) := by
    have := meas_int Y hYm Set.univ
    simpa using this
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hK : 0 < 4 * ‖f‖ + 1 := by positivity
  obtain ⟨x, hx0, D, hDm, hDP, hDx⟩ := tight_aux P T hT B hBc hBm (ε / (2 * (4 * ‖f‖ + 1)))
    (by positivity)
  have hPD : (P D).toReal ≤ ε / (2 * (4 * ‖f‖ + 1)) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hDP
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hlim := Metric.tendsto_atTop.1 (h x hx0 f) (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := hlim
  refine ⟨N, fun n hn => ?_⟩
  have a1 := close_aux P f _ _ (mX' n) (mX n (Set.Icc (-x) x)) D hDm (fun ω hω =>
    (agree_aux T B (X n) (hXs n) hT ω x (hDx ω hω)).symm)
  have a2 := close_aux P f _ _ (mY (Set.Icc (-x) x)) mY' D hDm (fun ω hω =>
    (agree_aux T B Y hYs hT ω x (hDx ω hω)))
  have a3 := hN n hn
  rw [Real.dist_eq] at a3 ⊢
  have hf0 : 0 ≤ ‖f‖ := norm_nonneg f
  have hP0 : 0 ≤ (P D).toReal := ENNReal.toReal_nonneg
  have hb : 4 * ‖f‖ * (P D).toReal < ε / 2 := by
    have : 4 * ‖f‖ * (P D).toReal ≤ (4 * ‖f‖) * (ε / (2 * (4 * ‖f‖ + 1))) :=
      mul_le_mul_of_nonneg_left hPD (by positivity)
    have h2 : (4 * ‖f‖) * (ε / (2 * (4 * ‖f‖ + 1))) < ε / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  calc |(∫ ω, f (∫ t, X n t ω) ∂P) - ∫ ω, f (∫ t, Y t ω) ∂P|
      ≤ |(∫ ω, f (∫ t, X n t ω) ∂P) - ∫ ω, f (∫ t in Set.Icc (-x) x, X n t ω) ∂P|
        + |(∫ ω, f (∫ t in Set.Icc (-x) x, X n t ω) ∂P)
            - ∫ ω, f (∫ t in Set.Icc (-x) x, Y t ω) ∂P|
        + |(∫ ω, f (∫ t in Set.Icc (-x) x, Y t ω) ∂P) - ∫ ω, f (∫ t, Y t ω) ∂P| := by
        exact tri_aux _ _ _ _
    _ < ε := by linarith
