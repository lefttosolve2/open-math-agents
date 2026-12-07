import OMAReductions.R_mo_225299_R1

-- Step mo-225299.R1.H3: hypothesis H3 of reduction mo-225299.R1
-- Credit: @emirhanbakir

open Filter MeasureTheory ProbabilityTheory Set Real
open OMA.S_mo_225299
open scoped ENNReal Topology

namespace OMA_mo_225299_R1_H3

/-! ### 1. Path uniqueness for the unary tree (`d = 1`) -/

private def pathEdge (k : ℕ) : Edge 1 :=
  ⟨List.replicate (k + 1) 0, by simp⟩

private lemma pathEdge_injective : Function.Injective pathEdge := by
  intro a b h
  have hlen := congrArg (fun e : Edge 1 => e.val.length) h
  simp [pathEdge] at hlen
  exact hlen

private lemma list_fin_one_eq_replicate (w : List (Fin 1)) :
    w = List.replicate w.length 0 := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    rw [Fin.eq_zero a]
    simp only [List.length_cons, List.replicate_succ]
    exact congrArg (List.cons 0) ih

private lemma edge_one_eq_pathEdge (e : Edge 1) :
    e = pathEdge (e.val.length - 1) := by
  apply Subtype.ext
  have hpos : 0 < e.val.length := List.length_pos_iff.mpr e.property
  dsimp [pathEdge]
  rw [Nat.sub_add_cancel hpos]
  exact list_fin_one_eq_replicate e.val

private lemma dropLast_replicate_succ (k : ℕ) :
    (List.replicate (k + 1) (0 : Fin 1)).dropLast = List.replicate k 0 := by
  rw [List.dropLast_eq_take, List.length_replicate, Nat.add_sub_cancel, List.take_replicate]
  simp

private def pathTree (n : ℕ) : Finset (Edge 1) :=
  (Finset.range n).image pathEdge

private lemma pathTree_card (n : ℕ) : (pathTree n).card = n := by
  rw [pathTree, Finset.card_image_of_injective _ pathEdge_injective, Finset.card_range]

private lemma pathTree_rooted (n : ℕ) : Rooted (pathTree n) := by
  intro e he hne
  rcases Finset.mem_image.mp he with ⟨k, hk, rfl⟩
  have hdl : (pathEdge k).val.dropLast = List.replicate k 0 := dropLast_replicate_succ k
  cases k with
  | zero =>
    simp [hdl] at hne
  | succ k' =>
    have heq : (⟨(pathEdge (k' + 1)).val.dropLast, hne⟩ : Edge 1) = pathEdge k' := by
      apply Subtype.ext
      exact hdl
    rw [heq]
    exact Finset.mem_image.mpr ⟨k', Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), rfl⟩

private lemma rooted_downward {T : Finset (Edge 1)} (hT : Rooted T) :
    ∀ k : ℕ, pathEdge k ∈ T → ∀ j ≤ k, pathEdge j ∈ T := by
  intro k
  induction k with
  | zero =>
    intro hk j hj
    obtain rfl : j = 0 := by omega
    exact hk
  | succ k ih =>
    intro hk j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact hk
    · have hne : (pathEdge (k + 1)).val.dropLast ≠ [] := by
        dsimp [pathEdge]
        rw [dropLast_replicate_succ (k + 1)]
        simp
      have hmem : (⟨(pathEdge (k + 1)).val.dropLast, hne⟩ : Edge 1) ∈ T := hT _ hk hne
      have heq : (⟨(pathEdge (k + 1)).val.dropLast, hne⟩ : Edge 1) = pathEdge k := by
        apply Subtype.ext
        exact dropLast_replicate_succ (k + 1)
      rw [heq] at hmem
      exact ih hmem j (by omega)

private lemma rooted_eq_pathTree {T : Finset (Edge 1)} {n : ℕ}
    (hcard : T.card = n) (hT : Rooted T) : T = pathTree n := by
  have hsub : T ⊆ pathTree n := by
    intro e he
    have heq := edge_one_eq_pathEdge e
    set k := e.val.length - 1
    rw [heq] at he ⊢
    by_contra hnot
    have hk : n ≤ k := by
      by_contra hlt
      exact hnot (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)
    have hsub' : pathTree (k + 1) ⊆ T := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      exact rooted_downward hT k he j (by have := Finset.mem_range.mp hj; omega)
    have hle := Finset.card_le_card hsub'
    rw [pathTree_card, hcard] at hle
    omega
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard, pathTree_card])

private lemma minAverage_eq_path_avg {Ω : Type*} (weight : Edge 1 → Ω → ℝ) (n : ℕ) (ω : Ω) :
    minAverage weight n ω = (∑ k ∈ Finset.range n, weight (pathEdge k) ω) / (n : ℝ) := by
  unfold minAverage
  have hset : {x | ∃ T : Finset (Edge 1), T.card = n ∧ Rooted T ∧
      x = (∑ e ∈ T, weight e ω) / (n : ℝ)} =
      {(∑ k ∈ Finset.range n, weight (pathEdge k) ω) / (n : ℝ)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨T, hcard, hroot, rfl⟩
      rw [rooted_eq_pathTree hcard hroot, pathTree,
        Finset.sum_image (fun a _ b _ h => pathEdge_injective h)]
    · rintro rfl
      refine ⟨pathTree n, pathTree_card n, pathTree_rooted n, ?_⟩
      rw [pathTree, Finset.sum_image (fun a _ b _ h => pathEdge_injective h)]
  rw [hset, csInf_singleton]

/-! ### 2. Exact Gamma(n, 1) distribution of i.i.d. Exp(1) partial sums -/

private lemma measurable_gammaPDF (a r : ℝ) : Measurable (gammaPDF a r) :=
  (measurable_gammaPDFReal a r).ennreal_ofReal

private lemma gammaPDF_nat_succ_eq (m : ℕ) (x : ℝ) :
    gammaPDF ((m + 1 : ℕ) : ℝ) 1 x =
      ENNReal.ofReal (if 0 ≤ x then (1 / (m.factorial : ℝ)) * x ^ m * exp (-x) else 0) := by
  rw [gammaPDF_eq]
  congr 1
  split_ifs with hx
  · rw [one_rpow, Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial,
      add_sub_cancel_right, rpow_natCast, one_mul]
  · rfl

private lemma gammaPDF_one_one_eq (x : ℝ) :
    gammaPDF 1 1 x = ENNReal.ofReal (if 0 ≤ x then exp (-x) else 0) := by
  simpa using gammaPDF_nat_succ_eq 0 x

private lemma lintegral_Icc_ofReal_pow (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ x in Icc (0 : ℝ) t, ENNReal.ofReal (x ^ m) ∂volume =
      ENNReal.ofReal (t ^ (m + 1) / (m + 1 : ℝ)) := by
  have hint : IntegrableOn (fun x : ℝ => x ^ m) (Icc 0 t) volume :=
    (continuous_pow m).continuousOn.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht, integral_pow]
    simp [zero_pow (Nat.succ_ne_zero m)]
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact pow_nonneg hx.1 m

private lemma gammaPDF_conv_exp (m : ℕ) (t : ℝ) :
    ∫⁻ x, gammaPDF ((m + 1 : ℕ) : ℝ) 1 x * gammaPDF 1 1 (t - x) ∂volume =
      gammaPDF ((m + 2 : ℕ) : ℝ) 1 t := by
  by_cases ht : 0 ≤ t
  · have hzero : ∀ x, x ∉ Icc 0 t →
        gammaPDF ((m + 1 : ℕ) : ℝ) 1 x * gammaPDF 1 1 (t - x) = 0 := by
      intro x hx
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · rw [gammaPDF_of_neg hx, zero_mul]
      · rw [gammaPDF_of_neg (x := t - x) (by linarith), mul_zero]
    rw [← setLIntegral_eq_of_support_subset (s := Icc 0 t)]
    · have hcongr : ∀ x ∈ Icc 0 t,
          gammaPDF ((m + 1 : ℕ) : ℝ) 1 x * gammaPDF 1 1 (t - x) =
            ENNReal.ofReal ((1 / (m.factorial : ℝ)) * exp (-t)) * ENNReal.ofReal (x ^ m) := by
        intro x hx
        have hx0 : 0 ≤ x := hx.1
        rw [gammaPDF_nat_succ_eq, gammaPDF_one_one_eq, if_pos hx0, if_pos (by linarith [hx.2])]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hexp : exp (-x) * exp (-(t - x)) = exp (-t) := by
          rw [← exp_add]; congr 1; ring
        calc (1 / (m.factorial : ℝ)) * x ^ m * exp (-x) * exp (-(t - x))
            = (1 / (m.factorial : ℝ)) * x ^ m * (exp (-x) * exp (-(t - x))) := by ring
          _ = (1 / (m.factorial : ℝ)) * x ^ m * exp (-t) := by rw [hexp]
          _ = (1 / (m.factorial : ℝ)) * exp (-t) * x ^ m := by ring
      rw [setLIntegral_congr_fun measurableSet_Icc hcongr]
      rw [lintegral_const_mul _ (by fun_prop)]
      rw [lintegral_Icc_ofReal_pow m ht]
      rw [← ENNReal.ofReal_mul (by positivity)]
      rw [gammaPDF_nat_succ_eq (m + 1) t, if_pos ht]
      congr 1
      rw [Nat.factorial_succ]
      push_cast
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    · intro x hx
      by_contra hnot
      exact hx (hzero x hnot)
  · have ht' : t < 0 := not_le.mp ht
    rw [gammaPDF_of_neg ht']
    have hzero : ∀ x, gammaPDF ((m + 1 : ℕ) : ℝ) 1 x * gammaPDF 1 1 (t - x) = 0 := by
      intro x
      by_cases hx : x < 0
      · rw [gammaPDF_of_neg hx, zero_mul]
      · rw [gammaPDF_of_neg (x := t - x) (by linarith), mul_zero]
    simp_rw [hzero]
    exact lintegral_zero

private lemma map_add_gammaMeasure_expMeasure (m : ℕ) :
    Measure.map (fun p : ℝ × ℝ => p.1 + p.2)
      ((gammaMeasure ((m + 1 : ℕ) : ℝ) 1).prod (expMeasure 1)) =
      gammaMeasure ((m + 2 : ℕ) : ℝ) 1 := by
  have : IsProbabilityMeasure (gammaMeasure ((m + 1 : ℕ) : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
  have : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  ext A hA
  have hmeas_add : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
  rw [Measure.map_apply hmeas_add hA]
  rw [← lintegral_indicator_one (hmeas_add hA)]
  have hind : ∀ p : ℝ × ℝ,
      ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' A).indicator (1 : ℝ × ℝ → ℝ≥0∞) p =
        A.indicator (1 : ℝ → ℝ≥0∞) (p.1 + p.2) := by
    intro p
    by_cases hp : p.1 + p.2 ∈ A <;> simp [Set.indicator, hp]
  simp_rw [hind]
  have hmeas_ind : Measurable (fun p : ℝ × ℝ => A.indicator (1 : ℝ → ℝ≥0∞) (p.1 + p.2)) :=
    (measurable_const.indicator hA).comp hmeas_add
  rw [lintegral_prod _ hmeas_ind.aemeasurable]
  have hstep1 : ∀ x : ℝ,
      ∫⁻ y, A.indicator (1 : ℝ → ℝ≥0∞) (x + y) ∂(expMeasure 1) =
        ∫⁻ t, gammaPDF 1 1 (t - x) * A.indicator (1 : ℝ → ℝ≥0∞) t ∂volume := by
    intro x
    have hmf : Measurable (fun y : ℝ => A.indicator (1 : ℝ → ℝ≥0∞) (x + y)) :=
      (measurable_const.indicator hA).comp (measurable_const_add x)
    rw [expMeasure, gammaMeasure,
      lintegral_withDensity_eq_lintegral_mul volume (measurable_gammaPDF 1 1) hmf]
    have hshift := lintegral_add_left_eq_self (μ := volume)
      (fun t => gammaPDF 1 1 (t - x) * A.indicator (1 : ℝ → ℝ≥0∞) t) x
    simpa [add_sub_cancel_left] using hshift
  simp_rw [hstep1]
  have hmeas_inner : Measurable (fun x : ℝ =>
      ∫⁻ t, gammaPDF 1 1 (t - x) * A.indicator (1 : ℝ → ℝ≥0∞) t ∂volume) := by
    have h1 : Measurable (fun p : ℝ × ℝ => gammaPDF 1 1 (p.2 - p.1)) :=
      (measurable_gammaPDF 1 1).comp (measurable_snd.sub measurable_fst)
    have h2 : Measurable (fun p : ℝ × ℝ => A.indicator (1 : ℝ → ℝ≥0∞) p.2) :=
      (measurable_const.indicator hA).comp measurable_snd
    exact Measurable.lintegral_prod_right'
      (f := fun p : ℝ × ℝ => gammaPDF 1 1 (p.2 - p.1) * A.indicator (1 : ℝ → ℝ≥0∞) p.2)
      (h1.mul h2)
  rw [gammaMeasure,
    lintegral_withDensity_eq_lintegral_mul volume (measurable_gammaPDF ((m + 1 : ℕ) : ℝ) 1) hmeas_inner]
  have hpull : ∀ x : ℝ,
      gammaPDF ((m + 1 : ℕ) : ℝ) 1 x *
          ∫⁻ t, gammaPDF 1 1 (t - x) * A.indicator (1 : ℝ → ℝ≥0∞) t ∂volume =
        ∫⁻ t, gammaPDF ((m + 1 : ℕ) : ℝ) 1 x * gammaPDF 1 1 (t - x) *
          A.indicator (1 : ℝ → ℝ≥0∞) t ∂volume := by
    intro x
    rw [← lintegral_const_mul _ (by
      have h1 : Measurable (fun t : ℝ => gammaPDF 1 1 (t - x)) :=
        (measurable_gammaPDF 1 1).comp (measurable_id.sub measurable_const)
      exact h1.mul (measurable_const.indicator hA))]
    refine lintegral_congr fun t => (mul_assoc _ _ _).symm
  rw [show (∫⁻ x, (gammaPDF ((m + 1 : ℕ) : ℝ) 1 * fun x =>
      ∫⁻ t, gammaPDF 1 1 (t - x) * A.indicator (1 : ℝ → ℝ≥0∞) t ∂volume) x ∂volume) =
      ∫⁻ x, ∫⁻ t, gammaPDF ((m + 1 : ℕ) : ℝ) 1 x * gammaPDF 1 1 (t - x) *
        A.indicator (1 : ℝ → ℝ≥0∞) t ∂volume ∂volume from lintegral_congr hpull]
  have hmeas_prod : Measurable (fun p : ℝ × ℝ =>
      gammaPDF ((m + 1 : ℕ) : ℝ) 1 p.1 * gammaPDF 1 1 (p.2 - p.1) *
        A.indicator (1 : ℝ → ℝ≥0∞) p.2) := by
    have h1 : Measurable (fun p : ℝ × ℝ => gammaPDF ((m + 1 : ℕ) : ℝ) 1 p.1) :=
      ((measurable_gammaPDFReal _ 1).ennreal_ofReal).comp measurable_fst
    have h2 : Measurable (fun p : ℝ × ℝ => gammaPDF 1 1 (p.2 - p.1)) :=
      ((measurable_gammaPDFReal 1 1).ennreal_ofReal).comp (measurable_snd.sub measurable_fst)
    have h3 : Measurable (fun p : ℝ × ℝ => A.indicator (1 : ℝ → ℝ≥0∞) p.2) :=
      (measurable_const.indicator hA).comp measurable_snd
    exact (h1.mul h2).mul h3
  rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
  have hpull2 : ∀ t : ℝ,
      ∫⁻ x, gammaPDF ((m + 1 : ℕ) : ℝ) 1 x * gammaPDF 1 1 (t - x) *
          A.indicator (1 : ℝ → ℝ≥0∞) t ∂volume =
        gammaPDF ((m + 2 : ℕ) : ℝ) 1 t * A.indicator (1 : ℝ → ℝ≥0∞) t := by
    intro t
    rw [lintegral_mul_const _ (by
      have h1 : Measurable (fun x : ℝ => gammaPDF ((m + 1 : ℕ) : ℝ) 1 x) :=
        (measurable_gammaPDFReal _ 1).ennreal_ofReal
      have h2 : Measurable (fun x : ℝ => gammaPDF 1 1 (t - x)) :=
        ((measurable_gammaPDFReal 1 1).ennreal_ofReal).comp (measurable_const.sub measurable_id)
      exact h1.mul h2)]
    rw [gammaPDF_conv_exp]
  simp_rw [hpull2]
  rw [gammaMeasure, withDensity_apply _ hA, ← lintegral_indicator hA]
  congr 1
  ext t
  by_cases ht : t ∈ A <;> simp [Set.indicator, ht]

private lemma map_pathSum_eq_gammaMeasure {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (weight : Edge 1 → Ω → ℝ)
    (hi : iIndepFun weight μ)
    (hw : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure 1) :
    ∀ m : ℕ, Measure.map (fun ω => ∑ k ∈ Finset.range (m + 1), weight (pathEdge k) ω) μ =
      gammaMeasure ((m + 1 : ℕ) : ℝ) 1 := by
  have hi' : iIndepFun (fun k ω => weight (pathEdge k) ω) μ := hi.precomp pathEdge_injective
  have hmeas : ∀ k, Measurable (fun ω => weight (pathEdge k) ω) := fun k => (hw (pathEdge k)).1
  intro m
  induction m with
  | zero =>
    simpa [expMeasure] using (hw (pathEdge 0)).2
  | succ m ih =>
    have hsum : (fun ω => ∑ k ∈ Finset.range (m + 2), weight (pathEdge k) ω) =
        (fun p : ℝ × ℝ => p.1 + p.2) ∘
          (fun ω => (∑ k ∈ Finset.range (m + 1), weight (pathEdge k) ω,
            weight (pathEdge (m + 1)) ω)) := by
      ext ω
      simp [Finset.sum_range_succ]
    have hindep : IndepFun (fun ω => ∑ k ∈ Finset.range (m + 1), weight (pathEdge k) ω)
        (fun ω => weight (pathEdge (m + 1)) ω) μ := by
      have hnot : m + 1 ∉ Finset.range (m + 1) := by simp
      have hraw := hi'.indepFun_finsetSum_of_notMem hmeas hnot
      have hfun : (∑ k ∈ Finset.range (m + 1), fun ω => weight (pathEdge k) ω) =
          (fun ω => ∑ k ∈ Finset.range (m + 1), weight (pathEdge k) ω) := by
        ext ω; simp [Finset.sum_apply]
      rwa [hfun] at hraw
    have hmeas1 : Measurable (fun ω => ∑ k ∈ Finset.range (m + 1), weight (pathEdge k) ω) :=
      Finset.measurable_sum _ (fun k _ => hmeas k)
    have hmeas2 : Measurable (fun ω => weight (pathEdge (m + 1)) ω) := hmeas (m + 1)
    have hpair : Measure.map (fun ω => (∑ k ∈ Finset.range (m + 1), weight (pathEdge k) ω,
        weight (pathEdge (m + 1)) ω)) μ =
        (Measure.map (fun ω => ∑ k ∈ Finset.range (m + 1), weight (pathEdge k) ω) μ).prod
          (Measure.map (fun ω => weight (pathEdge (m + 1)) ω) μ) :=
      (indepFun_iff_map_prod_eq_prod_map_map hmeas1.aemeasurable hmeas2.aemeasurable).mp hindep
    have hadd_meas : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
    rw [hsum, ← Measure.map_map hadd_meas (hmeas1.prodMk hmeas2),
      hpair, ih, (hw (pathEdge (m + 1))).2, map_add_gammaMeasure_expMeasure]

/-! ### 3. Elementary analytic inequalities -/

private lemma factorial_le_pow_mul_exp (n : ℕ) (hn : 1 ≤ n) :
    ((n - 1).factorial : ℝ) ≤ (n : ℝ) ^ n * exp (1 - (n : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hlog : log (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ≤
        ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hratio : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) - 1 =
        -(1 / ((m + 2 : ℕ) : ℝ)) := by
      push_cast; field_simp; ring
    rw [hratio] at hlog
    have hlog2 : 1 ≤ ((m + 2 : ℕ) : ℝ) * log (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
      have hpos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have hneg : log (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) =
          -log (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      rw [hneg]
      have h1 : 1 / ((m + 2 : ℕ) : ℝ) ≤ -log (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) := by
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
      rwa [mul_one_div_cancel hpos.ne'] at h2
    have hexp_le : exp 1 ≤ (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 2) := by
      have := Real.exp_le_exp.mpr hlog2
      rw [← Real.log_pow, Real.exp_log (by positivity)] at this
      exact this
    have hstep : ((m + 1 : ℕ) : ℝ) ^ (m + 2) * exp (1 - ((m + 1 : ℕ) : ℝ)) ≤
        ((m + 2 : ℕ) : ℝ) ^ (m + 2) * exp (1 - ((m + 2 : ℕ) : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hexp_le
        (show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ (m + 2) * exp (1 - ((m + 2 : ℕ) : ℝ)) by positivity)
      have hlhs : exp 1 * (((m + 1 : ℕ) : ℝ) ^ (m + 2) * exp (1 - ((m + 2 : ℕ) : ℝ))) =
          ((m + 1 : ℕ) : ℝ) ^ (m + 2) * exp (1 - ((m + 1 : ℕ) : ℝ)) := by
        have hexp : exp 1 * exp (1 - ((m + 2 : ℕ) : ℝ)) = exp (1 - ((m + 1 : ℕ) : ℝ)) := by
          rw [← exp_add]; congr 1; push_cast; ring
        calc exp 1 * (((m + 1 : ℕ) : ℝ) ^ (m + 2) * exp (1 - ((m + 2 : ℕ) : ℝ)))
            = ((m + 1 : ℕ) : ℝ) ^ (m + 2) * (exp 1 * exp (1 - ((m + 2 : ℕ) : ℝ))) := by ring
          _ = ((m + 1 : ℕ) : ℝ) ^ (m + 2) * exp (1 - ((m + 1 : ℕ) : ℝ)) := by rw [hexp]
      have hrhs : (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 2) *
          (((m + 1 : ℕ) : ℝ) ^ (m + 2) * exp (1 - ((m + 2 : ℕ) : ℝ))) =
          ((m + 2 : ℕ) : ℝ) ^ (m + 2) * exp (1 - ((m + 2 : ℕ) : ℝ)) := by
        rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      linarith
    have hfact : (((m + 1 + 1 - 1).factorial : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (((m + 1 - 1).factorial : ℕ) : ℝ) := by
      simp only [Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast; ring
    calc (((m + 1 + 1 - 1).factorial : ℕ) : ℝ)
        = ((m + 1 : ℕ) : ℝ) * (((m + 1 - 1).factorial : ℕ) : ℝ) := hfact
      _ ≤ ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ (m + 1) * exp (1 - ((m + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((m + 1 : ℕ) : ℝ) ^ (m + 2) * exp (1 - ((m + 1 : ℕ) : ℝ)) := by rw [← mul_assoc, ← pow_succ']
      _ ≤ ((m + 2 : ℕ) : ℝ) ^ (m + 2) * exp (1 - ((m + 2 : ℕ) : ℝ)) := hstep

private lemma pow_mul_exp_mono_left {k : ℕ} {u v : ℝ}
    (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ (k : ℝ)) :
    u ^ k * exp (-u) ≤ v ^ k * exp (-v) := by
  have hvpos : 0 < v := hu.trans_le huv
  have hlog : log (u / v) ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hu hvpos)
  have h1 : 1 - u / v ≤ log (v / u) := by
    have : log (v / u) = -log (u / v) := by rw [← Real.log_inv, inv_div]
    linarith
  have h2 : v - u ≤ (k : ℝ) * log (v / u) := by
    have hnonneg : 0 ≤ 1 - u / v := by
      rw [sub_nonneg, div_le_one hvpos]; exact huv
    have hvu : v - u = v * (1 - u / v) := by field_simp
    calc v - u = v * (1 - u / v) := hvu
      _ ≤ (k : ℝ) * (1 - u / v) := mul_le_mul_of_nonneg_right hv hnonneg
      _ ≤ (k : ℝ) * log (v / u) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
  have h3 : exp (v - u) ≤ (v / u) ^ k := by
    have := Real.exp_le_exp.mpr h2
    rw [← Real.log_pow, Real.exp_log (by positivity)] at this
    exact this
  rw [div_pow] at h3
  have h4 := (le_div_iff₀ (pow_pos hu k)).mp h3
  have h5 := mul_le_mul_of_nonneg_right h4 (exp_pos (-v)).le
  have hexp : exp (v - u) * exp (-v) = exp (-u) := by rw [← exp_add]; congr 1; ring
  calc u ^ k * exp (-u) = exp (v - u) * u ^ k * exp (-v) := by rw [← hexp]; ring
    _ ≤ v ^ k * exp (-v) := h5

private lemma pow_mul_exp_anti_right {k : ℕ} {u v : ℝ}
    (hu : 0 < u) (hku : (k : ℝ) ≤ u) (huv : u ≤ v) :
    v ^ k * exp (-v) ≤ u ^ k * exp (-u) := by
  have hvpos : 0 < v := hu.trans_le huv
  have hlog : log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hvpos hu)
  have h1 : (k : ℝ) * log (v / u) ≤ v - u := by
    have hnonneg : 0 ≤ v / u - 1 := by
      rw [sub_nonneg, one_le_div hu]; exact huv
    have hvu : u * (v / u - 1) = v - u := by field_simp
    calc (k : ℝ) * log (v / u)
        ≤ (k : ℝ) * (v / u - 1) := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)
      _ ≤ u * (v / u - 1) := mul_le_mul_of_nonneg_right hku hnonneg
      _ = v - u := hvu
  have h2 : (v / u) ^ k ≤ exp (v - u) := by
    have := Real.exp_le_exp.mpr h1
    rwa [← Real.log_pow, Real.exp_log (by positivity)] at this
  rw [div_pow] at h2
  have h3 := (div_le_iff₀ (pow_pos hu k)).mp h2
  have h4 := mul_le_mul_of_nonneg_right h3 (exp_pos (-v)).le
  have hexp : exp (v - u) * exp (-v) = exp (-u) := by rw [← exp_add]; congr 1; ring
  calc v ^ k * exp (-v)
      ≤ exp (v - u) * u ^ k * exp (-v) := h4
    _ = u ^ k * exp (-u) := by rw [← hexp]; ring

/-! ### 4. Gamma tail upper and lower bounds -/

private lemma gammaPDF_le_tilted {n : ℕ} (hn : 1 ≤ n) {x t : ℝ} (hx : 0 < x)
    (hsign : 0 ≤ (1 / x - 1) * ((n : ℝ) * x - t)) :
    gammaPDF (n : ℝ) 1 t ≤
      ENNReal.ofReal (exp (-(n : ℝ) * (x - 1 - log x))) * gammaPDF (n : ℝ) (1 / x) t := by
  by_cases ht : 0 ≤ t
  · rw [gammaPDF_of_nonneg ht, gammaPDF_of_nonneg ht, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hJ : exp (-(n : ℝ) * (x - 1 - log x)) * (1 / x) ^ (n : ℝ) = exp ((n : ℝ) * (1 - x)) := by
      have hpow : (1 / x) ^ (n : ℝ) = exp (-(n : ℝ) * log x) := by
        rw [one_div, inv_rpow hx.le, rpow_def_of_pos hx, ← exp_neg]
        congr 1; ring
      rw [hpow, ← exp_add]
      congr 1; ring
    have hexp_ge : exp (-t) ≤ exp ((n : ℝ) * (1 - x)) * exp (-((1 / x) * t)) := by
      rw [← exp_add, Real.exp_le_exp]
      have hid : (n : ℝ) * (1 - x) + -((1 / x) * t) - (-t) = (1 / x - 1) * ((n : ℝ) * x - t) := by
        field_simp; ring
      linarith
    have hGamma : 0 < Real.Gamma (n : ℝ) := Real.Gamma_pos_of_pos (by positivity)
    have hrpow : 0 ≤ t ^ ((n : ℝ) - 1) := rpow_nonneg ht _
    calc (1 : ℝ) ^ (n : ℝ) / Real.Gamma (n : ℝ) * t ^ ((n : ℝ) - 1) * exp (-((1 : ℝ) * t))
        = (1 / Real.Gamma (n : ℝ) * t ^ ((n : ℝ) - 1)) * exp (-t) := by rw [one_rpow, one_mul]
      _ ≤ (1 / Real.Gamma (n : ℝ) * t ^ ((n : ℝ) - 1)) *
            (exp ((n : ℝ) * (1 - x)) * exp (-((1 / x) * t))) :=
          mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      _ = exp (-(n : ℝ) * (x - 1 - log x)) *
            ((1 / x) ^ (n : ℝ) / Real.Gamma (n : ℝ) * t ^ ((n : ℝ) - 1) *
              exp (-((1 / x) * t))) := by
          rw [← hJ]; ring
  · rw [gammaPDF_of_neg (not_le.mp ht)]
    exact bot_le

private lemma gammaMeasure_Iic_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (gammaMeasure (n : ℝ) 1).real (Iic ((n : ℝ) * x)) ≤
      exp (-(n : ℝ) * (x - 1 - log x)) := by
  have hle : gammaMeasure (n : ℝ) 1 (Iic ((n : ℝ) * x)) ≤
      ENNReal.ofReal (exp (-(n : ℝ) * (x - 1 - log x))) := by
    rw [gammaMeasure, withDensity_apply _ measurableSet_Iic]
    calc ∫⁻ t in Iic ((n : ℝ) * x), gammaPDF (n : ℝ) 1 t ∂volume
        ≤ ∫⁻ t in Iic ((n : ℝ) * x),
            ENNReal.ofReal (exp (-(n : ℝ) * (x - 1 - log x))) * gammaPDF (n : ℝ) (1 / x) t ∂volume := by
          refine setLIntegral_mono' measurableSet_Iic fun t ht => ?_
          refine gammaPDF_le_tilted hn hx0 ?_
          have h1 : 0 ≤ 1 / x - 1 := by rw [sub_nonneg, one_le_div hx0]; exact hx1.le
          have h2 : 0 ≤ (n : ℝ) * x - t := sub_nonneg.mpr ht
          exact mul_nonneg h1 h2
      _ ≤ ∫⁻ t, ENNReal.ofReal (exp (-(n : ℝ) * (x - 1 - log x))) * gammaPDF (n : ℝ) (1 / x) t ∂volume :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (exp (-(n : ℝ) * (x - 1 - log x))) *
            ∫⁻ t, gammaPDF (n : ℝ) (1 / x) t ∂volume :=
          lintegral_const_mul _ (measurable_gammaPDF (n : ℝ) (1 / x))
      _ = ENNReal.ofReal (exp (-(n : ℝ) * (x - 1 - log x))) := by
          rw [lintegral_gammaPDF_eq_one (by positivity) (by positivity), mul_one]
  rw [measureReal_def]
  exact (ENNReal.toReal_le_of_le_ofReal (exp_pos _).le hle)

private lemma gammaMeasure_Ici_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx1 : 1 < x) :
    (gammaMeasure (n : ℝ) 1).real (Ici ((n : ℝ) * x)) ≤
      exp (-(n : ℝ) * (x - 1 - log x)) := by
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hle : gammaMeasure (n : ℝ) 1 (Ici ((n : ℝ) * x)) ≤
      ENNReal.ofReal (exp (-(n : ℝ) * (x - 1 - log x))) := by
    rw [gammaMeasure, withDensity_apply _ measurableSet_Ici]
    calc ∫⁻ t in Ici ((n : ℝ) * x), gammaPDF (n : ℝ) 1 t ∂volume
        ≤ ∫⁻ t in Ici ((n : ℝ) * x),
            ENNReal.ofReal (exp (-(n : ℝ) * (x - 1 - log x))) * gammaPDF (n : ℝ) (1 / x) t ∂volume := by
          refine setLIntegral_mono' measurableSet_Ici fun t ht => ?_
          refine gammaPDF_le_tilted hn hx0 ?_
          have h1 : 1 / x - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hx0]; exact hx1.le
          have h2 : (n : ℝ) * x - t ≤ 0 := sub_nonpos.mpr ht
          exact mul_nonneg_of_nonpos_of_nonpos h1 h2
      _ ≤ ∫⁻ t, ENNReal.ofReal (exp (-(n : ℝ) * (x - 1 - log x))) * gammaPDF (n : ℝ) (1 / x) t ∂volume :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (exp (-(n : ℝ) * (x - 1 - log x))) *
            ∫⁻ t, gammaPDF (n : ℝ) (1 / x) t ∂volume :=
          lintegral_const_mul _ (measurable_gammaPDF (n : ℝ) (1 / x))
      _ = ENNReal.ofReal (exp (-(n : ℝ) * (x - 1 - log x))) := by
          rw [lintegral_gammaPDF_eq_one (by positivity) (by positivity), mul_one]
  rw [measureReal_def]
  exact (ENNReal.toReal_le_of_le_ofReal (exp_pos _).le hle)

private lemma lower_const_bound {n : ℕ} (hn : 1 ≤ n) {y δ : ℝ} (hy : 0 < y) (hδ : 0 < δ) :
    δ / (exp 1 * y) * exp (-(n : ℝ) * (y - 1 - log y)) ≤
      (1 / ((n - 1).factorial : ℝ)) * ((n : ℝ) * y) ^ (n - 1) * exp (-((n : ℝ) * y)) *
        ((n : ℝ) * δ) := by
  have hfact := factorial_le_pow_mul_exp n hn
  have hfact_pos : 0 < ((n - 1).factorial : ℝ) := by positivity
  have hdiv : 1 / ((n : ℝ) ^ n * exp (1 - (n : ℝ))) ≤ 1 / ((n - 1).factorial : ℝ) :=
    one_div_le_one_div_of_le hfact_pos hfact
  have hpow_ny : ((n : ℝ) * y) ^ (n - 1) * ((n : ℝ) * δ) =
      (δ / y) * (n : ℝ) ^ n * y ^ n := by
    have hpow : ∀ a : ℝ, a ≠ 0 → a ^ (n - 1) * a = a ^ n := by
      intro a _
      rw [← pow_succ, Nat.sub_add_cancel hn]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [mul_pow]
    calc (n : ℝ) ^ (n - 1) * y ^ (n - 1) * ((n : ℝ) * δ)
        = ((n : ℝ) ^ (n - 1) * (n : ℝ)) * (y ^ (n - 1) * y) * (δ / y) := by
          field_simp
      _ = (n : ℝ) ^ n * y ^ n * (δ / y) := by
          rw [hpow (n : ℝ) hn0, hpow y hy.ne']
      _ = δ / y * (n : ℝ) ^ n * y ^ n := by ring
  have hyn : y ^ n = exp ((n : ℝ) * log y) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hy n)]
  have hexp_id : (1 / ((n : ℝ) ^ n * exp (1 - (n : ℝ)))) * ((δ / y) * (n : ℝ) ^ n * y ^ n) *
      exp (-((n : ℝ) * y)) =
      δ / (exp 1 * y) * exp (-(n : ℝ) * (y - 1 - log y)) := by
    rw [hyn]
    have h1 : exp (1 - (n : ℝ)) = exp 1 * exp (-(n : ℝ)) := by rw [sub_eq_add_neg, exp_add]
    have h2 : exp ((n : ℝ) * log y) * exp (-((n : ℝ) * y)) / exp (-(n : ℝ)) =
        exp (-(n : ℝ) * (y - 1 - log y)) := by
      rw [← exp_add, ← exp_sub]; congr 1; ring
    rw [h1]
    have hn_pow : (n : ℝ) ^ n ≠ 0 := by positivity
    have he1 : exp 1 ≠ 0 := (exp_pos 1).ne'
    have hen : exp (-(n : ℝ)) ≠ 0 := (exp_pos _).ne'
    calc 1 / ((n : ℝ) ^ n * (exp 1 * exp (-(n : ℝ)))) * (δ / y * (n : ℝ) ^ n * exp ((n : ℝ) * log y)) *
          exp (-((n : ℝ) * y))
        = δ / (exp 1 * y) * (exp ((n : ℝ) * log y) * exp (-((n : ℝ) * y)) / exp (-(n : ℝ))) := by
          field_simp
      _ = δ / (exp 1 * y) * exp (-(n : ℝ) * (y - 1 - log y)) := by rw [h2]
  calc δ / (exp 1 * y) * exp (-(n : ℝ) * (y - 1 - log y))
      = (1 / ((n : ℝ) ^ n * exp (1 - (n : ℝ)))) * ((δ / y) * (n : ℝ) ^ n * y ^ n) *
          exp (-((n : ℝ) * y)) := hexp_id.symm
    _ ≤ (1 / ((n - 1).factorial : ℝ)) * ((δ / y) * (n : ℝ) ^ n * y ^ n) *
          exp (-((n : ℝ) * y)) := by
        gcongr
    _ = (1 / ((n - 1).factorial : ℝ)) * ((n : ℝ) * y) ^ (n - 1) * exp (-((n : ℝ) * y)) *
          ((n : ℝ) * δ) := by
        rw [← hpow_ny]; ring

private lemma eventually_exp_le_const_mul_exp {C r b : ℝ} (hC : 0 < C) (hrb : r < b) :
    ∀ᶠ n : ℕ in atTop, exp (-(n : ℝ) * b) ≤ C * exp (-(n : ℝ) * r) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually (eventually_ge_atTop (-log C / (b - r)))] with n hn
  have hbr : 0 < b - r := sub_pos.mpr hrb
  have h1 : -log C ≤ (n : ℝ) * (b - r) := (div_le_iff₀ hbr).mp hn
  rw [← Real.exp_log hC, ← exp_add, Real.exp_le_exp]
  linarith

private lemma gammaMeasure_Iic_ge {x b : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hb : x - 1 - log x < b) :
    ∀ᶠ n : ℕ in atTop, exp (-(n : ℝ) * b) ≤ (gammaMeasure (n : ℝ) 1).real (Iic ((n : ℝ) * x)) := by
  let J : ℝ → ℝ := fun t => t - 1 - log t
  have hcont : ContinuousAt J x :=
    ((continuousAt_id.sub continuousAt_const).sub (Real.continuousAt_log hx0.ne'))
  have hmem : {t | J t < b} ∈ 𝓝 x := hcont.eventually (Iio_mem_nhds hb)
  rcases Metric.mem_nhds_iff.mp hmem with ⟨ε, hε, hball⟩
  let y := max (x / 2) (x - ε / 2)
  have hy0 : 0 < y := lt_of_lt_of_le (half_pos hx0) (le_max_left _ _)
  have hyx : y < x := max_lt (half_lt_self hx0) (by linarith)
  have hJy : J y < b := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hyx)]
    have : x - ε / 2 ≤ y := le_max_right _ _
    linarith
  have hC : 0 < (x - y) / (exp 1 * y) := div_pos (sub_pos.mpr hyx) (mul_pos (exp_pos 1) hy0)
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    hnat.eventually (eventually_ge_atTop (1 / (1 - x))),
    eventually_exp_le_const_mul_exp hC hJy] with n hn hnx hexp
  have : IsProbabilityMeasure (gammaMeasure (n : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
  have hnx' : (n : ℝ) * x ≤ ((n - 1 : ℕ) : ℝ) := by
    have h1 : 1 ≤ (n : ℝ) * (1 - x) := (div_le_iff₀ (sub_pos.mpr hx1)).mp hnx
    rw [Nat.cast_sub hn, Nat.cast_one]
    linarith
  let c := (1 / ((n - 1).factorial : ℝ)) * ((n : ℝ) * y) ^ (n - 1) * exp (-((n : ℝ) * y))
  have hc_nonneg : 0 ≤ c := by positivity
  have hge_enn : ENNReal.ofReal (c * ((n : ℝ) * (x - y))) ≤
      gammaMeasure (n : ℝ) 1 (Iic ((n : ℝ) * x)) := by
    rw [gammaMeasure, withDensity_apply _ measurableSet_Iic]
    have hsub : Icc ((n : ℝ) * y) ((n : ℝ) * x) ⊆ Iic ((n : ℝ) * x) := fun t ht => ht.2
    calc ENNReal.ofReal (c * ((n : ℝ) * (x - y)))
        = ENNReal.ofReal c * ENNReal.ofReal ((n : ℝ) * x - (n : ℝ) * y) := by
          rw [← ENNReal.ofReal_mul hc_nonneg]; congr 1; ring
      _ = ENNReal.ofReal c * volume (Icc ((n : ℝ) * y) ((n : ℝ) * x)) := by
          rw [Real.volume_Icc]
      _ = ∫⁻ _ in Icc ((n : ℝ) * y) ((n : ℝ) * x), ENNReal.ofReal c ∂volume := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ t in Icc ((n : ℝ) * y) ((n : ℝ) * x), gammaPDF (n : ℝ) 1 t ∂volume := by
          refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
          have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          rw [gammaPDF_nat_succ_eq, if_pos ht0]
          apply ENNReal.ofReal_le_ofReal
          dsimp only [c]
          simp only [Nat.add_sub_cancel]
          have hmono := pow_mul_exp_mono_left (k := m) (u := ((m + 1 : ℕ) : ℝ) * y) (v := t)
            (by positivity) ht.1 (ht.2.trans (by simpa using hnx'))
          have hfac : 0 ≤ (1 / (m.factorial : ℝ)) := by positivity
          calc 1 / (m.factorial : ℝ) * (((m + 1 : ℕ) : ℝ) * y) ^ m * exp (-(((m + 1 : ℕ) : ℝ) * y))
              = 1 / (m.factorial : ℝ) * ((((m + 1 : ℕ) : ℝ) * y) ^ m * exp (-(((m + 1 : ℕ) : ℝ) * y))) := by ring
            _ ≤ 1 / (m.factorial : ℝ) * (t ^ m * exp (-t)) := mul_le_mul_of_nonneg_left hmono hfac
            _ = 1 / (m.factorial : ℝ) * t ^ m * exp (-t) := by ring
      _ ≤ ∫⁻ t in Iic ((n : ℝ) * x), gammaPDF (n : ℝ) 1 t ∂volume :=
          lintegral_mono_set hsub
  have hreal : c * ((n : ℝ) * (x - y)) ≤ (gammaMeasure (n : ℝ) 1).real (Iic ((n : ℝ) * x)) := by
    rw [measureReal_def]
    have hne : gammaMeasure (n : ℝ) 1 (Iic ((n : ℝ) * x)) ≠ ⊤ := measure_ne_top _ _
    have hto := ENNReal.toReal_mono hne hge_enn
    rwa [ENNReal.toReal_ofReal (mul_nonneg hc_nonneg (by nlinarith))] at hto
  exact hexp.trans ((lower_const_bound hn hy0 (sub_pos.mpr hyx)).trans hreal)

private lemma gammaMeasure_Ici_ge {x b : ℝ} (hx1 : 1 < x)
    (hb : x - 1 - log x < b) :
    ∀ᶠ n : ℕ in atTop, exp (-(n : ℝ) * b) ≤ (gammaMeasure (n : ℝ) 1).real (Ici ((n : ℝ) * x)) := by
  have hx0 : 0 < x := zero_lt_one.trans hx1
  let J : ℝ → ℝ := fun t => t - 1 - log t
  have hcont : ContinuousAt J x :=
    ((continuousAt_id.sub continuousAt_const).sub (Real.continuousAt_log hx0.ne'))
  have hmem : {t | J t < b} ∈ 𝓝 x := hcont.eventually (Iio_mem_nhds hb)
  rcases Metric.mem_nhds_iff.mp hmem with ⟨ε, hε, hball⟩
  let y := x + ε / 2
  have hyx : x < y := by dsimp [y]; linarith
  have hy0 : 0 < y := hx0.trans hyx
  have hJy : J y < b := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hyx)]
    dsimp [y]; linarith
  have hC : 0 < (y - x) / (exp 1 * y) := div_pos (sub_pos.mpr hyx) (mul_pos (exp_pos 1) hy0)
  filter_upwards [eventually_ge_atTop 1,
    eventually_exp_le_const_mul_exp hC hJy] with n hn hexp
  have : IsProbabilityMeasure (gammaMeasure (n : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
  let c := (1 / ((n - 1).factorial : ℝ)) * ((n : ℝ) * y) ^ (n - 1) * exp (-((n : ℝ) * y))
  have hc_nonneg : 0 ≤ c := by positivity
  have hge_enn : ENNReal.ofReal (c * ((n : ℝ) * (y - x))) ≤
      gammaMeasure (n : ℝ) 1 (Ici ((n : ℝ) * x)) := by
    rw [gammaMeasure, withDensity_apply _ measurableSet_Ici]
    have hsub : Icc ((n : ℝ) * x) ((n : ℝ) * y) ⊆ Ici ((n : ℝ) * x) := fun t ht => ht.1
    calc ENNReal.ofReal (c * ((n : ℝ) * (y - x)))
        = ENNReal.ofReal c * ENNReal.ofReal ((n : ℝ) * y - (n : ℝ) * x) := by
          rw [← ENNReal.ofReal_mul hc_nonneg]; congr 1; ring
      _ = ENNReal.ofReal c * volume (Icc ((n : ℝ) * x) ((n : ℝ) * y)) := by
          rw [Real.volume_Icc]
      _ = ∫⁻ _ in Icc ((n : ℝ) * x) ((n : ℝ) * y), ENNReal.ofReal c ∂volume := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ t in Icc ((n : ℝ) * x) ((n : ℝ) * y), gammaPDF (n : ℝ) 1 t ∂volume := by
          refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
          have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          rw [gammaPDF_nat_succ_eq, if_pos ht0.le]
          apply ENNReal.ofReal_le_ofReal
          dsimp only [c]
          simp only [Nat.add_sub_cancel]
          have hmt : (m : ℝ) ≤ t := by
            have h1 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * x := by
              have : (1 : ℝ) ≤ x := hx1.le
              push_cast; nlinarith
            exact h1.trans ht.1
          have hanti := pow_mul_exp_anti_right (k := m) (u := t) (v := ((m + 1 : ℕ) : ℝ) * y)
            ht0 hmt ht.2
          have hfac : 0 ≤ (1 / (m.factorial : ℝ)) := by positivity
          calc 1 / (m.factorial : ℝ) * (((m + 1 : ℕ) : ℝ) * y) ^ m * exp (-(((m + 1 : ℕ) : ℝ) * y))
              = 1 / (m.factorial : ℝ) * ((((m + 1 : ℕ) : ℝ) * y) ^ m * exp (-(((m + 1 : ℕ) : ℝ) * y))) := by ring
            _ ≤ 1 / (m.factorial : ℝ) * (t ^ m * exp (-t)) := mul_le_mul_of_nonneg_left hanti hfac
            _ = 1 / (m.factorial : ℝ) * t ^ m * exp (-t) := by ring
      _ ≤ ∫⁻ t in Ici ((n : ℝ) * x), gammaPDF (n : ℝ) 1 t ∂volume :=
          lintegral_mono_set hsub
  have hreal : c * ((n : ℝ) * (y - x)) ≤ (gammaMeasure (n : ℝ) 1).real (Ici ((n : ℝ) * x)) := by
    rw [measureReal_def]
    have hne : gammaMeasure (n : ℝ) 1 (Ici ((n : ℝ) * x)) ≠ ⊤ := measure_ne_top _ _
    have hto := ENNReal.toReal_mono hne hge_enn
    rwa [ENNReal.toReal_ofReal (mul_nonneg hc_nonneg (by nlinarith))] at hto
  exact hexp.trans ((lower_const_bound hn hy0 (sub_pos.mpr hyx)).trans hreal)

end OMA_mo_225299_R1_H3

theorem OMA.solution : OMA.R_mo_225299_R1.H3 := by
  intro Ω _ μ _ weight hi hw
  have hmeas_sum : ∀ n : ℕ, Measurable (fun ω => ∑ k ∈ Finset.range n, weight (OMA_mo_225299_R1_H3.pathEdge k) ω) :=
    fun n => Finset.measurable_sum _ (fun k _ => (hw _).1)
  have hprob_Iic : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
      μ.real (minAverage weight n ⁻¹' Iic x) = (gammaMeasure (n : ℝ) 1).real (Iic ((n : ℝ) * x)) := by
    intro n hn x
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hpre : minAverage weight (m + 1) ⁻¹' Iic x =
        (fun ω => ∑ k ∈ Finset.range (m + 1), weight (OMA_mo_225299_R1_H3.pathEdge k) ω) ⁻¹'
          Iic (((m + 1 : ℕ) : ℝ) * x) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, OMA_mo_225299_R1_H3.minAverage_eq_path_avg]
      rw [div_le_iff₀ (by positivity), mul_comm]
    rw [hpre, measureReal_def, measureReal_def,
      ← OMA_mo_225299_R1_H3.map_pathSum_eq_gammaMeasure μ weight hi hw m,
      Measure.map_apply (hmeas_sum (m + 1)) measurableSet_Iic]
  have hprob_Ici : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
      μ.real (minAverage weight n ⁻¹' Ici x) = (gammaMeasure (n : ℝ) 1).real (Ici ((n : ℝ) * x)) := by
    intro n hn x
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hpre : minAverage weight (m + 1) ⁻¹' Ici x =
        (fun ω => ∑ k ∈ Finset.range (m + 1), weight (OMA_mo_225299_R1_H3.pathEdge k) ω) ⁻¹'
          Ici (((m + 1 : ℕ) : ℝ) * x) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Ici, OMA_mo_225299_R1_H3.minAverage_eq_path_avg]
      rw [le_div_iff₀ (by positivity), mul_comm]
    rw [hpre, measureReal_def, measureReal_def,
      ← OMA_mo_225299_R1_H3.map_pathSum_eq_gammaMeasure μ weight hi hw m,
      Measure.map_apply (hmeas_sum (m + 1)) measurableSet_Ici]
  refine ⟨?_, ?_⟩
  · intro x hx
    refine ⟨?_, ?_⟩
    · intro a ha
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [hprob_Iic n hn x]
      refine (OMA_mo_225299_R1_H3.gammaMeasure_Iic_le hn hx.1 hx.2).trans ?_
      rw [Real.exp_le_exp]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    · intro b hb
      filter_upwards [eventually_ge_atTop 1, OMA_mo_225299_R1_H3.gammaMeasure_Iic_ge hx.1 hx.2 hb]
        with n hn hge
      rwa [hprob_Iic n hn x]
  · intro x hx
    refine ⟨?_, ?_⟩
    · intro a ha
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [hprob_Ici n hn x]
      refine (OMA_mo_225299_R1_H3.gammaMeasure_Ici_le hn hx).trans ?_
      rw [Real.exp_le_exp]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    · intro b hb
      filter_upwards [eventually_ge_atTop 1, OMA_mo_225299_R1_H3.gammaMeasure_Ici_ge hx hb]
        with n hn hge
      rwa [hprob_Ici n hn x]
