import OMAStatements.S_mo_289463

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators

namespace OMA.X_mo_289463

open OMA.S_mo_289463

noncomputable def half : unitInterval := ⟨1/2, by constructor <;> norm_num⟩

noncomputable def P : Measure ℕ := geometricMeasure half

lemma atom (n : ℕ) : P {n} = ENNReal.ofReal ((1/2 : ℝ)^n * (1/2)) := by
  have h : half ≠ 0 := by
    intro he
    have := congrArg Subtype.val he
    norm_num [half] at this
  unfold P
  rw [geometricMeasure_singleton h]
  norm_num [half, show (1 : ℝ) - 1/2 = 1/2 by norm_num]

lemma atom_pos (n : ℕ) : 0 < P {n} := by
  rw [atom, ENNReal.ofReal_pos]
  positivity

lemma ae_everywhere {p : ℕ → Prop} (h : ∀ᵐ n ∂P, p n) (n : ℕ) : p n := by
  by_contra hn
  rw [ae_iff] at h
  have hm : P {n} ≤ P {i | ¬p i} := measure_mono (by
    intro i hi
    simpa only [Set.mem_singleton_iff.mp hi, Set.mem_setOf_eq] using hn)
  rw [h] at hm
  exact (not_le_of_gt (atom_pos n)) hm

def spike (n j : ℕ) : ℝ := if j = n then 1 else 0

noncomputable def X (n : ℕ) : ℕ →ₘ[P] ℝ :=
  AEEqFun.mk (spike n) (Measurable.aestronglyMeasurable (measurable_of_countable _))

noncomputable def Y : ℕ →ₘ[P] ℝ := AEEqFun.mk (fun _ => 0) aestronglyMeasurable_const

lemma X_apply (n j : ℕ) : X n j = spike n j :=
  ae_everywhere (AEEqFun.coeFn_mk _ _) j

lemma Y_apply (j : ℕ) : Y j = 0 :=
  ae_everywhere (AEEqFun.coeFn_mk _ _) j

lemma X_ne (n : ℕ) : X n ≠ Y := by
  intro he
  have he' := congrArg (fun q : ℕ →ₘ[P] ℝ => q n) he
  simpa [X_apply, Y_apply, spike] using he'

lemma atom_tendsto : Tendsto (fun n => P {n}) atTop (𝓝 0) := by
  simp_rw [atom]
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
    (by norm_num : (1/2 : ℝ) < 1)).mul_const (1/2)
  change Tendsto (ENNReal.ofReal ∘ fun n : ℕ => (1/2 : ℝ)^n * (1/2)) atTop (𝓝 0)
  simpa only [Function.comp_apply, zero_mul, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto (0 * (1/2) : ℝ)).comp h

lemma spike_tendsto : TendstoInMeasure P (fun n => (X n : ℕ → ℝ)) atTop (Y : ℕ → ℝ) := by
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds atom_tendsto
  · exact fun _ => bot_le
  · intro n
    apply measure_mono
    intro i hi
    by_contra hne
    have hn : i ≠ n := hne
    simp only [Set.mem_setOf_eq, X_apply, Y_apply, spike, if_neg hn, edist_self] at hi
    exact (not_le_of_gt hε) hi

lemma tight_on_spikes (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) :
    RateDef2 P (fun n => (X n : ℕ → ℝ)) (Y : ℕ → ℝ) r := by
  intro ε hε
  have he : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  have hsmall : ∀ᶠ n in atTop, P {n} < ENNReal.ofReal ε :=
    atom_tendsto.eventually (gt_mem_nhds he)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hsmall
  let K := 1 + ∑ n ∈ Finset.range N, (r n)⁻¹
  have hpos : 0 < K := by
    have hh := Finset.sum_nonneg (s := Finset.range N)
      (f := fun n => (r n)⁻¹) (fun n _ => (inv_pos.mpr (hr n)).le)
    dsimp [K]
    linarith
  refine ⟨K,hpos,fun n => ?_⟩
  have hS : {i : ℕ | K < (r n)⁻¹ * |X n i - Y i|} ⊆ {n} := by
    intro i hi
    by_contra hne
    have hn : i ≠ n := hne
    simp [X_apply, Y_apply, spike, hn, hpos.le.not_gt] at hi
  by_cases h : N ≤ n
  · exact (measure_mono hS).trans_lt (hN n h)
  · have hbound : (r n)⁻¹ ≤ K := by
      have hsum := Finset.single_le_sum (s := Finset.range N)
        (f := fun n => (r n)⁻¹) (fun i _ => (inv_pos.mpr (hr i)).le)
        (Finset.mem_range.mpr (by omega : n < N))
      dsimp [K]
      linarith
    have hzero : {i : ℕ | K < (r n)⁻¹ * |X n i - Y i|} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hi' : i = n := hS hi
      subst i
      exact (not_lt_of_ge hbound) (by simpa [X_apply,Y_apply,spike] using hi)
    rw [hzero, measure_empty]
    exact he

lemma no_metric : ¬ (type_of% @OMA.S_mo_289463.main) := by
  intro h
  have hP : IsProbabilityMeasure P := by unfold P; infer_instance
  obtain ⟨d,_,hd⟩ := h ℕ inferInstance P hP
  have hdist (n : ℕ) : 0 < d.dist (X n) Y := by
    let : MetricSpace (ℕ →ₘ[P] ℝ) := d
    exact dist_pos.mpr (X_ne n)
  let r (n : ℕ) := min 1 (d.dist (X n) Y) / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n :=
    div_pos (lt_min (by norm_num) (hdist n)) (by positivity)
  have hlim : Tendsto r atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hr n).le)
      (fun n => div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
  have hrate := (hd X Y r spike_tendsto hr hlim).mpr (tight_on_spikes r hr)
  obtain ⟨C,hC⟩ := hrate
  obtain ⟨N,hN⟩ := eventually_atTop.mp hC
  obtain ⟨j,hj⟩ := exists_nat_gt C
  let n := max N j
  have hle : (n : ℝ) + 1 ≤ (r n)⁻¹ * d.dist (X n) Y := by
    rw [inv_mul_eq_div, le_div_iff₀ (hr n), mul_comm]
    dsimp [r]
    rw [div_mul_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]
    exact min_le_right _ _
  have hm : (j : ℝ) ≤ n := by exact_mod_cast le_max_right N j
  have hc := hN n (le_max_left N j)
  linarith

end OMA.X_mo_289463

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289463.main) := by
  exact OMA.X_mo_289463.no_metric
