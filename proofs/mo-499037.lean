import OMAStatements.S_mo_499037
import Mathlib.Tactic.Ring

open Set MeasureTheory Filter
open scoped BigOperators Topology ENNReal
open OMA.S_mo_499037

private theorem quota_mono : Monotone quota := by
  intro a b h
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

private theorem qualify_unit (k : ℕ) : 0 ≤ qualify k ∧ qualify k ≤ 1 := by
  have hPow (m : ℕ) : (1 / 2 : ℝ) ^ m ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  unfold qualify timeBudget
  exact ⟨by positivity, mul_le_one₀ (hPow _) (by positivity) (hPow _)⟩

private theorem quota_qualify_product (k : ℕ) :
    (quota k : ℝ) * (qualify (k + 1) / 2) = 2 ^ (2 * k + 2) := by
  have hexp : 4 * (k + 2) = ((k + 1 + 2) + (k + 1 + 1) + 1) + (2 * k + 2) := by omega
  have half_pow : ((1 / 2 : ℝ) ^ (k + 1 + 2) * (1 / 2 : ℝ) ^ (k + 1 + 1)) / 2 =
      ((2 : ℝ)⁻¹) ^ ((k + 1 + 2) + (k + 1 + 1) + 1) := by
    simp only [div_eq_mul_inv, one_mul, pow_add, pow_one]
  unfold quota qualify timeBudget
  push_cast
  rw [half_pow, hexp, pow_add, inv_pow]
  have hne : (2 : ℝ) ^ (k + 1 + 2 + (k + 1 + 1) + 1) ≠ 0 := by positivity
  field_simp

private theorem failure_le_half (m : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hm : 1 ≤ m * p) :
    (1 - p) ^ m ≤ 1 / 2 := by
  have hprod0 : 0 ≤ (1 - p) * (1 + p) :=
    mul_nonneg (sub_nonneg.mpr hp1) (by linarith)
  have hprod1 : (1 - p) * (1 + p) ≤ 1 := by nlinarith [sq_nonneg p]
  have hupper := pow_le_one₀ hprod0 hprod1 (n := m)
  rw [mul_pow] at hupper
  have hlower : 2 ≤ (1 + p) ^ m := by
    exact (show (2 : ℝ) ≤ 1 + m * p by linarith).trans (one_add_mul_le_pow (by linarith) m)
  have htwo := mul_le_mul_of_nonneg_left hlower (pow_nonneg (sub_nonneg.mpr hp1) m)
  linarith

private theorem branch_chance_unit (cap k depth : ℕ) :
    0 ≤ branchChance cap k depth ∧ branchChance cap k depth ≤ 1 := by
  induction depth generalizing k with
  | zero =>
    unfold branchChance
    split
    · exact qualify_unit _
    · norm_num
  | succ depth ih =>
    unfold branchChance
    split
    · have hp := ih (k + 1)
      have hnon := sub_nonneg.mpr hp.2
      have hmax : 1 - branchChance cap (k + 1) depth ≤ 1 := by linarith [hp.1]
      have hpow0 := pow_nonneg hnon (quota k)
      have hpow1 := pow_le_one₀ hnon hmax (n := quota k)
      exact ⟨mul_nonneg (qualify_unit k).1 (sub_nonneg.mpr hpow1),
        mul_le_one₀ (qualify_unit k).2 (sub_nonneg.mpr hpow1) (by linarith)⟩
    · norm_num

private theorem branch_chance_lower (cap k depth : ℕ) (hCap : quota (k + depth) ≤ cap) :
    qualify k / 2 ≤ branchChance cap k depth := by
  induction depth generalizing k with
  | zero =>
    have hk : quota k ≤ cap := by simpa using hCap
    simp only [branchChance, if_pos hk]
    linarith [(qualify_unit k).1]
  | succ depth ih =>
    have hk : quota k ≤ cap := (quota_mono (by omega : k ≤ k + (depth + 1))).trans hCap
    have heq : k + 1 + depth = k + (depth + 1) := by omega
    have hnext : quota (k + 1 + depth) ≤ cap :=
      (congrArg (fun n => quota n ≤ cap) heq).mpr hCap
    have hChild := ih (k + 1) hnext
    have hChildUnit := branch_chance_unit cap (k + 1) depth
    have hTrialCount : 1 ≤ (quota k : ℝ) * branchChance cap (k + 1) depth := by
      calc
        1 ≤ (2 : ℝ) ^ (2 * k + 2) := one_le_pow₀ (by norm_num)
        _ = (quota k : ℝ) * (qualify (k + 1) / 2) := (quota_qualify_product k).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hChild (by positivity)
    have hFail := failure_le_half (quota k) (branchChance cap (k + 1) depth)
      hChildUnit.1 hChildUnit.2 hTrialCount
    simp only [branchChance, if_pos hk]
    calc
      qualify k / 2 = qualify k * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (qualify_unit k).1

private theorem root_bound (cap depth : ℕ) (hCap : quota depth ≤ cap) :
    (1 / 16 : ℝ) ≤ branchChance cap 0 depth := by
  have h := branch_chance_lower cap 0 depth (by simpa using hCap)
  norm_num [qualify, timeBudget] at h
  exact h

private theorem total_time_budget (depth : ℕ) :
    (∑ k ∈ Finset.range depth, timeBudget k) = 1 - (1 / 2 : ℝ) ^ depth := by
  induction depth with
  | zero => simp
  | succ depth ih =>
    rw [Finset.sum_range_succ, ih, timeBudget, pow_succ]
    ring

private theorem deadline (depth : ℕ) :
    (∑ k ∈ Finset.range depth, timeBudget k) < 1 := by
  rw [total_time_budget]
  exact sub_lt_self _ (by positivity)

private theorem generation_bound_vanishes (cap : ℕ) (T : ℝ) :
    Tendsto (generationBound cap T) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hc : Tendsto (fun _ : ℕ => Real.exp (2 * (cap : ℝ) * T)) atTop
      (𝓝 (Real.exp (2 * (cap : ℝ) * T))) := tendsto_const_nhds
  change Tendsto (fun n : ℕ => Real.exp (2 * (cap : ℝ) * T) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0)
  simpa only [mul_zero] using hc.mul h

private theorem geom_weight_nonneg (j : ℕ) : 0 ≤ geomWeight j := by
  unfold geomWeight
  positivity

private theorem geom_weight_hasSum : HasSum geomWeight 1 := by
  have h := hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hr : (1 - (1 / 2 : ℝ))⁻¹ * (1 / 2) = 1 := by norm_num
  have hp := h.mul_right (1 / 2)
  rw [hr] at hp
  change HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ j * (1 / 2)) 1
  exact hp

private theorem offspring_tail_bound (cap cutoff : ℕ) : Summable fun j : ℕ =>
    if cutoff ≤ offspring cap j then geomWeight j else 0 := by
  apply geom_weight_hasSum.summable.of_nonneg_of_le
  · intro j
    split
    · exact geom_weight_nonneg j
    · exact le_rfl
  · intro j
    split
    · exact le_rfl
    · exact geom_weight_nonneg j

private theorem offspring_tail_antitone (cap : ℕ) : Antitone (offspringTail cap) := by
  intro a b hab
  apply Summable.tsum_le_tsum _ (offspring_tail_bound cap b) (offspring_tail_bound cap a)
  intro j
  by_cases h : b ≤ offspring cap j
  · simp [h, hab.trans h]
  · simp only [h, if_false]
    split
    · exact geom_weight_nonneg j
    · exact le_rfl

private theorem geom_weight_tail (j : ℕ) :
    (∑' i : ℕ, if j ≤ i then geomWeight i else 0) = (1 / 2) ^ j := by
  have h : (fun i : ℕ => if j ≤ i then geomWeight i else 0) =
      fun i : ℕ => (if j ≤ i then (1 / 2 : ℝ) ^ i else 0) * (1 / 2) := by
    funext i
    split <;> simp [geomWeight, *]
  rw [h, tsum_mul_right]
  rw [one_div, tsum_geometric_inv_two_ge]
  ring

private theorem offspring_quota_tail (cap k : ℕ) :
    offspringTail cap (quota k) = if quota k ≤ cap then (1 / 2) ^ (k + 2) else 0 := by
  unfold offspringTail
  have hPow (j : ℕ) : quota k ≤ offspring cap j ↔ quota k ≤ cap ∧ k + 2 ≤ j := by
    unfold offspring
    rw [le_min_iff]
    constructor
    · rintro ⟨hc, hh⟩
      have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh
      exact ⟨hc, by omega⟩
    · rintro ⟨hc, hj⟩
      exact ⟨hc, (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr (by omega)⟩
  simp_rw [hPow]
  by_cases hc : quota k ≤ cap
  · simpa only [hc, if_true, true_and] using geom_weight_tail (k + 2)
  · simp [hc]

private theorem offspring_family_tight :
    ∀ ε : ℝ, 0 < ε → ∃ cutoff : ℕ,
      ∀ cap j : ℕ, cutoff ≤ j → offspringTail cap j < ε := by
  intro ε hε
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨k, hk⟩ := eventually_atTop.1 (h.eventually (Iio_mem_nhds hε))
  refine ⟨quota k, ?_⟩
  intro cap j hj
  apply lt_of_le_of_lt (offspring_tail_antitone cap hj)
  rw [offspring_quota_tail]
  split
  · exact hk (k + 2) (by omega)
  · exact hε

private theorem offspring_isProbability (cap : ℕ) : IsProbabilityMeasure (offspringLaw cap) :=
  geom_weight_hasSum.isProbabilityMeasure_sum_dirac geom_weight_nonneg

private theorem offspring_law_tail (cap cutoff : ℕ) :
    (offspringLaw cap).real (Ici cutoff) = offspringTail cap cutoff := by
  rw [Measure.real_def, offspringLaw, Measure.sum_apply _ measurableSet_Ici, offspringTail]
  have h (j : ℕ) : (ENNReal.ofReal (geomWeight j) • Measure.dirac (offspring cap j)) (Ici cutoff) =
      ENNReal.ofReal (if cutoff ≤ offspring cap j then geomWeight j else 0) := by
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply']
    · by_cases hj : cutoff ≤ offspring cap j <;> simp [hj, Set.indicator]
    · exact measurableSet_Ici
  simp_rw [h]
  have hNonneg (j : ℕ) : 0 ≤ if cutoff ≤ offspring cap j then geomWeight j else 0 := by
    split
    · exact geom_weight_nonneg j
    · exact le_rfl
  rw [← ENNReal.ofReal_tsum_of_nonneg hNonneg (offspring_tail_bound cap cutoff),
    ENNReal.toReal_ofReal (tsum_nonneg hNonneg)]

private theorem lifetime_isProbability : IsProbabilityMeasure lifetime := by
  constructor
  simp [lifetime, Real.volume_Ioc]

private theorem lifetime_window (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    lifetime.real (Ioc 0 s) = s := by
  rw [Measure.real_def, lifetime, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc_right hs1), Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hs]

private theorem qualification_probability (cap k : ℕ) :
    ((offspringLaw cap).prod lifetime).real (Ici (quota k) ×ˢ Ioc 0 (timeBudget k)) =
      if quota k ≤ cap then qualify k else 0 := by
  let _ := lifetime_isProbability
  let _ := offspring_isProbability cap
  have hTime0 : 0 ≤ timeBudget k := by unfold timeBudget; positivity
  have hTime1 : timeBudget k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def,
    offspring_law_tail, offspring_quota_tail, lifetime_window _ hTime0 hTime1]
  split <;> simp_all [qualify]

private theorem lifetime_laplace (r : ℝ) (hr : 0 < r) :
    (∫ u, Real.exp (-r * u) ∂lifetime) = (1 - Real.exp (-r)) / r := by
  have hd (u : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (-r * x) / (-r)) (Real.exp (-r * u)) u := by
    have ht : HasDerivAt (fun x : ℝ => -r * x) (-r) u := by
      simpa using (hasDerivAt_id u).const_mul (-r)
    simpa only [mul_div_cancel_right₀ _ (neg_ne_zero.mpr (ne_of_gt hr))] using ht.exp.div_const (-r)
  change (∫ u in Ioc (0 : ℝ) 1, Real.exp (-r * u)) = _
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hi : IntervalIntegrable (fun u : ℝ => Real.exp (-r * u)) volume 0 1 :=
    (by fun_prop : Continuous (fun u : ℝ => Real.exp (-r * u))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) hi]
  simp only [mul_one, mul_zero, Real.exp_zero, div_neg]
  ring

private theorem lifetime_laplace_upper (r : ℝ) (hr : 0 < r) :
    (∫ u, Real.exp (-r * u) ∂lifetime) ≤ 1 / r := by
  rw [lifetime_laplace r hr]
  exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-r)]) hr.le

private theorem one_lifetime_integrable (r : ℝ) :
    Integrable (fun u => Real.exp (-r * u)) lifetime := by
  have h : Continuous (fun u : ℝ => Real.exp (-r * u)) := by fun_prop
  exact (h.integrableOn_Icc (μ := volume) (a := (0 : ℝ)) (b := 1)).mono_set Ioc_subset_Icc_self

private theorem quick_path_bound (depth : ℕ) (T r : ℝ) (hr : 0 < r) :
    (lifetimePath depth).real (quickPath depth T) ≤ Real.exp (r * T) * (1 / r) ^ depth := by
  let _ := lifetime_isProbability
  let w (x : Fin depth → ℝ) := ∏ i, Real.exp (-r * x i)
  have wint : Integrable w (lifetimePath depth) := by
    unfold w lifetimePath
    exact Integrable.fintype_prod (ι := Fin depth) (μ := fun _ => lifetime)
      (f := fun _ u => Real.exp (-r * u)) (fun _ => one_lifetime_integrable r)
  let f (x : Fin depth → ℝ) := Real.exp (r * T) * w x
  have fint : Integrable f (lifetimePath depth) := wint.const_mul _
  have fnonneg (x : Fin depth → ℝ) : 0 ≤ f x := by
    unfold f w
    positivity
  have fbound (x : Fin depth → ℝ) (hx : x ∈ quickPath depth T) : 1 ≤ f x := by
    unfold f w
    rw [← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_add, Real.one_le_exp_iff]
    exact by
      change (∑ i, x i) ≤ T at hx
      nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hx)]
  have hmeasure := fint.measure_le_integral (ae_of_all _ fnonneg) fbound
  have hintegral : 0 ≤ ∫ x, f x ∂lifetimePath depth := integral_nonneg fnonneg
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeasure
  rw [ENNReal.toReal_ofReal hintegral] at hReal
  calc
    (lifetimePath depth).real (quickPath depth T) ≤ ∫ x, f x ∂lifetimePath depth := hReal
    _ = Real.exp (r * T) * (∫ u, Real.exp (-r * u) ∂lifetime) ^ depth := by
      unfold f w lifetimePath
      rw [integral_const_mul, integral_fintype_prod_eq_pow (ι := Fin depth) (μ := lifetime)
        (fun u : ℝ => Real.exp (-r * u)), Fintype.card_fin]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (integral_nonneg (fun _ => (Real.exp_pos _).le))
        (lifetime_laplace_upper r hr) _) (Real.exp_pos _).le

private theorem finite_generation_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (cap depth : ℕ) (hcap : 0 < cap) (T : ℝ) (event : (Fin depth → Fin cap) → Set Ω)
    (hPath : ∀ x, μ.real (event x) ≤ (lifetimePath depth).real (quickPath depth T)) :
    μ.real (⋃ x, event x) ≤ generationBound cap T depth := by
  have hr : 0 < (2 : ℝ) * (cap : ℝ) := by positivity
  have hcEq : (cap : ℝ) * (1 / (2 * (cap : ℝ))) = 1 / 2 := by
    field_simp
  calc
    μ.real (⋃ x, event x) ≤ ∑ x, μ.real (event x) := measureReal_iUnion_fintype_le event
    _ ≤ ∑ _ : Fin depth → Fin cap,
      Real.exp (2 * (cap : ℝ) * T) * (1 / (2 * (cap : ℝ))) ^ depth := by
        exact Finset.sum_le_sum fun x _ =>
          (hPath x).trans (quick_path_bound depth T (2 * (cap : ℝ)) hr)
    _ = generationBound cap T depth := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      unfold generationBound
      rw [mul_left_comm, ← mul_pow, hcEq]

private theorem at_least_one_trial
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (E : Set Ω) (hE : MeasurableSet E) :
    (Measure.pi (fun _ : Fin n => μ)).real {x : Fin n → Ω | ∃ i, x i ∈ E} =
      1 - (1 - μ.real E) ^ n := by
  let success : Set (Fin n → Ω) := {x | ∃ i, x i ∈ E}
  have hSuccess : MeasurableSet success := by
    have h : success = ⋃ i : Fin n, (fun x : Fin n → Ω => x i) ⁻¹' E := by
      ext x
      simp [success]
    rw [h]
    exact MeasurableSet.iUnion fun i => hE.preimage (measurable_pi_apply i)
  have hComplement : successᶜ = univ.pi (fun _ : Fin n => Eᶜ) := by
    ext x
    simp [success, Set.mem_pi]
  have hFail :
      (Measure.pi (fun _ : Fin n => μ)).real (successᶜ) = (1 - μ.real E) ^ n := by
    rw [hComplement, Measure.real_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ENNReal.toReal_pow, ← Measure.real_def, probReal_compl_eq_one_sub hE]
  change (Measure.pi (fun _ : Fin n => μ)).real success = _
  rw [probReal_compl_eq_one_sub hSuccess] at hFail
  linarith

private theorem sample_isProbability (cap k depth : ℕ) :
    IsProbabilityMeasure (sampleLaw cap k depth) := by
  let _ := offspring_isProbability cap
  let _ := lifetime_isProbability
  induction depth generalizing k with
  | zero =>
    change IsProbabilityMeasure ((offspringLaw cap).prod lifetime)
    infer_instance
  | succ depth ih =>
    let _ := ih (k + 1)
    change IsProbabilityMeasure (((offspringLaw cap).prod lifetime).prod
      (Measure.pi fun _ : Fin (quota k) => sampleLaw cap (k + 1) depth))
    infer_instance

private theorem good_sample_measurable (k depth : ℕ) : MeasurableSet (goodSample k depth) := by
  have hNode (j : ℕ) : MeasurableSet (goodNode j) :=
    measurableSet_Ici.prod measurableSet_Ioc
  induction depth generalizing k with
  | zero => exact hNode k
  | succ depth ih =>
    change MeasurableSet (goodNode k ×ˢ {x : Fin (quota k) → Sample (k + 1) depth |
      ∃ i, x i ∈ goodSample (k + 1) depth})
    refine (hNode k).prod ?_
    have hSet : {x : Fin (quota k) → Sample (k + 1) depth | ∃ i, x i ∈ goodSample (k + 1) depth} =
        ⋃ i : Fin (quota k), (fun x : Fin (quota k) → Sample (k + 1) depth => x i) ⁻¹'
          goodSample (k + 1) depth := by
      ext x
      simp
    rw [hSet]
    exact MeasurableSet.iUnion fun i : Fin (quota k) => (ih (k + 1)).preimage (measurable_pi_apply i)

private theorem good_sample_probability (cap k depth : ℕ) :
    (sampleLaw cap k depth).real (goodSample k depth) = branchChance cap k depth := by
  let _ := offspring_isProbability cap
  let _ := lifetime_isProbability
  induction depth generalizing k with
  | zero => exact qualification_probability cap k
  | succ depth ih =>
    let _ := sample_isProbability cap (k + 1) depth
    change
      (((offspringLaw cap).prod lifetime).prod
          (Measure.pi fun _ : Fin (quota k) => sampleLaw cap (k + 1) depth)).real
        (goodNode k ×ˢ {x : Fin (quota k) → Sample (k + 1) depth |
          ∃ i, x i ∈ goodSample (k + 1) depth}) = _
    rw [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul,
      ← Measure.real_def, ← Measure.real_def, goodNode, qualification_probability,
      at_least_one_trial _ _ _ (good_sample_measurable (k + 1) depth), ih]
    rw [branchChance]
    by_cases h : quota k ≤ cap <;> simp [h]

private theorem path_time_bound (depth : ℕ) (times : Fin depth → ℝ)
    (budget : ∀ i, times i ≤ timeBudget i) :
    (∑ i, times i) < 1 := by
  calc
    (∑ i, times i) ≤ ∑ i : Fin depth, timeBudget i := Finset.sum_le_sum fun i _ => budget i
    _ = ∑ i ∈ Finset.range depth, timeBudget i := Fin.sum_univ_eq_sum_range timeBudget depth
    _ < 1 := deadline depth

private theorem recorded_count_measurable (k depth : ℕ) :
    Measurable (fun x : Sample k depth × ℝ => recordedCount k depth x.1 x.2) := by
  induction depth generalizing k with
  | zero =>
    change Measurable (fun x : (ℕ × ℝ) × ℝ => if 0 < x.2 then (1 : ℕ) else 0)
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_const measurable_const
  | succ depth ih =>
    let Domain := ((ℕ × ℝ) × (Fin (quota k) → Sample (k + 1) depth)) × ℝ
    have hChild (i : Fin (quota k)) : Measurable
        (fun x : Domain => recordedCount (k + 1) depth (x.1.2 i) (x.2 - x.1.1.2)) := by
      have hSample : Measurable (fun x : Domain => x.1.2 i) :=
        (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
      have hTime : Measurable (fun x : Domain => x.2 - x.1.1.2) := by
        fun_prop
      exact (ih (k + 1)).comp (hSample.prodMk hTime)
    have hTerm (i : Fin (quota k)) : Measurable (fun x : Domain =>
        if (i : ℕ) < x.1.1.1 then recordedCount (k + 1) depth (x.1.2 i) (x.2 - x.1.1.2) else 0) := by
      apply Measurable.ite _ (hChild i) measurable_const
      exact measurableSet_lt measurable_const (by fun_prop)
    change Measurable (fun x : Domain => if 0 < x.2 then 1 +
      ∑ i : Fin (quota k), if (i : ℕ) < x.1.1.1 then
        recordedCount (k + 1) depth (x.1.2 i) (x.2 - x.1.1.2) else 0 else 0)
    apply Measurable.ite (measurableSet_lt measurable_const measurable_snd) _ measurable_const
    exact measurable_const.add (Finset.measurable_sum _ fun i _ => hTerm i)

private theorem recorded_birth_measurable (cap depth : ℕ) :
    MeasurableSet {x : Sample 0 depth | cap < recordedCount 0 depth x 1} := by
  exact measurableSet_lt measurable_const
    ((recorded_count_measurable 0 depth).comp (measurable_id.prodMk measurable_const))

private theorem edge_budget_formula (k depth : ℕ) :
    edgeBudget k depth = (1 / 2 : ℝ) ^ k * (1 - (1 / 2 : ℝ) ^ depth) := by
  induction depth generalizing k with
  | zero => simp [edgeBudget]
  | succ depth ih =>
    simp only [edgeBudget, ih, timeBudget, pow_succ]
    ring

private theorem early_born (k depth : ℕ) (x : Sample k depth)
    (hx : x ∈ goodSample k depth) (t : ℝ) (ht : edgeBudget k depth < t) :
    depth < recordedCount k depth x t := by
  induction depth generalizing k t with
  | zero =>
    change 0 < t at ht
    simp [recordedCount, ht]
  | succ depth ih =>
    change (quota k ≤ x.1.1 ∧ x.1.2 ∈ Ioc 0 (timeBudget k)) ∧
      ∃ i : Fin (quota k), x.2 i ∈ goodSample (k + 1) depth at hx
    obtain ⟨⟨hn, hLife⟩, i, hi⟩ := hx
    have hTimeBudget : 0 ≤ edgeBudget (k + 1) depth := by
      rw [edge_budget_formula]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
    change timeBudget k + edgeBudget (k + 1) depth < t at ht
    have ht0 : 0 < t := by linarith [hLife.1, hLife.2]
    have hNext : edgeBudget (k + 1) depth < t - x.1.2 := by linarith [hLife.2]
    have hCount := ih (k + 1) (x.2 i) hi (t - x.1.2) hNext
    let count (j : Fin (quota k)) := if (j : ℕ) < x.1.1 then
      recordedCount (k + 1) depth (x.2 j) (t - x.1.2) else 0
    have hSingle : count i ≤ ∑ j, count j := by
      exact Finset.single_le_sum (fun j _ => Nat.zero_le (count j)) (Finset.mem_univ i)
    have hCountEq : count i = recordedCount (k + 1) depth (x.2 i) (t - x.1.2) := by
      exact if_pos (i.isLt.trans_le hn)
    rw [hCountEq] at hSingle
    simp only [recordedCount, if_pos ht0]
    change depth + 1 < 1 + ∑ j, count j
    omega

private theorem recorded_birth_lower (cap depth : ℕ) (hCap : quota depth ≤ cap) :
    (1 / 16 : ℝ) ≤
      (sampleLaw cap 0 depth).real {x | depth < recordedCount 0 depth x 1} := by
  let _ := sample_isProbability cap 0 depth
  have hKeep : goodSample 0 depth ⊆ {x | depth < recordedCount 0 depth x 1} := by
    intro x hx
    apply early_born 0 depth x hx 1
    rw [edge_budget_formula]
    simp
  calc
    (1 / 16 : ℝ) ≤ branchChance cap 0 depth := root_bound cap depth hCap
    _ = (sampleLaw cap 0 depth).real (goodSample 0 depth) := (good_sample_probability cap 0 depth).symm
    _ ≤ _ := measureReal_mono hKeep

theorem OMA.solution : type_of% @OMA.S_mo_499037.main := by
  refine ⟨offspring_isProbability, offspring_law_tail, ?_, ?_, ?_, ?_, ?_, generation_bound_vanishes⟩
  · intro ε hε
    obtain ⟨cutoff, h⟩ := offspring_family_tight ε hε
    exact ⟨cutoff, fun cap j hj => (offspring_law_tail cap j).symm ▸ h cap j hj⟩
  · exact ⟨lifetime_isProbability, fun s hs => lifetime_window s hs.1 hs.2⟩
  · intro cap k depth
    exact ⟨sample_isProbability cap k depth, good_sample_measurable k depth,
      good_sample_probability cap k depth⟩
  · intro cap depth hCap
    exact ⟨recorded_birth_measurable depth depth, recorded_birth_lower cap depth hCap⟩
  · intro Ω _ μ _ cap depth hcap T event hPath
    exact finite_generation_bound μ cap depth hcap T event hPath
