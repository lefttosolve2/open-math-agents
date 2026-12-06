import OMAStatements.S_mo_289463
import Mathlib

open MeasureTheory Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289463.main) := by
  intro hmain
  let w : ℕ → ENNReal := fun n => (2⁻¹ : ENNReal) ^ (n + 1)
  let P : Measure ℕ := Measure.sum (fun n : ℕ => w n • Measure.dirac n)
  have hw_pos : ∀ n : ℕ, 0 < w n := fun n => ENNReal.pow_pos (by norm_num) _
  have hw_tsum : ∑' n : ℕ, w n = 1 := by
    have h1 : (fun n : ℕ => w n) = fun n : ℕ => (2⁻¹ : ENNReal) * (2⁻¹ : ENNReal) ^ n := by
      ext n
      simp [w, pow_succ']
    rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have h2 : (1 : ENNReal) - 2⁻¹ = 2⁻¹ := by
      rw [← ENNReal.add_halves 1]
      norm_num
    rw [h2, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp [hw_tsum]
  have hP_singleton : ∀ n : ℕ, P {n} = w n := by
    intro n
    rw [Measure.sum_apply _ (MeasurableSet.singleton n)]
    rw [tsum_eq_single n]
    · simp
    · intro m hm
      simp [Measure.dirac_apply' _ (MeasurableSet.singleton n), hm.symm]
  have hP_pos : ∀ n : ℕ, 0 < P {n} := fun n => by rw [hP_singleton]; exact hw_pos n
  have h_ae_eq : ∀ {f g : ℕ → ℝ}, f =ᵐ[P] g → ∀ n, f n = g n := by
    intro f g hfg n
    by_contra hne
    have hle : P {n} ≤ P {ω | f ω ≠ g ω} :=
      measure_mono (fun ω hω => by simp only [Set.mem_singleton_iff] at hω; subst hω; exact hne)
    have h0 : P {ω | f ω ≠ g ω} = 0 := ae_iff.1 hfg
    rw [h0] at hle
    exact (hP_pos n).not_ge hle
  obtain ⟨d, hd1, hd2⟩ := hmain ℕ inferInstance P hP_prob
  let f : ℕ → ℕ → ℝ := fun n ω => if ω = n then 1 else 0
  let X : ℕ → (ℕ →ₘ[P] ℝ) := fun n =>
    AEEqFun.mk (f n) (Measurable.of_discrete.aestronglyMeasurable)
  let Y : ℕ →ₘ[P] ℝ := 0
  have hX_eq : ∀ n ω, (X n : ℕ → ℝ) ω = f n ω := fun n => h_ae_eq (AEEqFun.coeFn_mk _ _)
  have hY_eq : ∀ ω, (Y : ℕ → ℝ) ω = 0 := h_ae_eq AEEqFun.coeFn_zero
  have h_tendsto : TendstoInMeasure P (fun n => (X n : ℕ → ℝ)) atTop (Y : ℕ → ℝ) := by
    intro ε hε
    have h_le : ∀ n, P {ω | ε ≤ edist ((X n : ℕ → ℝ) ω) ((Y : ℕ → ℝ) ω)} ≤ w n := by
      intro n
      rw [← hP_singleton n]
      refine measure_mono (fun ω hω => ?_)
      simp only [Set.mem_ofPred_eq, hX_eq, hY_eq, f] at hω
      by_contra hne
      simp only [Set.mem_singleton_iff] at hne
      rw [if_neg hne, edist_self] at hω
      exact hε.not_ge hω
    have h_w_tend : Tendsto w atTop (𝓝 0) := by
      have h_geom : Tendsto (fun n : ℕ => (2⁻¹ : ENNReal) ^ n) atTop (𝓝 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      have h_mul : Tendsto (fun n : ℕ => (2⁻¹ : ENNReal) * (2⁻¹ : ENNReal) ^ n) atTop (𝓝 (2⁻¹ * 0)) :=
        ENNReal.Tendsto.const_mul h_geom (Or.inr (by norm_num))
      simpa [w, pow_succ'] using h_mul
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_w_tend (fun _ => bot_le) h_le
  have hd_tend : Tendsto (fun n => d.dist (X n) Y) atTop (𝓝 0) := (hd1 X Y).2 h_tendsto
  let s : ℕ → ℝ := fun n => d.dist (X n) Y
  have hs_pos : ∀ n, 0 < s n := by
    intro n
    have hne : X n ≠ Y := by
      intro heq
      have h1 : (X n : ℕ → ℝ) n = (Y : ℕ → ℝ) n := by rw [heq]
      rw [hX_eq, hY_eq] at h1
      simp [f] at h1
    let := d
    exact dist_pos.2 hne
  let r : ℕ → ℝ := fun n => (s n) ^ 2
  have hr_pos : ∀ n, 0 < r n := fun n => sq_pos_of_pos (hs_pos n)
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    simpa using hd_tend.pow 2
  have hrate2 : OMA.S_mo_289463.RateDef2 P (fun n => (X n : ℕ → ℝ)) (Y : ℕ → ℝ) r := by
    intro ε hε
    have h_w_tend : Tendsto w atTop (𝓝 0) := by
      have h_geom : Tendsto (fun n : ℕ => (2⁻¹ : ENNReal) ^ n) atTop (𝓝 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      have h_mul : Tendsto (fun n : ℕ => (2⁻¹ : ENNReal) * (2⁻¹ : ENNReal) ^ n) atTop (𝓝 (2⁻¹ * 0)) :=
        ENNReal.Tendsto.const_mul h_geom (Or.inr (by norm_num))
      simpa [w, pow_succ'] using h_mul
    have hε_pos : (0 : ENNReal) < ENNReal.ofReal ε := ENNReal.ofReal_pos.2 hε
    obtain ⟨N, hN⟩ := (h_w_tend.eventually (Iio_mem_nhds hε_pos)).exists_forall_of_atTop
    let K : ℝ := 1 + ∑ n ∈ Finset.range N, (r n)⁻¹
    have hK_pos : 0 < K := by
      have hsum_nn : 0 ≤ ∑ n ∈ Finset.range N, (r n)⁻¹ :=
        Finset.sum_nonneg (fun n _ => (inv_pos.2 (hr_pos n)).le)
      linarith
    refine ⟨K, hK_pos, fun n => ?_⟩
    by_cases hn : n < N
    · have hempty : {ω | K < (r n)⁻¹ * |(X n : ℕ → ℝ) ω - (Y : ℕ → ℝ) ω|} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hX_eq, hY_eq, sub_zero, f]
        by_cases hω : ω = n
        · rw [if_pos hω, abs_one, mul_one]
          have hle : (r n)⁻¹ ≤ ∑ m ∈ Finset.range N, (r m)⁻¹ :=
            Finset.single_le_sum (fun m _ => (inv_pos.2 (hr_pos m)).le) (Finset.mem_range.2 hn)
          linarith
        · rw [if_neg hω, abs_zero, mul_zero]
          exact hK_pos.le
      rw [hempty, measure_empty]
      exact hε_pos
    · have hsub : {ω | K < (r n)⁻¹ * |(X n : ℕ → ℝ) ω - (Y : ℕ → ℝ) ω|} ⊆ {n} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, hX_eq, hY_eq, sub_zero, f] at hω
        by_contra hne
        simp only [Set.mem_singleton_iff] at hne
        rw [if_neg hne, abs_zero, mul_zero] at hω
        linarith
      calc
        P {ω | K < (r n)⁻¹ * |(X n : ℕ → ℝ) ω - (Y : ℕ → ℝ) ω|} ≤ P {n} := measure_mono hsub
        _ = w n := hP_singleton n
        _ < ENNReal.ofReal ε := hN n (Nat.le_of_not_lt hn)
  have hrate1 : OMA.S_mo_289463.RateDef1 d.dist X Y r :=
    (hd2 X Y r h_tendsto hr_pos hr_tend).2 hrate2
  obtain ⟨C, hC⟩ := hrate1
  have h_inv_tend : Tendsto (fun n => (r n)⁻¹ * s n) atTop atTop := by
    have heq : (fun n => (r n)⁻¹ * s n) = fun n => (s n)⁻¹ := by
      ext n
      simp only [r, sq, mul_inv_rev]
      rw [mul_assoc, inv_mul_cancel₀ (hs_pos n).ne', mul_one]
    rw [heq]
    exact (tendsto_nhdsWithin_iff.2 ⟨hd_tend, Eventually.of_forall hs_pos⟩).inv_tendsto_nhdsGT_zero
  obtain ⟨n, hn1, hn2⟩ := (hC.and (h_inv_tend.eventually_gt_atTop C)).exists
  linarith
