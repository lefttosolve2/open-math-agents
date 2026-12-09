import OMAStatements.S_mo_373562

/-! Integrate the series termwise using the coefficient estimates. -/
open MeasureTheory in
open ArithmeticFunction in
open OMA.S_mo_373562 in
open Real in
open Set in
theorem OMA.solution : type_of% @OMA.S_mo_373562.main := by
  have b (n : ℕ) : 0 ≤ coefficient n := by
    rw [coefficient]
    by_cases hn : 1 ≤ n
    · exact div_nonneg vonMangoldt_nonneg
        (mul_nonneg (Nat.cast_nonneg n) (log_nonneg (by exact_mod_cast hn)))
    · have hn0 : n = 0 := by omega
      subst hn0
      simp
  have c {n : ℕ} (hn : 2 ≤ n) :
      coefficient n ≤ (n : ℝ)⁻¹ := by
    rw [coefficient]
    have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
    have hlog : 0 < log (n : ℝ) := log_pos hn1
    have hn_pos : (0 : ℝ) < n := by positivity
    calc
      (Λ n : ℝ) / ((n : ℝ) * log n)
        ≤ log n / ((n : ℝ) * log n) := by
            gcongr
            exact vonMangoldt_le_log
      _ = (n : ℝ)⁻¹ := by
            field_simp
  have d : type_of% @main := by
    intro δ hδ
    have h2 : (∑' n : ℕ, Λ n / ((n : ℝ) ^ (1 + δ) * log n)) =
        log (riemannZeta ((1 + δ : ℝ) : ℂ)).re :=
      (log_riemannZeta_eq (s := 1 + δ) (by linarith)).symm
    refine ⟨?_, h2⟩
    let a : ℕ → ℝ := coefficient
    let f : ℕ → ℝ → ℝ := fun n x =>
      if 2 ≤ n then indicator (Ici (n : ℝ)) (fun t => a n * t ^ (-(δ + 1))) x else 0
    let μ : Measure ℝ := volume.restrict (Ioi (1 : ℝ))
    have hf_int : ∀ n : ℕ, Integrable (f n) μ := by
      intro n
      by_cases hn : 2 ≤ n
      · have h1n : (1 : ℝ) < n := by exact_mod_cast hn
        have hn_pos : (0 : ℝ) < n := by positivity
        have hint_rpow : IntegrableOn (fun t : ℝ => t ^ (-(δ + 1))) (Ioi (n : ℝ)) volume :=
          integrableOn_Ioi_rpow_of_lt (by linarith) hn_pos
        have hint_ici : IntegrableOn (fun t : ℝ => a n * t ^ (-(δ + 1))) (Ici (n : ℝ)) volume :=
          (hint_rpow.congr_set_ae Ioi_ae_eq_Ici.symm).const_mul (a n)
        have hinter : Ioi (1 : ℝ) ∩ Ici (n : ℝ) = Ici (n : ℝ) :=
          inter_eq_right.mpr (Ici_subset_Ioi.mpr h1n)
        have hint_on : IntegrableOn (fun t : ℝ => a n * t ^ (-(δ + 1))) (Ici (n : ℝ)) μ := by
          dsimp [IntegrableOn, μ]
          rw [Measure.restrict_restrict measurableSet_Ici, inter_comm, hinter]
          exact hint_ici
        simpa [f, hn] using (integrable_indicator_iff measurableSet_Ici).mpr hint_on
      · simp [f, hn]
    have hf_val : ∀ n : ℕ,
        ∫ x, f n x ∂μ = if 2 ≤ n then a n * ((n : ℝ) ^ (-δ) / δ) else 0 := by
      intro n
      by_cases hn : 2 ≤ n
      · have h1n : (1 : ℝ) < n := by exact_mod_cast hn
        have hn_pos : (0 : ℝ) < n := by positivity
        have hinter : Ioi (1 : ℝ) ∩ Ici (n : ℝ) = Ici (n : ℝ) :=
          inter_eq_right.mpr (Ici_subset_Ioi.mpr h1n)
        simp only [f, hn, ↓reduceIte, μ]
        rw [setIntegral_indicator measurableSet_Ici, hinter,
          setIntegral_congr_set Ioi_ae_eq_Ici.symm, integral_const_mul,
          integral_Ioi_rpow_of_lt (by linarith) hn_pos]
        have hpow : -(δ + 1) + 1 = -δ := by ring
        rw [hpow]
        congr 1
        field_simp
      · simp [f, hn]
    have hf_nonneg : ∀ n x, 0 ≤ f n x := by
      intro n x
      by_cases hn : 2 ≤ n
      · simp only [f, hn, ↓reduceIte]
        refine indicator_nonneg (fun t ht => ?_) _
        have ht_pos : 0 ≤ t := le_trans (Nat.cast_nonneg n) ht
        exact mul_nonneg (b n) (rpow_nonneg ht_pos _)
      · simp [f, hn]
    have hf_norm : ∀ n, ∫ x, ‖f n x‖ ∂μ = ∫ x, f n x ∂μ := by
      intro n
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      exact norm_of_nonneg (hf_nonneg n x)
    have hf_sum : Summable fun n => ∫ x, ‖f n x‖ ∂μ := by
      have hbase : Summable (fun n : ℕ => δ⁻¹ * ((n : ℝ) ^ (1 + δ))⁻¹) :=
        (summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + δ)).mul_left δ⁻¹
      refine hbase.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) (fun n => ?_)
      rw [hf_norm, hf_val]
      by_cases hn : 2 ≤ n
      · have hn_pos : (0 : ℝ) < n := by positivity
        have hle : a n ≤ (n : ℝ)⁻¹ := c hn
        have hrpow_pos : 0 ≤ (n : ℝ) ^ (-δ) / δ := by positivity
        have hpow_eq : (n : ℝ)⁻¹ * ((n : ℝ) ^ (-δ) / δ) = δ⁻¹ * ((n : ℝ) ^ (1 + δ))⁻¹ := by
          rw [rpow_add hn_pos, rpow_one, mul_inv, rpow_neg hn_pos.le]
          ring
        simp only [hn, ↓reduceIte]
        calc
          a n * ((n : ℝ) ^ (-δ) / δ) ≤ (n : ℝ)⁻¹ * ((n : ℝ) ^ (-δ) / δ) :=
            mul_le_mul_of_nonneg_right hle hrpow_pos
          _ = δ⁻¹ * ((n : ℝ) ^ (1 + δ))⁻¹ := hpow_eq
      · simp only [hn, ↓reduceIte]
        positivity
    have htsum_int : ∑' n, ∫ x, f n x ∂μ = ∫ x, ∑' n, f n x ∂μ :=
      integral_tsum_of_summable_integral_norm hf_int hf_sum
    have hx_eq : ∀ x ∈ Ioi (1 : ℝ),
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) * x ^ (-(δ + 1)) = ∑' n, f n x := by
      intro x hx
      rw [mem_Ioi] at hx
      have hx0 : 0 ≤ x := by linarith
      have hsum_Icc : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n = ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, a n := by
        refine (Finset.sum_subset (Finset.Icc_subset_Icc_left (by norm_num)) fun n hn hnin => ?_).symm
        simp only [Finset.mem_Icc] at hn hnin
        have hn1 : n = 1 := by omega
        subst hn1
        simp [a, coefficient]
      have hsupp : Function.support (fun n => f n x) ⊆ Finset.Icc 2 ⌊x⌋₊ := by
        intro n hn
        rw [Function.mem_support] at hn
        by_cases hn2 : 2 ≤ n
        · simp only [f, hn2, ↓reduceIte] at hn
          have hxmem : x ∈ Ici (n : ℝ) := by
            by_contra hxnot
            exact hn (indicator_of_notMem hxnot _)
          rw [mem_Ici, ← Nat.le_floor_iff hx0] at hxmem
          exact Finset.mem_Icc.mpr ⟨hn2, hxmem⟩
        · simp [f, hn2] at hn
      rw [tsum_eq_sum (s := Finset.Icc 2 ⌊x⌋₊) fun n hn => by
        by_contra h0
        exact hn (hsupp (Function.mem_support.mpr h0))]
      rw [hsum_Icc, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      have hle : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0).mp hn.2
      simp [f, hn.1, hle]
    have hint_eq : ∫ x in Ioi (1 : ℝ),
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) * x ^ (-(δ + 1)) = ∑' n, ∫ x, f n x ∂μ := by
      rw [htsum_int]
      exact setIntegral_congr_fun measurableSet_Ioi hx_eq
    rw [hint_eq, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [hf_val]
    by_cases hn : 2 ≤ n
    · have hn_pos : (0 : ℝ) < n := by positivity
      simp only [hn, ↓reduceIte, a, coefficient]
      rw [rpow_add hn_pos, rpow_one, rpow_neg hn_pos.le]
      field_simp
    · have hnlt : n = 0 ∨ n = 1 := by omega
      rcases hnlt with rfl | rfl <;> simp [hn]

  exact d
