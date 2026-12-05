import OMAStatements.S_mo_357484
import Mathlib

/-!
All four claims fail. Take the uniform probability on `Fin 8`, a variable `Z` equal to `2`, `-2`
with probability `1/8` each and `0` otherwise (mean `0`, variance `1`, bounded), and let every
coordinate of `X n` equal `Z`. Then `||X n|| = √n |Z|`, so `E ||X n|| = √n / 2`, and
`(||X n|| - √n)^2 = n`, `(||X n|| / √n - 1)^2 = 1`, which keeps both Orlicz norms at least `1`.
-/

open MeasureTheory Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357484.main) := by
  let P : Measure (Fin 8) := (8 : ENNReal)⁻¹ • Measure.count
  have hPuniv : P Set.univ = 1 := by
    show ((8 : ENNReal)⁻¹ • Measure.count) Set.univ = 1
    rw [Measure.smul_apply, ← Finset.coe_univ, Measure.count_apply_finset, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hP : IsProbabilityMeasure P := ⟨hPuniv⟩
  have hsing : ∀ ω : Fin 8, P.real {ω} = 1 / 8 := by
    intro ω
    show (((8 : ENNReal)⁻¹ • Measure.count) {ω}).toReal = 1 / 8
    rw [Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, one_div]
  have hint : ∀ g : Fin 8 → ℝ, ∫ ω, g ω ∂P = (∑ ω, g ω) / 8 := by
    intro g
    have hg : Integrable g P := Integrable.of_finite
    rw [integral_fintype hg, Finset.sum_div]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    rw [hsing ω, smul_eq_mul]
    ring
  let Z : Fin 8 → ℝ := fun ω => if ω = 0 then 2 else if ω = 1 then -2 else 0
  have hZcases : ∀ ω, Z ω = 2 ∨ Z ω = -2 ∨ Z ω = 0 := by
    intro ω
    simp only [Z]
    split_ifs <;> norm_num
  have hZabs : ∀ ω, |Z ω| ≤ 2 := by
    intro ω
    rcases hZcases ω with h | h | h <;> rw [h] <;> norm_num
  have hZsq : ∀ ω, (|Z ω| - 1) ^ 2 = 1 := by
    intro ω
    rcases hZcases ω with h | h | h <;> rw [h] <;> norm_num
  have hne : (2 : Fin 8) ≠ 0 ∧ (3 : Fin 8) ≠ 0 ∧ (4 : Fin 8) ≠ 0 ∧ (5 : Fin 8) ≠ 0 ∧
      (6 : Fin 8) ≠ 0 ∧ (7 : Fin 8) ≠ 0 ∧ (2 : Fin 8) ≠ 1 ∧ (3 : Fin 8) ≠ 1 ∧
      (4 : Fin 8) ≠ 1 ∧ (5 : Fin 8) ≠ 1 ∧ (6 : Fin 8) ≠ 1 ∧ (7 : Fin 8) ≠ 1 := by decide
  have hsumZ : ∑ ω, Z ω = 0 := by norm_num [Fin.sum_univ_eight, Z, hne]
  have hsumZ2 : ∑ ω, Z ω ^ 2 = 8 := by norm_num [Fin.sum_univ_eight, Z, hne]
  have hsumabs : ∑ ω, |Z ω| = 4 := by norm_num [Fin.sum_univ_eight, Z, hne]
  let X : (n : ℕ) → Fin 8 → Fin n → ℝ := fun _ ω _ => Z ω
  have htail : ∀ (V : Fin 8 → ℝ) (B c : ℝ), 0 < c → (∀ ω, |V ω| ≤ B) → c * B ^ 2 ≤ 1 / 2 →
      OMA.S_mo_357484.TailBound P V c := by
    intro V B c hc hB hcB
    unfold OMA.S_mo_357484.TailBound
    intro t ht
    by_cases htB : t ≤ B
    · have h1 : c * t ^ 2 ≤ 1 / 2 := by
        have h0 : t ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ ht htB 2
        have h5 := mul_le_mul_of_nonneg_left h0 hc.le
        linarith
      have h2 : (1 : ℝ) / 2 ≤ Real.exp (-(c * t ^ 2)) := by
        have h3 := Real.add_one_le_exp (-(1 / 2) : ℝ)
        have h4 : Real.exp (-(1 / 2)) ≤ Real.exp (-(c * t ^ 2)) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith
      calc P {ω | t ≤ |V ω|} ≤ P Set.univ := measure_mono (Set.subset_univ _)
        _ = ENNReal.ofReal 1 := by rw [hPuniv, ENNReal.ofReal_one]
        _ ≤ ENNReal.ofReal (2 * Real.exp (-(c * t ^ 2))) := ENNReal.ofReal_le_ofReal (by linarith)
    · have hempty : {ω | t ≤ |V ω|} = ∅ := by
        refine Set.eq_empty_of_forall_notMem (fun ω hω => ?_)
        have h6 : t ≤ |V ω| := hω
        have h7 := hB ω
        exact htB (le_trans h6 h7)
      rw [hempty, measure_empty]
      exact zero_le
  have hadm : OMA.S_mo_357484.Admissible P X := by
    unfold OMA.S_mo_357484.Admissible
    refine ⟨fun n => measurable_of_finite _, fun n i => ⟨Integrable.of_finite, ?_⟩,
      fun n i => ⟨Integrable.of_finite, ?_⟩, ⟨1 / 8, by norm_num, fun n i => ?_⟩, fun n x => ?_⟩
    · show ∫ ω, Z ω ∂P = 0
      rw [hint, hsumZ, zero_div]
    · show ∫ ω, Z ω ^ 2 ∂P = 1
      rw [hint, hsumZ2]
      norm_num
    · exact htail _ 2 _ (by norm_num) (fun ω => hZabs ω) (by norm_num)
    · unfold OMA.S_mo_357484.Subgaussian
      have hrw : (fun ω => ∑ i, X n ω i * x i) = fun ω => Z ω * ∑ i, x i := by
        funext ω
        show ∑ i, Z ω * x i = Z ω * ∑ i, x i
        rw [Finset.mul_sum]
      rw [hrw]
      refine ⟨1 / (8 * (∑ i, x i) ^ 2 + 1), by positivity,
        htail _ (2 * |∑ i, x i|) _ (by positivity) (fun ω => ?_) ?_⟩
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hZabs ω) (abs_nonneg _)
      · rw [mul_pow, sq_abs, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (∑ i, x i)]
  have hnorm : ∀ n : ℕ, ∀ ω, OMA.S_mo_357484.euclNorm (X n ω) = Real.sqrt n * |Z ω| := by
    intro n ω
    show Real.sqrt (∑ _i : Fin n, Z ω ^ 2) = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq_eq_abs]
  have hE : ∀ n : ℕ, ∫ ω, OMA.S_mo_357484.euclNorm (X n ω) ∂P = Real.sqrt n / 2 := by
    intro n
    rw [hint]
    simp_rw [hnorm n]
    rw [← Finset.mul_sum, hsumabs]
    ring
  have hsq : ∀ n : ℕ, 4 ≤ n → 2 ≤ Real.sqrt n := fun n hn => by
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n), Real.sqrt_nonneg (n : ℝ)]
  have hpsi : ∀ (V : Fin 8 → ℝ) (m : ℝ), 1 ≤ m → (∀ ω, V ω ^ 2 = m) →
      1 ≤ OMA.S_mo_357484.psi2 P V := by
    intro V m hm hV
    have hlin : ∀ t : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (V ω ^ 2 / t ^ 2)) ∂P
        = ENNReal.ofReal (Real.exp (m / t ^ 2)) := by
      intro t
      simp_rw [hV]
      rw [lintegral_const, hPuniv, mul_one]
    unfold OMA.S_mo_357484.psi2
    apply le_csInf
    · have hm0 : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by linarith)
      refine ⟨2 * Real.sqrt m, show _ ∧ _ from ⟨by linarith, ?_⟩⟩
      rw [hlin]
      have hsq2 : (2 * Real.sqrt m) ^ 2 = 4 * m := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        norm_num
      have h4 : m / (4 * m) = 1 / 4 := by
        rw [div_eq_div_iff (mul_pos four_pos (by linarith)).ne' (by norm_num)]
        ring
      rw [hsq2, h4]
      have he : Real.exp (1 / 4) ≤ 2 := by
        have h1 := Real.add_one_le_exp (-(1 / 4) : ℝ)
        have h2 : Real.exp (1 / 4) * Real.exp (-(1 / 4)) = 1 := by
          rw [← Real.exp_add]
          norm_num
        nlinarith [Real.exp_pos (1 / 4 : ℝ)]
      calc ENNReal.ofReal (Real.exp (1 / 4)) ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal he
        _ = 2 := ENNReal.ofReal_ofNat 2
    · rintro t ⟨ht0, ht⟩
      by_contra hlt
      rw [not_le] at hlt
      rw [hlin] at ht
      have hgt : 1 < m / t ^ 2 := by
        rw [lt_div_iff₀ (by positivity)]
        nlinarith
      have he : (2 : ℝ) < Real.exp (m / t ^ 2) := by
        have := Real.add_one_lt_exp (lt_trans one_pos hgt).ne'
        linarith
      have h2 : ENNReal.ofReal 2 < ENNReal.ofReal (Real.exp (m / t ^ 2)) :=
        (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr he
      rw [ENNReal.ofReal_ofNat 2] at h2
      exact absurd ht (not_le.mpr h2)
  intro hmain
  rcases hmain with h | h | h | h
  · unfold OMA.S_mo_357484.Claim1a at h
    have h1 := h (Fin 8) P X hadm
    simp only [hE] at h1
    obtain ⟨n, hn1, hn2⟩ :=
      ((h1.eventually (Metric.ball_mem_nhds 0 one_pos)).and (eventually_ge_atTop 4)).exists
    simp only [Real.dist_eq, sub_zero] at hn1
    have h4 := hsq n hn2
    rw [abs_lt] at hn1
    linarith [hn1.1]
  · unfold OMA.S_mo_357484.Claim1b at h
    have h1 := h (Fin 8) P X hadm
    simp only [hE] at h1
    obtain ⟨n, hn1, hn2⟩ :=
      ((h1.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 4))).and
        (eventually_ge_atTop 4)).exists
    simp only [Real.dist_eq] at hn1
    have hne : Real.sqrt n ≠ 0 := (lt_of_lt_of_le two_pos (hsq n hn2)).ne'
    rw [div_right_comm, div_self hne] at hn1
    norm_num at hn1
  · unfold OMA.S_mo_357484.Claim2a at h
    have h1 := h (Fin 8) P X hadm
    obtain ⟨n, hn1, hn2⟩ :=
      ((h1.eventually (Metric.ball_mem_nhds 0 one_pos)).and (eventually_ge_atTop 4)).exists
    simp only [Real.dist_eq, sub_zero] at hn1
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hge := hpsi (fun ω => OMA.S_mo_357484.euclNorm (X n ω) - Real.sqrt n) n hn1'
      (fun ω => by
        show (OMA.S_mo_357484.euclNorm (X n ω) - Real.sqrt n) ^ 2 = n
        rw [hnorm n ω, show Real.sqrt n * |Z ω| - Real.sqrt n = Real.sqrt n * (|Z ω| - 1) by ring,
          mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), hZsq ω, mul_one])
    exact absurd (lt_of_le_of_lt (le_abs_self _) hn1) (not_lt.mpr hge)
  · unfold OMA.S_mo_357484.Claim2b at h
    have h1 := h (Fin 8) P X hadm
    obtain ⟨n, hn1, hn2⟩ :=
      ((h1.eventually (Metric.ball_mem_nhds 0 one_pos)).and (eventually_ge_atTop 4)).exists
    simp only [Real.dist_eq, sub_zero] at hn1
    have hne : Real.sqrt n ≠ 0 := (lt_of_lt_of_le two_pos (hsq n hn2)).ne'
    have hge := hpsi (fun ω => OMA.S_mo_357484.euclNorm (X n ω) / Real.sqrt n - 1) 1 le_rfl
      (fun ω => by
        show (OMA.S_mo_357484.euclNorm (X n ω) / Real.sqrt n - 1) ^ 2 = 1
        rw [hnorm n ω, mul_div_cancel_left₀ _ hne, hZsq ω])
    exact absurd (lt_of_le_of_lt (le_abs_self _) hn1) (not_lt.mpr hge)
