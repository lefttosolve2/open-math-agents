import OMAStatements.S_mo_171524

open Filter Topology MeasureTheory Set
open scoped BigOperators

namespace OMA.S_mo_171524

private noncomputable def envelope (m : ℕ) : ℝ :=
  4 * Real.pi ^ 2 * (m + 1 : ℝ) ^ 4 * Real.exp (-(m + 1 : ℝ))

set_option maxHeartbeats 1000000 in
private theorem summable_envelope : Summable envelope := by
  have h : Summable (fun n : ℕ => (n : ℝ) ^ 4 * Real.exp (-(n : ℝ))) := by
    simpa only [neg_mul, one_mul] using
      Real.summable_pow_mul_exp_neg_nat_mul 4 (r := 1) zero_lt_one
  have hs : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-((m + 1 : ℕ) : ℝ))) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ 4 * Real.exp (-(n : ℝ))) 1).mpr h
  apply (hs.mul_left (4 * Real.pi ^ 2)).congr
  intro m
  simp only [envelope, Nat.cast_add, Nat.cast_one, mul_assoc]

private theorem term_pos (m : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 < term m u := by
  let r : ℝ := m + 1
  have hr : 1 ≤ r := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have har : 3 < Real.pi * r ^ 2 := by
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hr 2
    have hh := mul_le_mul_of_nonneg_left hsq Real.pi_pos.le
    norm_num at hh
    exact Real.pi_gt_three.trans_le hh
  change 0 < (4 * Real.pi ^ 2 * r ^ 4 * Real.exp (9 * u / 2) -
    6 * Real.pi * r ^ 2 * Real.exp (5 * u / 2)) *
    Real.exp (-Real.pi * r ^ 2 * Real.exp (2 * u))
  have hc : 6 * Real.pi * r ^ 2 < 4 * Real.pi ^ 2 * r ^ 4 := by
    calc
      _ = 6 * (Real.pi * r ^ 2) := by ring
      _ < (4 * (Real.pi * r ^ 2)) * (Real.pi * r ^ 2) :=
        mul_lt_mul_of_pos_right (by linarith) (by linarith)
      _ = _ := by ring
  apply mul_pos _ (Real.exp_pos _)
  apply sub_pos.mpr
  exact (mul_lt_mul_of_pos_right hc (Real.exp_pos _)).trans_le
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))

private theorem term_le_envelope (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    term m u ≤ envelope m * Real.exp (-(3 / 2) * u) := by
  let r : ℝ := m + 1
  have hr : 1 ≤ r := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hrs : r ≤ r ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ r by linarith) (show 0 ≤ r - 1 by linarith)]
  have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hsub : r ≤ Real.pi * r ^ 2 := hrs.trans (le_mul_of_one_le_left (sq_nonneg _) hπ)
  have hthree : 3 ≤ Real.pi * r ^ 2 := by
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hr 2
    have hh := mul_le_mul_of_nonneg_left hsq Real.pi_pos.le
    norm_num at hh
    exact Real.pi_gt_three.le.trans hh
  have he : r + 6 * u ≤ Real.pi * r ^ 2 * Real.exp (2 * u) := by
    calc
      r + 6 * u ≤ Real.pi * r ^ 2 + (2 * u) * (Real.pi * r ^ 2) := by
        apply add_le_add hsub
        convert mul_le_mul_of_nonneg_left hthree (by positivity : 0 ≤ 2 * u) using 1
        ring
      _ = Real.pi * r ^ 2 * (1 + 2 * u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp (2 * u))
        (by positivity)
  change (4 * Real.pi ^ 2 * r ^ 4 * Real.exp (9 * u / 2) -
    6 * Real.pi * r ^ 2 * Real.exp (5 * u / 2)) *
    Real.exp (-Real.pi * r ^ 2 * Real.exp (2 * u)) ≤
      4 * Real.pi ^ 2 * r ^ 4 * Real.exp (-r) * Real.exp (-(3 / 2) * u)
  calc
    _ ≤ 4 * Real.pi ^ 2 * r ^ 4 * Real.exp (9 * u / 2) *
        Real.exp (-Real.pi * r ^ 2 * Real.exp (2 * u)) :=
      mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (Real.exp_nonneg _)
    _ ≤ 4 * Real.pi ^ 2 * r ^ 4 * Real.exp (9 * u / 2) *
        Real.exp (-(r + 6 * u)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    _ = _ := by
      have heq : Real.exp (9 * u / 2) * Real.exp (-(r + 6 * u)) =
          Real.exp (-r) * Real.exp (-(3 / 2) * u) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [mul_assoc (4 * Real.pi ^ 2 * r ^ 4), heq, ← mul_assoc]

private theorem summable_term {u : ℝ} (hu : 0 ≤ u) : Summable (fun m => term m u) :=
  (summable_envelope.mul_right (Real.exp (-(3 / 2) * u))).of_nonneg_of_le
    (fun m => (term_pos m hu).le) (fun m => term_le_envelope m hu)

private theorem phi_pos {u : ℝ} (hu : 0 ≤ u) : 0 < phi u :=
  (summable_term hu).tsum_pos (fun m => (term_pos m hu).le) 0 (term_pos 0 hu)

private theorem phi_bound {u : ℝ} (hu : 0 ≤ u) :
    phi u ≤ (∑' m : ℕ, envelope m) * Real.exp (-(3 / 2) * u) := by
  rw [← tsum_mul_right]
  exact (summable_term hu).tsum_le_tsum (fun m => term_le_envelope m hu)
    (summable_envelope.mul_right _)

private noncomputable def positiveVolume : Measure ℝ := volume.restrict (Ioi 0)

private theorem ae_pos : ∀ᵐ u ∂positiveVolume, 0 < u :=
  ae_restrict_mem measurableSet_Ioi

private theorem phi_aemeasurable : AEMeasurable phi positiveVolume := by
  apply aemeasurable_of_tendsto_metrizable_ae'
    (f := fun n u => ∑ m ∈ Finset.range n, term m u)
  · intro n
    apply Measurable.aemeasurable
    apply Finset.measurable_sum _
    intro m _
    unfold term
    fun_prop
  · filter_upwards [ae_pos] with u hu
    exact (summable_term hu.le).hasSum.tendsto_sum_nat

private theorem integrable_moment (k : ℕ) :
    Integrable (fun u : ℝ => u ^ k * phi u) positiveVolume := by
  have hg : Integrable (fun u : ℝ => u ^ k * Real.exp (-(3 / 2) * u)) positiveVolume := by
    change IntegrableOn _ (Ioi (0 : ℝ)) volume
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ)) (b := 3 / 2)
        (by linarith [Nat.cast_nonneg (α := ℝ) k] : -1 < (k : ℝ)) zero_lt_one (by norm_num))
  apply (hg.const_mul (∑' m : ℕ, envelope m)).mono'
    ((aemeasurable_id.pow_const _).mul phi_aemeasurable).aestronglyMeasurable
  filter_upwards [ae_pos] with u hu
  change ‖u ^ k * phi u‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hu.le _) (phi_pos hu.le).le)]
  calc
    u ^ k * phi u ≤ u ^ k * ((∑' m : ℕ, envelope m) * Real.exp (-(3 / 2) * u)) :=
      mul_le_mul_of_nonneg_left (phi_bound hu.le) (pow_nonneg hu.le _)
    _ = _ := by ring

private theorem moment_nonneg_ae (k : ℕ) :
    ∀ᵐ u ∂positiveVolume, 0 ≤ u ^ k * phi u :=
  ae_pos.mono fun _ hu => mul_nonneg (pow_nonneg hu.le _) (phi_pos hu.le).le

-- Nonzero mass on every interval to the right of the origin.
private theorem moment_tail {R : ℝ} (hR : 0 < R) :
    ∃ c > 0, ∀ k : ℕ, c * R ^ k ≤ moment k := by
  let J := Ioo R (R + 1)
  have hJ : J ⊆ Ioi (0 : ℝ) := fun _ hu => hR.trans hu.1
  have hφall : IntegrableOn phi (Ioi (0 : ℝ)) volume := by
    change Integrable phi positiveVolume
    simpa only [pow_zero, one_mul] using integrable_moment 0
  have hφ : IntegrableOn phi J volume := hφall.mono_set hJ
  have hφpos : 0 < ∫ u in J, phi u := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioo).mono fun _ hu => (phi_pos (hJ hu).le).le) hφ).mpr
    have hsupport : Function.support phi ∩ J = J :=
      inter_eq_right.mpr fun _ hu => (phi_pos (hJ hu).le).ne'
    rw [hsupport, Real.volume_Ioo]
    simp
  refine ⟨2 * ∫ u in J, phi u, by positivity, fun k => ?_⟩
  have hkiall : IntegrableOn (fun u : ℝ => u ^ k * phi u) (Ioi (0 : ℝ)) volume :=
    integrable_moment k
  have hki : IntegrableOn (fun u : ℝ => u ^ k * phi u) J volume := hkiall.mono_set hJ
  have hl : ∫ u in J, R ^ k * phi u ≤ ∫ u in J, u ^ k * phi u := by
    apply integral_mono_ae (hφ.const_mul _) hki
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hu.1.le _) (phi_pos (hJ hu).le).le
  have hg := setIntegral_mono_set hkiall (moment_nonneg_ae k) hJ.eventuallyLE
  rw [integral_const_mul] at hl
  unfold moment
  linarith

private theorem moment_pos (k : ℕ) : 0 < moment k := by
  obtain ⟨c, hc, h⟩ := moment_tail (R := 1) zero_lt_one
  exact hc.trans_le (by simpa only [one_pow, mul_one] using h k)

private theorem moment_upper (R : ℝ) (hR : 0 < R) (k : ℕ) :
    moment k ≤ R ^ k * moment 0 + R⁻¹ * moment (k + 1) := by
  have hi0 : Integrable phi positiveVolume := by
    simpa only [pow_zero, one_mul] using integrable_moment 0
  have hi := (hi0.const_mul (R ^ k)).add ((integrable_moment (k + 1)).const_mul R⁻¹)
  have hm : (∫ u, u ^ k * phi u ∂positiveVolume) ≤
      ∫ u, R ^ k * phi u + R⁻¹ * (u ^ (k + 1) * phi u) ∂positiveVolume := by
    apply integral_mono_ae (integrable_moment k) hi
    filter_upwards [ae_pos] with u hu
    by_cases h : u ≤ R
    · calc
        u ^ k * phi u ≤ R ^ k * phi u :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le h _) (phi_pos hu.le).le
        _ ≤ _ := le_add_of_nonneg_right (by positivity [phi_pos hu.le])
    · have huR : R ≤ u := le_of_not_ge h
      have hmul : 1 ≤ R⁻¹ * u := by rwa [← div_eq_inv_mul, le_div_iff₀ hR, one_mul]
      calc
        u ^ k * phi u ≤ (R⁻¹ * u) * (u ^ k * phi u) :=
          le_mul_of_one_le_left (by positivity [phi_pos hu.le]) hmul
        _ = R⁻¹ * (u ^ (k + 1) * phi u) := by rw [pow_succ]; ring
        _ ≤ _ := le_add_of_nonneg_left (by positivity [phi_pos hu.le])
  rw [integral_add (hi0.const_mul _) ((integrable_moment (k + 1)).const_mul _),
    integral_const_mul, integral_const_mul] at hm
  unfold moment
  simp only [pow_zero, one_mul]
  change 2 * (∫ u, u ^ k * phi u ∂positiveVolume) ≤
    R ^ k * (2 * ∫ u, phi u ∂positiveVolume) + R⁻¹ * (2 * ∫ u, u ^ (k + 1) * phi u ∂positiveVolume)
  linarith

private theorem eventually_moment_ratio {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k : ℕ in atTop, moment k ≤ r * moment (k + 1) := by
  let R : ℝ := 2 / r
  have hR : 0 < R := div_pos (by norm_num) hr
  obtain ⟨c, hc, htail⟩ := moment_tail (show 0 < 2 * R by positivity)
  have ht : Tendsto (fun k : ℕ => c * (2 : ℝ) ^ k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop hc
  filter_upwards [ht.eventually_ge_atTop (2 * moment 0)] with k hk
  have ha : 2 * (R ^ k * moment 0) ≤ moment k := by
    calc
      _ = (2 * moment 0) * R ^ k := by ring
      _ ≤ (c * 2 ^ k) * R ^ k := mul_le_mul_of_nonneg_right hk (pow_nonneg hR.le _)
      _ = c * (2 * R) ^ k := by rw [mul_pow, mul_assoc]
      _ ≤ _ := htail _
  have hinv : R⁻¹ = r / 2 := by simp [R, inv_div]
  have hb := moment_upper R hR k
  rw [hinv] at hb
  linarith

private noncomputable def coefficient (k : ℕ) : ℝ := moment k / k.factorial

private theorem coefficient_pos (k : ℕ) : 0 < coefficient k :=
  div_pos (moment_pos k) (by exact_mod_cast Nat.factorial_pos k)

private theorem eventually_scaled_ratio {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ∀ k < n, coefficient k ≤ r * (n : ℝ) * coefficient (k + 1) := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_moment_ratio hr)
  have hfixed (k : ℕ) :
      ∀ᶠ n : ℕ in atTop, coefficient k ≤ r * (n : ℝ) * coefficient (k + 1) := by
    have ht : Tendsto (fun n : ℕ => (r * coefficient (k + 1)) * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos hr (coefficient_pos _))
    filter_upwards [ht.eventually_ge_atTop (coefficient k)] with n hn
    calc
      _ ≤ (r * coefficient (k + 1)) * (n : ℝ) := hn
      _ = _ := by ring
  filter_upwards [(eventually_all_finset (Finset.range K)).mpr (fun k _ => hfixed k)] with n hn
  intro k hkn
  by_cases hk : k < K
  · exact hn k (Finset.mem_range.mpr hk)
  · have hmoment := hK k (le_of_not_gt hk)
    have hfac : 0 < ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
    have hc : coefficient k = (k + 1 : ℝ) * (moment k / ((k + 1).factorial : ℝ)) := by
      unfold coefficient
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
      field_simp
    calc
      _ = (k + 1 : ℝ) * (moment k / ((k + 1).factorial : ℝ)) := hc
      _ ≤ (n : ℝ) * (moment k / ((k + 1).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.succ_le_of_lt hkn) (div_nonneg (moment_pos k).le hfac.le)
      _ ≤ (n : ℝ) * (r * moment (k + 1) / ((k + 1).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmoment hfac.le) (Nat.cast_nonneg n)
      _ = _ := by unfold coefficient; ring

private theorem coeff_of_top_index {step offset m : ℕ} (hstep : 0 < step) (sign : ℂ) :
    (sectionPolynomial step offset sign m).coeff (step * m + offset) =
      sign ^ m * (coefficient (step * m + offset) : ℂ) := by
  classical
  simp only [sectionPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (Nat.lt_succ_self m))]
  · simp [coefficient]
  · intro j _ hj
    have hne : step * m + offset ≠ step * j + offset :=
      fun h => hj ((Nat.mul_left_cancel hstep (Nat.add_right_cancel h)).symm)
    rw [if_neg hne]

private theorem roots_exist {step offset m : ℕ} (hstep : 0 < step)
    {sign : ℂ} (hsign : ‖sign‖ = 1) (hn : 0 < step * m + offset) :
    ∃ z : ℂ, (sectionPolynomial step offset sign m).eval (((step * m + offset : ℕ) : ℂ) * z) = 0 := by
  have hs : sign ≠ 0 := by
    intro h
    simp [h] at hsign
  have hd : 0 < (sectionPolynomial step offset sign m).natDegree :=
    hn.trans_le (Polynomial.le_natDegree_of_ne_zero (by
      rw [coeff_of_top_index hstep]
      exact mul_ne_zero (pow_ne_zero _ hs)
        (Complex.ofReal_ne_zero.mpr (coefficient_pos _).ne')))
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root _ (Polynomial.natDegree_pos_iff_degree_pos.mp hd).ne'
  have hn' : ((step * m + offset : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨w / ((step * m + offset : ℕ) : ℂ), ?_⟩
  rwa [mul_div_cancel₀ w hn']

private noncomputable def sectionTerm (step offset : ℕ) (sign w : ℂ) (j : ℕ) : ℂ :=
  sign ^ j * (coefficient (step * j + offset) : ℂ) * w ^ (step * j + offset)

private theorem eval_section (step offset m : ℕ) (sign w : ℂ) :
    (sectionPolynomial step offset sign m).eval w =
      ∑ j ∈ Finset.range (m + 1), sectionTerm step offset sign w j := by
  simp [sectionPolynomial, sectionTerm, coefficient, Polynomial.eval_finsetSum]

private theorem root_small {step offset m : ℕ} (hstep : 0 < step) {sign : ℂ} (hsign : ‖sign‖ = 1)
    {ε : ℝ} (hε : 0 < ε) (hn : 0 < step * m + offset)
    (hratio : ∀ k < step * m + offset,
      coefficient k ≤ (ε / 3) * ((step * m + offset : ℕ) : ℝ) * coefficient (k + 1))
    (z : ℂ) (hz : (sectionPolynomial step offset sign m).eval
      (((step * m + offset : ℕ) : ℂ) * z) = 0) : ‖z‖ < ε := by
  by_contra hroot
  have hroot' : ε ≤ ‖z‖ := le_of_not_gt hroot
  let n := step * m + offset
  let w := (n : ℂ) * z
  let s : ℝ := ‖w‖
  have hs_eq : s = (n : ℝ) * ‖z‖ := by simp [s, w]
  have hs_pos : 0 < s := by rw [hs_eq]; exact mul_pos (by exact_mod_cast hn) (hε.trans_le hroot')
  have hs_bound : (ε / 3) * (n : ℝ) ≤ s / 3 := by
    rw [hs_eq]
    linarith [mul_le_mul_of_nonneg_left hroot' (Nat.cast_nonneg (α := ℝ) n)]
  let D (k : ℕ) := coefficient k * s ^ k
  have hD k : 0 < D k := mul_pos (coefficient_pos _) (pow_pos hs_pos _)
  have hDsucc (k : ℕ) (hk : k < n) : D k ≤ D (k + 1) / 3 := by
    calc
      D k ≤ ((ε / 3) * (n : ℝ) * coefficient (k + 1)) * s ^ k :=
        mul_le_mul_of_nonneg_right (hratio k hk) (pow_nonneg hs_pos.le _)
      _ = (coefficient (k + 1) * s ^ k) * ((ε / 3) * (n : ℝ)) := by ring
      _ ≤ (coefficient (k + 1) * s ^ k) * (s / 3) :=
        mul_le_mul_of_nonneg_left hs_bound (by positivity [coefficient_pos (k + 1)])
      _ = D (k + 1) / 3 := by dsimp [D]; rw [pow_succ]; ring
  have hmon : MonotoneOn D (Iic n) := by
    apply monotoneOn_of_le_succ ordConnected_Iic
    intro k _ _ hk
    have hk' : k < n := hk
    change D k ≤ D (k + 1)
    linarith [hDsucc k hk', hD (k + 1)]
  let M (j : ℕ) := D (step * j + offset)
  have hMsucc (j : ℕ) (hj : j < m) : M j ≤ M (j + 1) / 3 := by
    have hle : step * j + offset + 1 ≤ step * (j + 1) + offset := by
      rw [Nat.mul_succ]
      omega
    have hl : step * (j + 1) + offset ≤ n :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hj)) _
    exact (hDsucc _ (hle.trans hl)).trans
      (div_le_div_of_nonneg_right (hmon (hle.trans hl) hl hle) (by norm_num))
  have hsum : ∀ j ≤ m, (∑ i ∈ Finset.range j, M i) ≤ M j / 2 := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa only [Finset.range_zero, Finset.sum_empty] using
        (div_nonneg (hD (step * 0 + offset)).le (by norm_num : (0 : ℝ) ≤ 2))
    | succ j ih =>
      intro hj
      rw [Finset.sum_range_succ]
      linarith [ih (Nat.le_of_succ_le hj), hMsucc j (Nat.lt_of_succ_le hj)]
  have term_norm (j : ℕ) : ‖sectionTerm step offset sign w j‖ = M j := by
    simp [sectionTerm, M, D, s, norm_pow, hsign, Complex.norm_real,
      Real.norm_of_nonneg (coefficient_pos _).le]
  change (sectionPolynomial step offset sign m).eval w = 0 at hz
  rw [eval_section, Finset.sum_range_succ] at hz
  have hlast : sectionTerm step offset sign w m =
      -(∑ j ∈ Finset.range m, sectionTerm step offset sign w j) := by
    linear_combination hz
  have hbound : M m ≤ ∑ j ∈ Finset.range m, M j := by
    rw [← term_norm m, hlast, norm_neg]
    simpa only [term_norm] using norm_sum_le (Finset.range m) (sectionTerm step offset sign w)
  linarith [hsum m le_rfl, hD (step * m + offset)]

private theorem collapse {step offset : ℕ} (hstep : 0 < step) {sign : ℂ}
    (hsign : ‖sign‖ = 1) :
    rootsCollapse (sectionPolynomial step offset sign) (fun m => step * m + offset) := by
  refine ⟨fun _ => roots_exist hstep hsign, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_scaled_ratio (show 0 < ε / 3 by positivity))
  filter_upwards [eventually_ge_atTop (max N 1)] with m hm
  have hmn : m ≤ step * m + offset := by
    calc
      m = 1 * m := (one_mul m).symm
      _ ≤ step * m := Nat.mul_le_mul_right _ hstep
      _ ≤ _ := Nat.le_add_right _ _
  exact root_small hstep hsign hε
    ((Nat.one_le_iff_ne_zero.mpr (by omega : m ≠ 0)).trans hmn)
    (hN _ ((le_max_left _ _).trans (hm.trans hmn)))

end OMA.S_mo_171524

open OMA.S_mo_171524

theorem OMA.solution : type_of% @OMA.S_mo_171524.main := by
  refine ⟨?_, ?_, ?_⟩
  · change rootsCollapse (sectionPolynomial 1 0 1) (fun m => m)
    simpa only [one_mul, add_zero] using
      (collapse (step := 1) (offset := 0) (sign := 1) (by decide) norm_one)
  · simpa only [add_zero] using
      (collapse (step := 2) (offset := 0) (sign := -1) (by decide) (by simp))
  · exact collapse (step := 2) (offset := 1) (sign := -1) (by decide) (by simp)
