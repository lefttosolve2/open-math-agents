import OMAStatements.S_mo_450690

namespace OMA.X_mo_450690

open OMA.S_mo_450690 MeasureTheory Set

abbrev State := Option (Fin 10000)

def coeff (x : State) (_ : Fin 1) : ℝ :=
  match x with
  | none => 0
  | some _ => 10000

noncomputable def mass (t : ℝ) : ℝ := 10000 * Real.exp (-(10000 * t))

noncomputable def partition (t : ℝ) : ℝ := 1 + mass t

noncomputable def normalization : ℝ := ∫ t in 0..1, partition t

noncomputable def entropyAt (t d : ℝ) : ℝ :=
  partition t / d * Real.log d + mass t / d * (10000 * t)

lemma mass_pos (t : ℝ) : 0 < mass t :=
  mul_pos (by norm_num) (Real.exp_pos _)

lemma partition_pos (t : ℝ) : 0 < partition t := by
  unfold partition
  linarith [mass_pos t]

lemma continuous_mass : Continuous mass := by
  unfold mass
  fun_prop

lemma continuous_partition : Continuous partition :=
  continuous_const.add continuous_mass

lemma integrate_cube (g : ℝ → ℝ) :
    (∫ w in cube 1, g (w 0)) = ∫ t in 0..1, g t := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : (e ⁻¹' Icc (0 : ℝ) 1) = cube 1 := by
    ext w
    change (0 ≤ w 0 ∧ w 0 ≤ 1) ↔ (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ 1)
    refine ⟨fun h => ⟨fun i => ?_, fun i => ?_⟩, fun h => ⟨h.1 0, h.2 0⟩⟩
    · rw [Subsingleton.elim i 0]
      exact h.1
    · rw [Subsingleton.elim i 0]
      exact h.2
  have hi := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    e.measurableEmbedding g (Icc (0 : ℝ) 1)
  change (∫ w in e ⁻¹' Icc (0 : ℝ) 1, g (w 0)) = ∫ t in Icc (0 : ℝ) 1, g t at hi
  rw [he, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one] at hi
  exact hi

lemma boltzmann_none (w : Fin 1 → ℝ) :
    Real.exp (-1 * J coeff none w) = 1 := by simp [J, coeff]

lemma boltzmann_some (i : Fin 10000) (w : Fin 1 → ℝ) :
    Real.exp (-1 * J coeff (some i) w) = Real.exp (-(10000 * w 0)) := by
  simp [J, coeff]

lemma Z_eq (w : Fin 1 → ℝ) : Z coeff 1 w = partition (w 0) := by
  unfold Z
  rw [Fintype.sum_option]
  simp only [boltzmann_none, boltzmann_some, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, partition, mass]

lemma normalization_eq : normalization = 2 - Real.exp (-10000) := by
  have hd (t : ℝ) :
      HasDerivAt (fun t => t - Real.exp (-10000 * t)) (partition t) t := by
    have hlinear : HasDerivAt (fun t : ℝ => -10000 * t) (-10000) t := by
      simpa using (hasDerivAt_id t).const_mul (-10000 : ℝ)
    have he := (Real.hasDerivAt_exp (-10000 * t)).comp t hlinear
    have hh : HasDerivAt (fun x : ℝ => x - Real.exp (-10000 * x))
        (1 - Real.exp (-10000 * t) * (-10000)) t :=
      (hasDerivAt_id t).sub he
    convert hh using 1
    unfold partition mass
    ring_nf
  unfold normalization
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (continuous_partition.intervalIntegrable 0 1)]
  norm_num
  ring

lemma exp_nat_lower (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  rw [← mul_one (↑n : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le n

lemma normalization_lower : 3 / 2 ≤ normalization := by
  have h : Real.exp (-10000) ≤ (1 / 2 : ℝ) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 10000)))
  rw [normalization_eq]
  linarith

lemma normalization_pos : 0 < normalization := by linarith [normalization_lower]

lemma entropy_formula (t d : ℝ) (hd : 0 < d) :
    -(1 / d * Real.log (1 / d) +
      10000 * (Real.exp (-(10000 * t)) / d * Real.log (Real.exp (-(10000 * t)) / d))) =
      entropyAt t d := by
  rw [Real.log_div one_ne_zero hd.ne', Real.log_one,
    Real.log_div (Real.exp_pos _).ne' hd.ne', Real.log_exp]
  unfold entropyAt partition mass
  ring

lemma entropy_of_weights (w : Fin 1 → ℝ) {d : ℝ} (hd : 0 < d) :
    -(∑ x : State, (Real.exp (-1 * J coeff x w) / d) *
      Real.log (Real.exp (-1 * J coeff x w) / d)) = entropyAt (w 0) d := by
  rw [Fintype.sum_option]
  simpa only [boltzmann_none, boltzmann_some, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using entropy_formula (w 0) d hd

lemma quenched_eq : Hq coeff 1 = ∫ t in 0..1, entropyAt t (partition t) := by
  unfold Hq
  rw [← integral_neg]
  calc
    _ = ∫ w in cube 1, entropyAt (w 0) (partition (w 0)) := by
      apply integral_congr_ae
      filter_upwards with w
      unfold gibbs
      simp_rw [Z_eq]
      exact entropy_of_weights w (partition_pos _)
    _ = _ := integrate_cube (fun t => entropyAt t (partition t))

lemma nu_eq (w : Fin 1 → ℝ) : nu coeff 1 w = partition (w 0) / normalization := by
  unfold nu
  simp_rw [Z_eq]
  rw [integrate_cube]
  rfl

lemma annealed_eq : Ha coeff 1 = ∫ t in 0..1, entropyAt t normalization := by
  unfold Ha
  rw [← integral_neg]
  calc
    _ = ∫ w in cube 1, entropyAt (w 0) normalization := by
      apply integral_congr_ae
      filter_upwards with w
      have hweight (x : State) :
          gibbs coeff 1 x w * nu coeff 1 w = Real.exp (-1 * J coeff x w) / normalization := by
        rw [nu_eq, gibbs, Z_eq]
        field_simp [(partition_pos (w 0)).ne', normalization_pos.ne']
      simp_rw [hweight]
      exact entropy_of_weights w normalization_pos
    _ = _ := integrate_cube (fun t => entropyAt t normalization)

lemma log_normalization : 1 / 3 ≤ Real.log normalization := by
  calc
    (1 : ℝ) / 3 ≤ Real.log (3 / 2) := by
      have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
      norm_num at h ⊢
      linarith
    _ ≤ _ := Real.log_le_log (by norm_num) normalization_lower

lemma annealed_lower : 1 / 3 ≤ Ha coeff 1 := by
  rw [annealed_eq]
  let G : ℝ → ℝ := fun t => partition t / normalization * Real.log normalization
  have hG : Continuous G := (continuous_partition.div_const _).mul continuous_const
  have hE : Continuous (fun t => entropyAt t normalization) := by
    unfold entropyAt
    exact hG.add ((continuous_mass.div_const _).mul (continuous_const.mul continuous_id))
  have hI : (∫ t in 0..1, G t) = Real.log normalization := by
    unfold G
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div]
    change normalization / normalization * Real.log normalization = _
    rw [div_self normalization_pos.ne', one_mul]
  have hm := intervalIntegral.integral_mono_on zero_le_one
    (hG.intervalIntegrable (μ := volume) 0 1) (hE.intervalIntegrable 0 1) (fun t ht => by
      have h : 0 ≤ mass t / normalization * (10000 * t) :=
        mul_nonneg (div_nonneg (mass_pos t).le normalization_pos.le) (by linarith [ht.1])
      unfold entropyAt
      exact le_add_of_nonneg_right h)
  rw [hI] at hm
  exact log_normalization.trans hm

noncomputable def quenchedAt (t : ℝ) : ℝ := Real.log (partition t) +
  mass t / partition t * (10000 * t)

lemma quenchedAt_eq (t : ℝ) : entropyAt t (partition t) = quenchedAt t := by
  simp [entropyAt, quenchedAt, (partition_pos t).ne']

lemma continuous_quenchedAt : Continuous quenchedAt := by
  unfold quenchedAt
  exact (continuous_partition.log fun t => (partition_pos t).ne').add
    ((continuous_mass.div continuous_partition fun t => (partition_pos t).ne').mul
      (continuous_const.mul continuous_id))

lemma quenched_near (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (3 / 1000)) : quenchedAt t ≤ 50 := by
  unfold quenchedAt
  have hm : mass t ≤ 10000 := by
    unfold mass
    have he : Real.exp (-(10000 * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    linarith
  have hz : partition t ≤ Real.exp 20 := by
    have hl := exp_nat_lower 20
    norm_num at hl
    unfold partition
    linarith
  have hlog : Real.log (partition t) ≤ 20 := (Real.log_le_iff_le_exp (partition_pos t)).mpr hz
  have hd : mass t / partition t ≤ 1 := (div_le_one (partition_pos t)).mpr (by
    unfold partition
    linarith)
  have ht' : 0 ≤ 10000 * t := by linarith [ht.1]
  have hp : mass t / partition t * (10000 * t) ≤ 10000 * t := by
    simpa using mul_le_mul_of_nonneg_right hd ht'
  linarith [ht.2]

lemma quenched_far (t : ℝ) (ht : t ∈ Icc (3 / 1000 : ℝ) 1) : quenchedAt t ≤ 1 / 10 := by
  unfold quenchedAt
  have he : Real.exp (-(10000 * t)) ≤ 1 / (2 : ℝ) ^ 30 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) ((exp_nat_lower 30).trans
      (Real.exp_le_exp.mpr (by norm_num; linarith [ht.1])))
  have hm : mass t ≤ 10000 / (2 : ℝ) ^ 30 := by
    unfold mass
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left he (show (0 : ℝ) ≤ 10000 by norm_num)
  have hlog : Real.log (partition t) ≤ mass t := by
    have h := Real.log_le_sub_one_of_pos (partition_pos t)
    change Real.log (1 + mass t) ≤ 1 + mass t - 1 at h
    change Real.log (1 + mass t) ≤ mass t
    linarith
  have hexp : mass t / partition t ≤ mass t := by
    rw [div_le_iff₀ (partition_pos t)]
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ partition t by
      unfold partition
      linarith [mass_pos t]) (mass_pos t).le
    simpa using h
  have hfrac : 0 ≤ mass t / partition t :=
    div_nonneg (mass_pos t).le (partition_pos t).le
  have hmul := mul_le_mul (hexp.trans hm) (show 10000 * t ≤ (10000 : ℝ) by linarith [ht.2])
    (show 0 ≤ 10000 * t by linarith [ht.1]) (show (0 : ℝ) ≤ 10000 / 2 ^ 30 by norm_num)
  norm_num at hm hmul
  linarith

lemma quenched_upper : Hq coeff 1 ≤ 1 / 4 := by
  rw [quenched_eq]
  simp_rw [quenchedAt_eq]
  have h₁ := continuous_quenchedAt.intervalIntegrable (μ := volume) 0 (3 / 1000)
  have h₂ := continuous_quenchedAt.intervalIntegrable (μ := volume) (3 / 1000) 1
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  have hnear := intervalIntegral.integral_mono_on
    (by norm_num : (0 : ℝ) ≤ 3 / 1000) h₁
    ((continuous_const (y := (50 : ℝ))).intervalIntegrable 0 (3 / 1000)) quenched_near
  have hfar := intervalIntegral.integral_mono_on
    (by norm_num : (3 / 1000 : ℝ) ≤ 1) h₂
    ((continuous_const (y := (1 / 10 : ℝ))).intervalIntegrable (3 / 1000) 1) quenched_far
  rw [intervalIntegral.integral_const] at hnear hfar
  simp only [smul_eq_mul] at hnear hfar
  linarith

end OMA.X_mo_450690

open OMA.X_mo_450690 OMA.S_mo_450690

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450690.main) := by
  intro h
  have hnonneg : ∀ x : State, ∀ w ∈ cube 1, 0 ≤ J coeff x w := by
    intro x w hw
    have hw0 : 0 ≤ w 0 := hw.1 0
    cases x
    · simp [J, coeff]
    · simp only [J, coeff, Fin.sum_univ_one]
      positivity
  have hle := h State 1 coeff hnonneg 1 (by norm_num)
  linarith [quenched_upper, annealed_lower]
