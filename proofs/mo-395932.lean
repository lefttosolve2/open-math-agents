import OMAStatements.S_mo_395932

open MeasureTheory Metric Set
open OMA.S_mo_395932

noncomputable abbrev E2 := EuclideanSpace ℝ (Fin 2)

noncomputable abbrev e0 : E2 := EuclideanSpace.single 0 1

noncomputable abbrev q22 : ℝ := Real.pi

noncomputable def cc : E2 ≃ₗᵢ[ℝ] ℂ where
  toFun x := ⟨x 0, x 1⟩
  invFun w := !₂[w.re, w.im]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv w := by cases w; rfl
  map_add' x y := by apply Complex.ext <;> simp
  map_smul' r x := by apply Complex.ext <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      Complex.sq_norm, Complex.normSq_apply]
    simp [Fin.sum_univ_two, sq]

noncomputable def gf (z : ℂ) : ℂ := -(1 - z) * Complex.log (1 - z)
noncomputable def gd (z : ℂ) : ℂ := Complex.log (1 - z) + 1
noncomputable def g2 (z : ℂ) : ℂ := -(1 - z)⁻¹

noncomputable def uu (x : E2) :
    E2 :=
  cc.symm (gf (cc x))

lemma q8 {x : E2} (hx : x ∈ B2) :
    1 - cc x ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hx0 : |x 0| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
  have hnorm : ‖x‖ < 1 := by simpa [B2, mem_ball_zero_iff] using hx
  have : x 0 < 1 := (abs_lt.mp (hx0.trans_lt hnorm)).2
  simp [cc, this]

lemma q18 {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) :
    HasDerivAt gf (gd z) z := by
  have h1 : HasDerivAt (fun w : ℂ => 1 - w) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
  have hlog : HasDerivAt (fun w : ℂ => Complex.log (1 - w)) ((1 - z)⁻¹ * (-1)) z :=
    (Complex.hasDerivAt_log hz).comp z h1
  have hmul := (h1.neg).mul hlog
  have hne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hz
  refine hmul.congr_deriv ?_
  dsimp only [Pi.neg_apply]
  calc - -1 * Complex.log (1 - z) + -(1 - z) * ((1 - z)⁻¹ * -1)
      = Complex.log (1 - z) + (1 - z) * (1 - z)⁻¹ := by ring
    _ = Complex.log (1 - z) + 1 := by rw [mul_inv_cancel₀ hne]
    _ = gd z := rfl

lemma q14 {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane) :
    HasDerivAt gd (g2 z) z := by
  have h1 : HasDerivAt (fun w : ℂ => 1 - w) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
  have hlog := (Complex.hasDerivAt_log hz).comp z h1
  refine (hlog.add_const (1 : ℂ)).congr_deriv ?_
  simp [g2]

lemma q12 : ContDiffOn ℝ 2 uu B2 := by
  have hlog : ContDiffOn ℂ 2 (fun z : ℂ => Complex.log (1 - z))
      {z : ℂ | 1 - z ∈ Complex.slitPlane} := fun z hz =>
    ((Complex.contDiffAt_log hz).comp z (by fun_prop)).contDiffWithinAt
  have hg : ContDiffOn ℂ 2 gf {z : ℂ | 1 - z ∈ Complex.slitPlane} :=
    ((contDiffOn_const.sub contDiffOn_id).neg).mul hlog
  have hgR : ContDiffOn ℝ 2 gf {z : ℂ | 1 - z ∈ Complex.slitPlane} := hg.restrict_scalars ℝ
  have hmaps : MapsTo cc B2 {z : ℂ | 1 - z ∈ Complex.slitPlane} :=
    fun _ hx => q8 hx
  exact (cc.symm.toContinuousLinearEquiv.contDiff (𝕜 := ℝ)).comp_contDiffOn
    (hgR.comp (cc.toContinuousLinearEquiv.contDiff (𝕜 := ℝ)).contDiffOn hmaps)

noncomputable def dA (w : ℂ) :
    E2 →L[ℝ] E2 :=
  cc.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((ContinuousLinearMap.toSpanSingleton ℂ w).restrictScalars ℝ).comp
      cc.toContinuousLinearEquiv.toContinuousLinearMap)

lemma q21 (w : ℂ) (v : E2) :
    dA w v = cc.symm (cc v * w) := rfl

lemma q15 {x : E2} (hx : x ∈ B2) :
    fderiv ℝ uu x = dA (gd (cc x)) := by
  have hd : HasDerivAt gf (gd (cc x)) (cc x) :=
    q18 (q8 hx)
  have hf : HasFDerivAt gf
      ((ContinuousLinearMap.toSpanSingleton ℂ (gd (cc x))).restrictScalars ℝ) (cc x) :=
    hd.restrictScalars ℝ
  have hu : HasFDerivAt uu (dA (gd (cc x))) x :=
    cc.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
      (hf.comp x cc.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt)
  exact hu.fderiv

lemma q10 {x : E2} (hx : x ∈ B2) :
    ‖fderiv ℝ uu x‖ = ‖gd (cc x)‖ := by
  rw [q15 hx]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    rw [q21, cc.symm.norm_map, norm_mul, cc.norm_map, mul_comm]
  · have h1 := (dA (gd (cc x))).le_opNorm (cc.symm 1)
    rw [q21, cc.symm.norm_map, cc.apply_symm_apply, one_mul, cc.symm.norm_map,
      norm_one, mul_one] at h1
    exact h1

lemma q6 : IsWeaklyConformal uu := by
  intro x hx
  rw [q15 hx, q21, q21]
  have h0 : cc (e0) = 1 := by apply Complex.ext <;> simp [cc]
  have h1 : cc (EuclideanSpace.single 1 (1 : ℝ)) = Complex.I := by apply Complex.ext <;> simp [cc]
  rw [h0, h1, one_mul]
  refine ⟨?_, ?_⟩
  · simp [cc.symm.norm_map]
  · rw [cc.symm.inner_map_map]
    simp [Complex.inner, Complex.I_re, Complex.I_im]
    ring

lemma q2 {x : E2} (hx : x ∈ B2) :
    ‖fderiv ℝ (fderiv ℝ uu) x‖ ≤ ‖1 - cc x‖⁻¹ := by
  have heq : fderiv ℝ uu =ᶠ[nhds x] fun y => dA (gd (cc y)) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => q15 hy
  rw [Filter.EventuallyEq.fderiv_eq heq]
  let L : ℂ →L[ℝ] (E2 →L[ℝ] E2) :=
    { toFun := dA
      map_add' := fun w₁ w₂ => by
        ext v
        simp only [q21, add_apply, mul_add, map_add]
      map_smul' := fun r w => by
        ext v
        simp only [q21, FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply]
        rw [Complex.real_smul, mul_left_comm, ← Complex.real_smul, map_smul]
      cont := by
        refine continuous_clm_apply.2 fun v => ?_
        simp_rw [q21]
        fun_prop }
  have hL_norm : ∀ w : ℂ, ‖L w‖ ≤ ‖w‖ := fun w => by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    change ‖dA w v‖ ≤ ‖w‖ * ‖v‖
    rw [q21, cc.symm.norm_map, norm_mul, cc.norm_map, mul_comm]
  have hd : HasDerivAt gd (g2 (cc x)) (cc x) :=
    q14 (q8 hx)
  have hf : HasFDerivAt gd
      ((ContinuousLinearMap.toSpanSingleton ℂ (g2 (cc x))).restrictScalars ℝ) (cc x) :=
    hd.restrictScalars ℝ
  have hcomp : HasFDerivAt (fun y => dA (gd (cc y)))
      (L.comp (((ContinuousLinearMap.toSpanSingleton ℂ (g2 (cc x))).restrictScalars ℝ).comp
        cc.toContinuousLinearEquiv.toContinuousLinearMap)) x :=
    L.hasFDerivAt.comp x (hf.comp x cc.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt)
  rw [hcomp.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (norm_nonneg _)) fun v => ?_
  have hval :
      (L.comp (((ContinuousLinearMap.toSpanSingleton ℂ (g2 (cc x))).restrictScalars ℝ).comp
        cc.toContinuousLinearEquiv.toContinuousLinearMap)) v = L (cc v * g2 (cc x)) :=
    rfl
  rw [hval]
  refine (hL_norm _).trans ?_
  rw [norm_mul, cc.norm_map, g2, norm_neg, norm_inv, mul_comm]

lemma q9 (a b c d : ℝ) (hab : a ≤ b) (_hcd : c ≤ d) :
    volume {x : E2 | x 0 ∈ Icc a b ∧ x 1 ∈ Icc c d} =
      ENNReal.ofReal ((b - a) * (d - c)) := by
  let S : Set (Fin 2 → ℝ) := univ.pi ![Icc a b, Icc c d]
  have hpre : {x : E2 | x 0 ∈ Icc a b ∧ x 1 ∈ Icc c d} =
      (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' S := by
    ext x
    simp [S, Fin.forall_fin_two]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage (by
    refine (MeasurableSet.univ_pi fun i => ?_).nullMeasurableSet
    fin_cases i <;> exact measurableSet_Icc)]
  simp only [S, volume_pi_pi]
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Icc]
  rw [ENNReal.ofReal_mul (sub_nonneg.mpr hab)]

lemma q7 (a b c d : ℝ) (hab : a ≤ b) (_hcd : c ≤ d) :
    volume {x : E2 | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo c d} =
      ENNReal.ofReal ((b - a) * (d - c)) := by
  let S : Set (Fin 2 → ℝ) := univ.pi ![Ioo a b, Ioo c d]
  have hpre : {x : E2 | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo c d} =
      (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' S := by
    ext x
    simp [S, Fin.forall_fin_two]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage (by
    refine (MeasurableSet.univ_pi fun i => ?_).nullMeasurableSet
    fin_cases i <;> exact measurableSet_Ioo)]
  simp only [S, volume_pi_pi]
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Ioo]
  rw [ENNReal.ofReal_mul (sub_nonneg.mpr hab)]

lemma q19 : volume B2 ≤ ENNReal.ofReal 4 := by
  have hsub : B2 ⊆ {x : E2 | x 0 ∈ Icc (-1) 1 ∧ x 1 ∈ Icc (-1) 1} := by
    intro x hx
    have hnorm : ‖x‖ < 1 := by simpa [B2, mem_ball_zero_iff] using hx
    have h0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    have h1 : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
    exact ⟨abs_le.mp (h0.trans hnorm.le), abs_le.mp (h1.trans hnorm.le)⟩
  calc volume B2 ≤ volume {x : E2 | x 0 ∈ Icc (-1) 1 ∧ x 1 ∈ Icc (-1) 1} :=
        measure_mono hsub
    _ = ENNReal.ofReal ((1 - (-1)) * (1 - (-1))) := q9 (-1) 1 (-1) 1 (by norm_num) (by norm_num)
    _ = ENNReal.ofReal 4 := by norm_num

lemma q13 {p : ℝ} (hp1 : 1 ≤ p) :
    eLpNorm uu (ENNReal.ofReal p) (volume.restrict B2) ≤ ENNReal.ofReal 40 := by
  have hbound : ∀ᵐ x ∂(volume.restrict B2), ‖uu x‖ ≤ 10 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hsp := q8 hx
    have hne : 1 - cc x ≠ 0 := Complex.slitPlane_ne_zero hsp
    set r := ‖1 - cc x‖
    have hrpos : 0 < r := norm_pos_iff.mpr hne
    have hnorm : ‖x‖ < 1 := by simpa [B2, mem_ball_zero_iff] using hx
    have hr2 : r ≤ 2 := by
      calc r = ‖(1 : ℂ) - cc x‖ := rfl
        _ ≤ ‖(1 : ℂ)‖ + ‖cc x‖ := norm_sub_le _ _
        _ = 1 + ‖x‖ := by rw [norm_one, cc.norm_map]
        _ ≤ 2 := by linarith
    have hlog_bd : r * |Real.log r| ≤ 2 := by
      rcases le_or_gt r 1 with hr1 | hr1
      · have hnonpos : Real.log r ≤ 0 := Real.log_nonpos hrpos.le hr1
        rw [abs_of_nonpos hnonpos]
        have hinv : Real.log r⁻¹ ≤ r⁻¹ := (Real.log_le_sub_one_of_pos (inv_pos.mpr hrpos)).trans (by linarith)
        rw [Real.log_inv] at hinv
        calc r * (-Real.log r) ≤ r * r⁻¹ := mul_le_mul_of_nonneg_left hinv hrpos.le
          _ = 1 := mul_inv_cancel₀ hrpos.ne'
          _ ≤ 2 := by norm_num
      · have hnonneg : 0 ≤ Real.log r := Real.log_nonneg hr1.le
        rw [abs_of_nonneg hnonneg]
        have hle : Real.log r ≤ 1 := (Real.log_le_sub_one_of_pos hrpos).trans (by linarith)
        nlinarith
    have hlogC : ‖Complex.log (1 - cc x)‖ ≤ |Real.log r| + q22 := by
      calc ‖Complex.log (1 - cc x)‖ ≤ |(Complex.log (1 - cc x)).re| + |(Complex.log (1 - cc x)).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ = |Real.log r| + |(1 - cc x).arg| := by rw [Complex.log_re, Complex.log_im]
        _ ≤ |Real.log r| + q22 := add_le_add_right (Complex.abs_arg_le_pi _) _
    have hpi : q22 < 4 := Real.pi_lt_four
    calc ‖uu x‖ = ‖gf (cc x)‖ := cc.symm.norm_map _
      _ = r * ‖Complex.log (1 - cc x)‖ := by rw [gf, norm_mul, norm_neg]
      _ ≤ r * (|Real.log r| + q22) := mul_le_mul_of_nonneg_left hlogC hrpos.le
      _ = r * |Real.log r| + r * q22 := mul_add _ _ _
      _ ≤ 2 + 2 * 4 := by nlinarith
      _ = 10 := by norm_num
  have hp0 : p ≠ 0 := by linarith
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
  refine (eLpNorm_le_of_ae_bound hbound).trans ?_
  rw [Measure.restrict_apply_univ, htoReal]
  have h1 : (volume B2) ^ p⁻¹ ≤ (ENNReal.ofReal 4) ^ p⁻¹ :=
    ENNReal.rpow_le_rpow q19 (inv_nonneg.mpr (by linarith))
  have h2 : (ENNReal.ofReal 4) ^ p⁻¹ ≤ (ENNReal.ofReal 4) ^ (1 : ℝ) :=
    ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (inv_le_one_of_one_le₀ hp1)
  have h3 : (volume B2) ^ p⁻¹ ≤ ENNReal.ofReal 4 := by simpa using h1.trans h2
  calc (volume B2) ^ p⁻¹ * ENNReal.ofReal 10 ≤ ENNReal.ofReal 4 * ENNReal.ofReal 10 :=
        mul_le_mul_of_nonneg_right h3 (by simp)
    _ = ENNReal.ofReal 40 := by rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num

noncomputable def sh (k : ℕ) : Set (E2) :=
  {x ∈ B2 | (1 / 2 : ℝ) ^ k ≤ ‖1 - cc x‖ ∧ ‖1 - cc x‖ < 2 * (1 / 2 : ℝ) ^ k}

lemma q11 (k : ℕ) : MeasurableSet (sh k) := by
  have hm : Measurable (fun x : E2 => ‖1 - cc x‖) :=
    (continuous_norm.comp (continuous_const.sub cc.continuous)).measurable
  have hset : sh k =
      B2 ∩ ({x | (1 / 2 : ℝ) ^ k ≤ ‖1 - cc x‖} ∩ {x | ‖1 - cc x‖ < 2 * (1 / 2 : ℝ) ^ k}) :=
    rfl
  rw [hset]
  exact measurableSet_ball.inter ((measurableSet_le measurable_const hm).inter
    (measurableSet_lt hm measurable_const))

lemma q20 :
    B2 \ {e0} ⊆ ⋃ k : ℕ, sh k := by
  intro x ⟨hx, hne⟩
  have hsp := q8 hx
  have hneC : 1 - cc x ≠ 0 := Complex.slitPlane_ne_zero hsp
  have hrpos : 0 < ‖1 - cc x‖ := norm_pos_iff.mpr hneC
  have hnorm : ‖x‖ < 1 := by simpa [B2, mem_ball_zero_iff] using hx
  have hr2 : ‖1 - cc x‖ < 2 := by
    calc ‖(1 : ℂ) - cc x‖ ≤ ‖(1 : ℂ)‖ + ‖cc x‖ := norm_sub_le _ _
      _ = 1 + ‖x‖ := by rw [norm_one, cc.norm_map]
      _ < 2 := by linarith
  have hex : ∃ n : ℕ, (1 / 2 : ℝ) ^ n ≤ ‖1 - cc x‖ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hrpos (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨n, hn.le⟩
  classical
  let k := Nat.find hex
  have hk : (1 / 2 : ℝ) ^ k ≤ ‖1 - cc x‖ := Nat.find_spec hex
  have hlt : ‖1 - cc x‖ < 2 * (1 / 2 : ℝ) ^ k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · simpa [hk0] using hr2
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
      have hmin : ¬ ((1 / 2 : ℝ) ^ m ≤ ‖1 - cc x‖) :=
        Nat.find_min hex (show m < k by omega)
      have hmlt : ‖1 - cc x‖ < (1 / 2 : ℝ) ^ m := not_le.mp hmin
      rw [hm]
      calc ‖1 - cc x‖ < (1 / 2 : ℝ) ^ m := hmlt
        _ = 2 * (1 / 2 : ℝ) ^ (m + 1) := by ring
  exact mem_iUnion.mpr ⟨k, hx, hk, hlt⟩

lemma q17 (k : ℕ) :
    volume (sh k) ≤ ENNReal.ofReal (16 * (1 / 4 : ℝ) ^ k) := by
  let r := 2 * (1 / 2 : ℝ) ^ k
  have hr0 : 0 ≤ r := by positivity
  have hsub : sh k ⊆
      {x : E2 | x 0 ∈ Icc (1 - r) (1 + r) ∧ x 1 ∈ Icc (-r) r} := by
    intro x ⟨_, _, hlt⟩
    have h0 : |1 - x 0| ≤ ‖1 - cc x‖ := by
      have := Complex.abs_re_le_norm (1 - cc x)
      simpa [cc] using this
    have h1 : |x 1| ≤ ‖1 - cc x‖ := by
      have := Complex.abs_im_le_norm (1 - cc x)
      simpa [cc] using this
    have h0' := abs_le.mp (h0.trans hlt.le)
    have h1' := abs_le.mp (h1.trans hlt.le)
    exact ⟨⟨by linarith, by linarith⟩, h1'⟩
  calc volume (sh k) ≤
        volume {x : E2 | x 0 ∈ Icc (1 - r) (1 + r) ∧ x 1 ∈ Icc (-r) r} :=
      measure_mono hsub
    _ = ENNReal.ofReal ((1 + r - (1 - r)) * (r - (-r))) :=
      q9 (1 - r) (1 + r) (-r) r (by linarith) (by linarith)
    _ = ENNReal.ofReal (16 * (1 / 4 : ℝ) ^ k) := by
      congr 1
      dsimp [r]
      calc (1 + 2 * (1 / 2 : ℝ) ^ k - (1 - 2 * (1 / 2 : ℝ) ^ k)) *
            (2 * (1 / 2 : ℝ) ^ k - -(2 * (1 / 2 : ℝ) ^ k))
          = 16 * ((1 / 2 : ℝ) ^ k) ^ 2 := by ring
        _ = 16 * ((1 / 2 : ℝ) ^ 2) ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]
        _ = 16 * (1 / 4 : ℝ) ^ k := by norm_num

lemma q16 (k : ℕ) : ((k : ℝ) + 6) ^ (2 : ℕ) ≤ 36 * (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hlin : 2 * (k : ℝ) + 13 ≤ 36 * (2 : ℝ) ^ k := by
      clear ih
      induction k with
      | zero => norm_num
      | succ m ihm =>
        push_cast
        have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        rw [pow_succ]
        linarith
    push_cast
    calc ((k : ℝ) + 1 + 6) ^ (2 : ℕ) = ((k : ℝ) + 6) ^ (2 : ℕ) + (2 * (k : ℝ) + 13) := by ring
      _ ≤ 36 * (2 : ℝ) ^ k + 36 * (2 : ℝ) ^ k := add_le_add ih hlin
      _ = 36 * (2 : ℝ) ^ (k + 1) := by ring

lemma q4 (f : E2 → ENNReal) :
    ∫⁻ x in B2, f x ≤ ∑' k : ℕ, ∫⁻ x in sh k, f x := by
  let e₀ : E2 := e0
  have he0 : volume {e₀} = 0 := measure_singleton e₀
  have hB : B2 =ᵐ[volume] (B2 \ {e₀} : Set _) := by
    filter_upwards [compl_mem_ae_iff.mpr he0] with x hx
    simp only [eq_iff_iff]
    exact (and_iff_left hx).symm
  rw [Measure.restrict_congr_set hB]
  calc ∫⁻ x in B2 \ {e₀}, f x ≤ ∫⁻ x in ⋃ k : ℕ, sh k, f x :=
        lintegral_mono_set q20
    _ ≤ ∑' k : ℕ, ∫⁻ x in sh k, f x := lintegral_iUnion_le _ _

lemma q5 {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    eLpNorm (fderiv ℝ uu) (ENNReal.ofReal p) (volume.restrict B2) ≤ ENNReal.ofReal 1152 := by
  have hshell : ∀ k : ℕ, ∀ x ∈ sh k, ‖fderiv ℝ uu x‖ ≤ (k : ℝ) + 6 := by
    intro k x ⟨hxB, hlo, hhi⟩
    rw [q10 hxB]
    have hsp := q8 hxB
    have hne : 1 - cc x ≠ 0 := Complex.slitPlane_ne_zero hsp
    set r := ‖1 - cc x‖
    have hrpos : 0 < r := norm_pos_iff.mpr hne
    have hr2 : r < 2 := lt_of_lt_of_le hhi (by
      have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith)
    have hlog_le : Real.log r ≤ (k : ℝ) + 1 := by
      have : Real.log r ≤ 1 := (Real.log_le_sub_one_of_pos hrpos).trans (by linarith)
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hlog_ge : -((k : ℝ) + 1) ≤ Real.log r := by
      have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
      have hl1 : Real.log ((1 / 2 : ℝ) ^ k) ≤ Real.log r := Real.log_le_log hpow_pos hlo
      rw [Real.log_pow, one_div, Real.log_inv] at hl1
      have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have habs : |Real.log r| ≤ (k : ℝ) + 1 := abs_le.mpr ⟨hlog_ge, hlog_le⟩
    have hpi : q22 < 4 := Real.pi_lt_four
    calc ‖gd (cc x)‖ ≤ ‖Complex.log (1 - cc x)‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ (|(Complex.log (1 - cc x)).re| + |(Complex.log (1 - cc x)).im|) + 1 := by
            rw [norm_one]; gcongr; exact Complex.norm_le_abs_re_add_abs_im _
      _ = |Real.log r| + |(1 - cc x).arg| + 1 := by rw [Complex.log_re, Complex.log_im]
      _ ≤ ((k : ℝ) + 1) + q22 + 1 := by gcongr; exact Complex.abs_arg_le_pi _
      _ ≤ (k : ℝ) + 6 := by linarith
  have hint_shell : ∀ k : ℕ,
      ∫⁻ x in sh k, ‖fderiv ℝ uu x‖ₑ ^ p ≤ ENNReal.ofReal (576 * (1 / 2 : ℝ) ^ k) := by
    intro k
    have hle : ∀ x ∈ sh k, ‖fderiv ℝ uu x‖ₑ ^ p ≤ ENNReal.ofReal (36 * (2 : ℝ) ^ k) := by
      intro x hx
      have hn := hshell k x hx
      have hrp : ‖fderiv ℝ uu x‖ ^ p ≤ (36 * (2 : ℝ) ^ k) := by
        calc ‖fderiv ℝ uu x‖ ^ p ≤ ((k : ℝ) + 6) ^ p :=
              Real.rpow_le_rpow (norm_nonneg _) hn (by linarith)
          _ ≤ ((k : ℝ) + 6) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) hp2.le
          _ = ((k : ℝ) + 6) ^ (2 : ℕ) := Real.rpow_two _
          _ ≤ 36 * (2 : ℝ) ^ k := q16 k
      calc ‖fderiv ℝ uu x‖ₑ ^ p = (ENNReal.ofReal ‖fderiv ℝ uu x‖) ^ p := by
              rw [← ofReal_norm]
        _ = ENNReal.ofReal (‖fderiv ℝ uu x‖ ^ p) := by
              rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith)]
        _ ≤ ENNReal.ofReal (36 * (2 : ℝ) ^ k) := ENNReal.ofReal_le_ofReal hrp
    calc ∫⁻ x in sh k, ‖fderiv ℝ uu x‖ₑ ^ p ≤
          ∫⁻ _ in sh k, ENNReal.ofReal (36 * (2 : ℝ) ^ k) :=
        setLIntegral_mono' (q11 k) fun x hx => hle x hx
      _ = ENNReal.ofReal (36 * (2 : ℝ) ^ k) * volume (sh k) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (36 * (2 : ℝ) ^ k) * ENNReal.ofReal (16 * (1 / 4 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left (q17 k) (by simp)
      _ = ENNReal.ofReal (576 * (1 / 2 : ℝ) ^ k) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        calc 36 * (2 : ℝ) ^ k * (16 * (1 / 4 : ℝ) ^ k) = 576 * ((2 : ℝ) * (1 / 4 : ℝ)) ^ k := by
              rw [mul_pow]; ring
          _ = 576 * (1 / 2 : ℝ) ^ k := by norm_num
  have htsum : ∑' k : ℕ, ENNReal.ofReal (576 * (1 / 2 : ℝ) ^ k) = ENNReal.ofReal 1152 := by
    have hsum : Summable (fun k : ℕ => 576 * (1 / 2 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 576
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum, tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
  have hpTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpTop, ENNReal.toReal_ofReal (by linarith)]
  have htot : ∫⁻ x in B2, ‖fderiv ℝ uu x‖ₑ ^ p ≤ ENNReal.ofReal 1152 :=
    (q4 _).trans ((ENNReal.tsum_le_tsum hint_shell).trans_eq htsum)
  calc (∫⁻ x in B2, ‖fderiv ℝ uu x‖ₑ ^ p) ^ (1 / p) ≤ (ENNReal.ofReal 1152) ^ (1 / p) :=
        ENNReal.rpow_le_rpow htot (by positivity)
    _ ≤ (ENNReal.ofReal 1152) ^ (1 : ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [one_div]; exact inv_le_one_of_one_le₀ hp1.le)
    _ = ENNReal.ofReal 1152 := ENNReal.rpow_one _

lemma q1 {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    eLpNorm (fderiv ℝ (fderiv ℝ uu)) (ENNReal.ofReal p) (volume.restrict B2) ≤
      ENNReal.ofReal (64 * (2 - p) ^ (-(1 / p))) := by
  let r : ℝ := (2 : ℝ) ^ p / 4
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by
    have h2p : (2 : ℝ) ^ p < (2 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hp2
    rw [Real.rpow_two] at h2p
    norm_num at h2p
    dsimp [r]
    linarith
  have hint_shell : ∀ k : ℕ,
      ∫⁻ x in sh k, ‖fderiv ℝ (fderiv ℝ uu) x‖ₑ ^ p ≤
        ENNReal.ofReal (16 * r ^ k) := by
    intro k
    have hle : ∀ x ∈ sh k,
        ‖fderiv ℝ (fderiv ℝ uu) x‖ₑ ^ p ≤ ENNReal.ofReal (((2 : ℝ) ^ p) ^ k) := by
      intro x ⟨hxB, hlo, _⟩
      have h1 : ‖fderiv ℝ (fderiv ℝ uu) x‖ ≤ (2 : ℝ) ^ k := by
        refine (q2 hxB).trans ?_
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
        calc ‖1 - cc x‖⁻¹ ≤ ((1 / 2 : ℝ) ^ k)⁻¹ := inv_anti₀ hpos hlo
          _ = (2 : ℝ) ^ k := by rw [one_div, inv_pow, inv_inv]
      have h2 : ‖fderiv ℝ (fderiv ℝ uu) x‖ ^ p ≤ ((2 : ℝ) ^ p) ^ k := by
        calc ‖fderiv ℝ (fderiv ℝ uu) x‖ ^ p ≤ ((2 : ℝ) ^ k) ^ p :=
              Real.rpow_le_rpow (norm_nonneg (fderiv ℝ (fderiv ℝ uu) x)) h1 (by linarith)
          _ = ((2 : ℝ) ^ (k : ℝ)) ^ p := by rw [Real.rpow_natCast]
          _ = (2 : ℝ) ^ ((k : ℝ) * p) := by rw [← Real.rpow_mul (by norm_num)]
          _ = (2 : ℝ) ^ (p * (k : ℝ)) := by rw [mul_comm]
          _ = ((2 : ℝ) ^ p) ^ (k : ℝ) := Real.rpow_mul (by norm_num) _ _
          _ = ((2 : ℝ) ^ p) ^ k := Real.rpow_natCast _ _
      calc ‖fderiv ℝ (fderiv ℝ uu) x‖ₑ ^ p =
            (ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ uu) x‖) ^ p := by
              rw [← ofReal_norm]
        _ = ENNReal.ofReal (‖fderiv ℝ (fderiv ℝ uu) x‖ ^ p) := by
              rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (fderiv ℝ (fderiv ℝ uu) x)) (by linarith)]
        _ ≤ ENNReal.ofReal (((2 : ℝ) ^ p) ^ k) := ENNReal.ofReal_le_ofReal h2
    calc ∫⁻ x in sh k, ‖fderiv ℝ (fderiv ℝ uu) x‖ₑ ^ p ≤
          ∫⁻ _ in sh k, ENNReal.ofReal (((2 : ℝ) ^ p) ^ k) :=
        setLIntegral_mono' (q11 k) fun x hx => hle x hx
      _ = ENNReal.ofReal (((2 : ℝ) ^ p) ^ k) * volume (sh k) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ p) ^ k) * ENNReal.ofReal (16 * (1 / 4 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left (q17 k) (by simp)
      _ = ENNReal.ofReal (16 * r ^ k) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [r]
        rw [div_pow, div_pow, one_pow]
        ring
  have htsum : ∑' k : ℕ, ENNReal.ofReal (16 * r ^ k) = ENNReal.ofReal (16 * (1 - r)⁻¹) := by
    have hsum : Summable (fun k : ℕ => 16 * r ^ k) :=
      (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left 16
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum, tsum_mul_left,
      tsum_geometric_of_lt_one hr_pos.le hr_lt]
  have hgap : (2 - p) / 4 ≤ 1 - r := by
    let t : ℝ := (2 - p) * Real.log 2
    have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2_hi : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have ht0 : 0 < t := mul_pos (by linarith) (by linarith)
    have ht1 : t ≤ 1 := by
      have : 2 - p ≤ 1 := by linarith
      nlinarith
    have hexp : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
    have hr_eq : r = (Real.exp t)⁻¹ := by
      dsimp [r, t]
      rw [← Real.exp_neg, neg_mul_eq_neg_mul]
      have h2eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h2eq, ← Real.rpow_sub (by norm_num), Real.rpow_def_of_pos (by norm_num)]
      ring_nf
    have h1r : t / (1 + t) ≤ 1 - r := by
      rw [hr_eq]
      have hinv : (Real.exp t)⁻¹ ≤ (1 + t)⁻¹ := inv_anti₀ (by linarith) (by linarith)
      have hsub : 1 - (1 + t)⁻¹ = t / (1 + t) := by
        have hne : 1 + t ≠ 0 := by linarith
        field_simp [hne]
        ring
      linarith
    have ht2 : t / 2 ≤ t / (1 + t) := div_le_div_of_nonneg_left ht0.le (by linarith) (by linarith)
    have ht4 : (2 - p) / 4 ≤ t / 2 := by
      dsimp [t]
      nlinarith
    linarith
  have h16 : 16 * (1 - r)⁻¹ ≤ 64 / (2 - p) := by
    have hinv : (1 - r)⁻¹ ≤ ((2 - p) / 4)⁻¹ := inv_anti₀ (by linarith) hgap
    rw [inv_div] at hinv
    calc 16 * (1 - r)⁻¹ ≤ 16 * (4 / (2 - p)) := mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ = 64 / (2 - p) := by ring
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
  have hpTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpTop, ENNReal.toReal_ofReal (by linarith)]
  have htot : ∫⁻ x in B2, ‖fderiv ℝ (fderiv ℝ uu) x‖ₑ ^ p ≤
      ENNReal.ofReal (64 / (2 - p)) :=
    (q4 _).trans
      ((ENNReal.tsum_le_tsum hint_shell).trans (htsum.le.trans (ENNReal.ofReal_le_ofReal h16)))
  have hpow : (64 / (2 - p)) ^ (1 / p) ≤ 64 * (2 - p) ^ (-(1 / p)) := by
    rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (inv_nonneg.mpr (by linarith)),
      Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith)]
    have h64 : (64 : ℝ) ^ (1 / p) ≤ 64 := by
      calc (64 : ℝ) ^ (1 / p) ≤ (64 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [one_div]; exact inv_le_one_of_one_le₀ hp1.le)
        _ = 64 := Real.rpow_one _
    exact mul_le_mul_of_nonneg_right h64 (Real.rpow_nonneg (by linarith) _)
  calc (∫⁻ x in B2, ‖fderiv ℝ (fderiv ℝ uu) x‖ₑ ^ p) ^ (1 / p) ≤
        (ENNReal.ofReal (64 / (2 - p))) ^ (1 / p) :=
      ENNReal.rpow_le_rpow htot (by positivity)
    _ = ENNReal.ofReal ((64 / (2 - p)) ^ (1 / p)) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (64 * (2 - p) ^ (-(1 / p))) := ENNReal.ofReal_le_ofReal hpow

lemma q3 {p : ℝ} (hp1 : 12 / 7 ≤ p) (hp2 : p < 2) :
    ENNReal.ofReal ((2 - p)⁻¹ / 4) ≤
      eLpNorm (fderiv ℝ uu) (ENNReal.ofReal (2 * p / (2 - p))) (volume.restrict B2) := by
  let q : ℝ := 2 * p / (2 - p)
  have hq12 : 12 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ (by linarith)]
    linarith
  let rho : ℝ := Real.exp (-q / 2)
  have hrho_pos : 0 < rho := Real.exp_pos _
  have hrho_lt : rho < 1 / 4 := by
    have hexp : (6 : ℝ) + 1 ≤ Real.exp 6 := Real.add_one_le_exp 6
    have hle : rho ≤ (Real.exp 6)⁻¹ := by
      dsimp [rho]
      rw [← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    have h7 : (Real.exp 6)⁻¹ ≤ 1 / 7 := by
      have : (7 : ℝ) ≤ Real.exp 6 := by linarith
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    linarith
  let R : Set (E2) :=
    {x | x 0 ∈ Ioo (1 - 2 * rho) (1 - rho) ∧ x 1 ∈ Ioo 0 rho}
  have hR_meas : MeasurableSet R :=
    (measurableSet_Ioo.preimage (EuclideanSpace.proj 0).continuous.measurable).inter
      (measurableSet_Ioo.preimage (EuclideanSpace.proj 1).continuous.measurable)
  have hR_sub : R ⊆ B2 := by
    intro x ⟨⟨hx0lo, hx0hi⟩, ⟨hx1lo, hx1hi⟩⟩
    have hx0_pos : 0 < x 0 := by linarith
    have hx0_sq : (x 0) ^ 2 < (1 - rho) ^ 2 := by nlinarith
    have hx1_sq : (x 1) ^ 2 < rho ^ 2 := by nlinarith
    have hnorm_sq : ‖x‖ ^ 2 < 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      simp only [sq] at hx0_sq hx1_sq ⊢
      nlinarith
    have hnorm : ‖x‖ < 1 := by
      nlinarith [norm_nonneg x]
    simpa [B2, mem_ball_zero_iff] using hnorm
  have hvolR : volume R = ENNReal.ofReal (Real.exp (-q)) := by
    rw [q7 (1 - 2 * rho) (1 - rho) 0 rho (by linarith) hrho_pos.le]
    congr 1
    have hrr : (1 - rho - (1 - 2 * rho)) * (rho - 0) = rho * rho := by ring
    rw [hrr]
    dsimp [rho]
    rw [← Real.exp_add]
    congr 1
    ring
  have hvolR_ne : volume.restrict R ≠ 0 := by
    intro hzero
    have h0 : volume R = 0 := by
      rw [← Measure.restrict_apply_univ R, hzero]
      rfl
    rw [hvolR] at h0
    have hpos : 0 < Real.exp (-q) := Real.exp_pos _
    exact (ENNReal.ofReal_pos.mpr hpos).ne' h0
  have hlower_ae : ∀ᵐ x ∂(volume.restrict R), ‖q / 4‖ ≤ ‖fderiv ℝ uu x‖ := by
    filter_upwards [ae_restrict_mem hR_meas] with x hx
    have hxB : x ∈ B2 := hR_sub hx
    rw [q10 hxB]
    rcases hx with ⟨⟨hx0lo, hx0hi⟩, ⟨hx1lo, hx1hi⟩⟩
    have hsp := q8 hxB
    have hne : 1 - cc x ≠ 0 := Complex.slitPlane_ne_zero hsp
    set r := ‖1 - cc x‖
    have hrpos : 0 < r := norm_pos_iff.mpr hne
    have hr_sq : r ^ 2 < (3 * rho) ^ 2 := by
      have heq : r ^ 2 = (1 - x 0) ^ 2 + (x 1) ^ 2 := by
        dsimp [r]
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [cc, sq]
      rw [heq]
      have h1 : 1 - x 0 < 2 * rho := by linarith
      have h2 : 0 < 1 - x 0 := by linarith
      nlinarith
    have hr_lt : r < 3 * rho := by nlinarith [hrpos]
    have hlog_lt : Real.log r < Real.log (3 * rho) := Real.log_lt_log hrpos hr_lt
    have hlog3 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hlog3rho : Real.log (3 * rho) = Real.log 3 + Real.log rho :=
      Real.log_mul (by norm_num) hrho_pos.ne'
    have hlogrho : Real.log rho = -q / 2 := Real.log_exp _
    have hre : (gd (cc x)).re ≤ -(q / 4) := by
      rw [gd, Complex.add_re, Complex.one_re, Complex.log_re]
      linarith
    have habs : q / 4 ≤ |(gd (cc x)).re| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    calc ‖q / 4‖ = q / 4 := Real.norm_of_nonneg (by linarith)
      _ ≤ |(gd (cc x)).re| := habs
      _ ≤ ‖gd (cc x)‖ := Complex.abs_re_le_norm _
  have h1 : eLpNorm (fun _ : E2 => q / 4)
      (ENNReal.ofReal q) (volume.restrict R) ≤
      eLpNorm (fderiv ℝ uu) (ENNReal.ofReal q) (volume.restrict R) :=
    eLpNorm_mono_ae hlower_ae
  have h2 : eLpNorm (fderiv ℝ uu) (ENNReal.ofReal q) (volume.restrict R) ≤
      eLpNorm (fderiv ℝ uu) (ENNReal.ofReal q) (volume.restrict B2) :=
    eLpNorm_mono_measure _ (Measure.restrict_mono hR_sub le_rfl)
  have hq0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
  have hconst : eLpNorm (fun _ : E2 => q / 4)
      (ENNReal.ofReal q) (volume.restrict R) =
      ENNReal.ofReal (q / (4 * Real.exp 1)) := by
    rw [eLpNorm_const _ hq0 hvolR_ne, Measure.restrict_apply_univ, hvolR,
      ENNReal.toReal_ofReal (by linarith), ← ofReal_norm,
      Real.norm_of_nonneg (by linarith),
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity),
      ← Real.exp_mul, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hmul : -q * (1 / q) = -1 := by
      have hqne : q ≠ 0 := by linarith
      field_simp [hqne]
    rw [hmul, Real.exp_neg, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hq_lower : (2 - p)⁻¹ / 4 ≤ q / (4 * Real.exp 1) := by
    have hnum : 3 ≤ 2 * p := by linarith
    have hden : 4 * Real.exp 1 ≤ 12 := by linarith
    have hpne : 2 - p ≠ 0 := by linarith
    calc (2 - p)⁻¹ / 4 = 3 / (12 * (2 - p)) := by field_simp [hpne]; norm_num
      _ ≤ (2 * p) / (12 * (2 - p)) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ = q / 12 := by dsimp [q]; field_simp [hpne]
      _ ≤ q / (4 * Real.exp 1) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) hden
  exact (ENNReal.ofReal_le_ofReal hq_lower).trans (hconst ▸ (h1.trans h2))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_395932.main) := by
  intro hall
  obtain ⟨p₀, hp₀, C, hC⟩ := hall 2 le_rfl
  let K : ℝ := max 1 C * 1256 * 4 + 1
  have hK1 : 1 ≤ K := by
    dsimp [K]
    nlinarith [le_max_left (1 : ℝ) C]
  let ε : ℝ := min (1 / 4 : ℝ) (min ((2 - p₀) / 2) (K ^ (-3 : ℝ)))
  have hε_pos : 0 < ε := by
    refine lt_min (by norm_num) (lt_min (by linarith) (Real.rpow_pos_of_pos (by linarith) _))
  have hε_le_quarter : ε ≤ 1 / 4 := min_le_left _ _
  have hε_lt_gap : ε < 2 - p₀ := by
    have := (min_le_right (1 / 4 : ℝ) (min ((2 - p₀) / 2) (K ^ (-3 : ℝ)))).trans (min_le_left _ _)
    linarith
  have hε_le_K : ε ≤ K ^ (-3 : ℝ) := (min_le_right (1 / 4 : ℝ) _).trans (min_le_right _ _)
  let p : ℝ := 2 - ε
  have hp_mem : p ∈ Set.Ioo (max 1 p₀) 2 := by
    refine ⟨max_lt (by linarith) (by linarith), by linarith⟩
  have hp12 : 12 / 7 ≤ p := by linarith
  have hp1 : 1 < p := by linarith
  have hp2 : p < 2 := by linarith
  have h2p : 2 - p = ε := by dsimp [p]; ring
  have hw2p_le : w2pNorm uu p ≤ ENNReal.ofReal (1256 * ε ^ (-(1 / p))) := by
    have h1 := q13 hp1.le
    have h2 := q5 hp1 hp2
    have h3 := q1 hp1 hp2
    rw [h2p] at h3
    have hε_pow_ge : 1 ≤ ε ^ (-(1 / p)) := by
      rw [Real.rpow_neg hε_pos.le]
      refine one_le_inv₀ (Real.rpow_pos_of_pos hε_pos _) |>.mpr ?_
      exact Real.rpow_le_one hε_pos.le (by linarith) (by positivity)
    calc w2pNorm uu p ≤ ENNReal.ofReal 40 + ENNReal.ofReal 1152 +
          ENNReal.ofReal (64 * ε ^ (-(1 / p))) := add_le_add (add_le_add h1 h2) h3
      _ = ENNReal.ofReal (40 + 1152 + 64 * ε ^ (-(1 / p))) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
            ← ENNReal.ofReal_add (by norm_num)
              (mul_nonneg (by norm_num) (Real.rpow_nonneg hε_pos.le _))]
      _ ≤ ENNReal.ofReal (1256 * ε ^ (-(1 / p))) := by
          apply ENNReal.ofReal_le_ofReal
          linarith
  have hw2p_lt : w2pNorm uu p < ⊤ :=
    hw2p_le.trans_lt ENNReal.ofReal_lt_top
  have hbound := hC p hp_mem uu q12 hw2p_lt q6
  have hlower := q3 hp12 hp2
  rw [h2p] at hlower hbound
  have hprod : ENNReal.ofReal C * w2pNorm uu p ≤
      ENNReal.ofReal (max 1 C * 1256 * ε ^ (-(1 / p))) := by
    calc ENNReal.ofReal C * w2pNorm uu p ≤
          ENNReal.ofReal (max 1 C) * ENNReal.ofReal (1256 * ε ^ (-(1 / p))) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right 1 C)) hw2p_le
      _ = ENNReal.ofReal (max 1 C * 1256 * ε ^ (-(1 / p))) := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
  have hstrict : max 1 C * 1256 * ε ^ (-(1 / p)) < ε⁻¹ / 4 := by
    have hpow_exp : (1 / 3 : ℝ) ≤ (p - 1) / p := by
      have : 3 / 2 ≤ p := by linarith
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hε_lt1 : ε ≤ 1 := by linarith
    have hblow : K ≤ ε ^ (-(p - 1) / p) := by
      have h1 : K ≤ ε ^ (-(1 / 3 : ℝ)) := by
        have hinv : (K ^ (-3 : ℝ)) ^ (-(1 / 3 : ℝ)) ≤ ε ^ (-(1 / 3 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hε_pos hε_le_K (by norm_num)
        have hKeq : (K ^ (-3 : ℝ)) ^ (-(1 / 3 : ℝ)) = K := by
          rw [← Real.rpow_mul (by linarith)]
          norm_num
        rwa [hKeq] at hinv
      have h2 : ε ^ (-(1 / 3 : ℝ)) ≤ ε ^ (-(p - 1) / p) := by
        apply Real.rpow_le_rpow_of_exponent_ge hε_pos hε_lt1
        rw [neg_div]
        linarith
      exact h1.trans h2
    have hC_lt_K : max 1 C * 1256 * 4 < K := by dsimp [K]; linarith
    have hmul : max 1 C * 1256 * 4 < ε ^ (-(p - 1) / p) := hC_lt_K.trans_le hblow
    have hε_pow_pos : 0 < ε ^ (-(1 / p)) := Real.rpow_pos_of_pos hε_pos _
    have hexp_eq : ε ^ (-(1 / p)) * ε ^ (-(p - 1) / p) = ε⁻¹ := by
      rw [← Real.rpow_add hε_pos, ← Real.rpow_neg_one]
      congr 1
      have hpne : p ≠ 0 := by linarith
      field_simp [hpne]
      ring
    nlinarith [mul_lt_mul_of_pos_left hmul hε_pow_pos]
  have hcontra : ENNReal.ofReal (ε⁻¹ / 4) ≤ ENNReal.ofReal (max 1 C * 1256 * ε ^ (-(1 / p))) :=
    hlower.trans (hbound.trans hprod)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcontra
  linarith
