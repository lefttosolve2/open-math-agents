import OMAStatements.S_mo_486996

open scoped Matrix.Norms.Elementwise ContDiff
open OMA.S_mo_486996

abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ

lemma ginv_val (g : GL (Fin 2) ℝ) :
    (g⁻¹).val = (g.val.det)⁻¹ • !![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0] := by
  rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_def, Matrix.adjugate_fin_two,
    Ring.inverse_eq_inv']

lemma det_ne (g : GL (Fin 2) ℝ) : g.val.det ≠ 0 := by
  have := g.det.ne_zero
  simpa using this

lemma conj_10 (g : GL (Fin 2) ℝ) (Y : M2) :
    (g.val * Y * (g⁻¹).val) 1 0 * g.val.det =
      Y 1 0 * g.val 1 1 ^ 2 + (Y 0 0 - Y 1 1) * (g.val 1 0 * g.val 1 1) - Y 0 1 * g.val 1 0 ^ 2 := by
  have hD := det_ne g
  rw [ginv_val]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, smul_eq_mul]
  field_simp
  ring

lemma conj_tr (g : GL (Fin 2) ℝ) (Y : M2) :
    (g.val * Y * (g⁻¹).val) 0 0 + (g.val * Y * (g⁻¹).val) 1 1 = Y 0 0 + Y 1 1 := by
  have h := Matrix.trace_mul_comm (g.val * Y) (g⁻¹).val
  have h2 : (g⁻¹).val * (g.val * Y) = Y := by
    rw [← mul_assoc]
    have : (g⁻¹).val * g.val = 1 := by
      rw [← Units.val_mul, inv_mul_cancel]; rfl
    rw [this, one_mul]
  rw [h2] at h
  simpa [Matrix.trace_fin_two] using h

lemma conj_det (g : GL (Fin 2) ℝ) (Y : M2) :
    (g.val * Y * (g⁻¹).val) 0 0 * (g.val * Y * (g⁻¹).val) 1 1 -
      (g.val * Y * (g⁻¹).val) 0 1 * (g.val * Y * (g⁻¹).val) 1 0 = Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0 := by
  have h : (g.val * Y * (g⁻¹).val).det = Y.det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc, ← Matrix.det_mul]
    have : (g⁻¹).val * g.val = 1 := by
      rw [← Units.val_mul, inv_mul_cancel]; rfl
    rw [this]; simp
  rw [Matrix.det_fin_two, Matrix.det_fin_two] at h
  exact h


lemma eta_mul (g h : GL (Fin 2) ℝ) : eta (g * h) = eta g * eta h := by
  unfold eta
  have hg := det_ne g
  have hh := det_ne h
  have hgh : (g * h).val.det = g.val.det * h.val.det := by
    rw [Units.val_mul, Matrix.det_mul]
  rw [hgh]
  rcases lt_or_gt_of_ne hg with h1 | h1 <;> rcases lt_or_gt_of_ne hh with h2 | h2
  · have : 0 < g.val.det * h.val.det := mul_pos_of_neg_of_neg h1 h2
    simp [this, h1.not_gt, h2.not_gt]
  · have : ¬ 0 < g.val.det * h.val.det := by nlinarith
    simp [this, h1.not_gt, h2]
  · have : ¬ 0 < g.val.det * h.val.det := by nlinarith
    simp [this, h1, h2.not_gt]
  · have : 0 < g.val.det * h.val.det := mul_pos h1 h2
    simp [this, h1, h2]

lemma eta_norm (g : GL (Fin 2) ℝ) : ‖eta g‖ = 1 := by
  unfold eta
  split_ifs <;> simp

lemma exists_neg_det_commute (X : M2)
    (h : 0 < disc X ∨ ∃ r : ℝ, X = r • (1 : M2)) :
    ∃ g : GL (Fin 2) ℝ, g.val * X = X * g.val ∧ g.val.det < 0 := by
  rcases h with h | ⟨r, hr⟩
  · set A : M2 := X - ((X 0 0 + X 1 1) / 2) • (1 : M2) with hA
    have hdet : A.det = -(disc X) / 4 := by
      simp [hA, Matrix.det_fin_two, disc]
      ring
    have hne : A.det ≠ 0 := by rw [hdet]; linarith
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A hne, ?_, ?_⟩
    · show A * X = X * A
      simp [hA, sub_mul, mul_sub]
    · show A.det < 0
      rw [hdet]; linarith
  · refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, -1] (by simp), ?_, ?_⟩
    · show !![(1 : ℝ), 0; 0, -1] * X = X * !![(1 : ℝ), 0; 0, -1]
      rw [hr]
      simp
    · show (!![(1 : ℝ), 0; 0, -1]).det < 0
      simp [Matrix.det_fin_two]

lemma part_two (X : M2) (h : 0 < disc X ∨ ∃ r : ℝ, X = r • (1 : M2)) :
    ¬ ∃ f : M2 → ℂ, QuasiInv f ∧ ∀ᶠ Y in nhds X, f Y = 1 := by
  rintro ⟨f, hf, hev⟩
  obtain ⟨g, hg, hd⟩ := exists_neg_det_commute X h
  have hdne : g.val.det ≠ 0 := hd.ne
  have hconj : g.val * X * (g⁻¹).val = X := by
    rw [hg, mul_assoc, ← Units.val_mul, mul_inv_cancel]; simp
  have h1 := hf g X
  rw [hconj] at h1
  have heta : eta g = -1 := by
    unfold eta; simp [hd.not_gt]
  rw [heta] at h1
  have h2 : f X = 1 := hev.self_of_nhds
  rw [h2] at h1
  norm_num at h1


abbrev E2 := EuclideanSpace ℝ (Fin 2)

noncomputable def piMap (Y : M2) : E2 :=
  WithLp.toLp 2 ![Y 0 0 + Y 1 1, Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0]

lemma piMap_zero (Y : M2) : piMap Y 0 = Y 0 0 + Y 1 1 := rfl

lemma piMap_one (Y : M2) : piMap Y 1 = Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0 := rfl

lemma piMap_conj (g : GL (Fin 2) ℝ) (Y : M2) : piMap (g.val * Y * (g⁻¹).val) = piMap Y := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, piMap_zero]; exact conj_tr g Y
  · simp only [Fin.mk_one, piMap_one]; exact conj_det g Y

lemma entry_contDiff (i j : Fin 2) : ContDiff ℝ ∞ (fun Y : M2 => Y i j) :=
  contDiff_apply_apply ℝ ℝ i j

lemma piMap_contDiff : ContDiff ℝ ∞ piMap := by
  apply contDiff_piLp' 
  intro i
  fin_cases i
  · exact (entry_contDiff 0 0).add (entry_contDiff 1 1)
  · exact ((entry_contDiff 0 0).mul (entry_contDiff 1 1)).sub
      ((entry_contDiff 0 1).mul (entry_contDiff 1 0))

lemma disc_eq (Y : M2) : disc Y = (piMap Y 0) ^ 2 - 4 * piMap Y 1 := by
  rw [piMap_zero, piMap_one]; unfold disc; ring

lemma ne_of_disc_neg (Y : M2) (h : disc Y < 0) : Y 1 0 ≠ 0 := by
  intro h0
  unfold disc at h
  rw [h0] at h
  nlinarith [sq_nonneg (Y 0 0 - Y 1 1)]

noncomputable def comp (p : E2) : M2 := !![0, -(p 1); 1, p 0]

lemma conj_companion (Y : M2) (hc : Y 1 0 ≠ 0) :
    ∃ P : GL (Fin 2) ℝ, P.val * comp (piMap Y) * (P⁻¹).val = Y := by
  have hdet : (!![1, Y 0 0; 0, Y 1 0] : M2).det ≠ 0 := by
    simpa [Matrix.det_fin_two] using hc
  have h1 : (!![1, Y 0 0; 0, Y 1 0] : M2) * comp (piMap Y) = Y * !![1, Y 0 0; 0, Y 1 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [comp, piMap_zero, piMap_one, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  set P := Matrix.GeneralLinearGroup.mkOfDetNeZero (!![1, Y 0 0; 0, Y 1 0] : M2) hdet with hPdef
  have hPv : P.val = !![1, Y 0 0; 0, Y 1 0] := rfl
  refine ⟨P, ?_⟩
  rw [hPv, h1, mul_assoc, ← hPv, ← Units.val_mul, mul_inv_cancel]
  simp

lemma sign_conj (g : GL (Fin 2) ℝ) (Y : M2) (hd : disc Y < 0) :
    0 < (g.val * Y * (g⁻¹).val) 1 0 * g.val.det * Y 1 0 := by
  have h1 := conj_10 g Y
  have hc := ne_of_disc_neg Y hd
  have hD := det_ne g
  have hrs : g.val 1 0 ≠ 0 ∨ g.val 1 1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hD
    rw [Matrix.det_fin_two, hcon.1, hcon.2]; ring
  unfold disc at hd
  rw [h1]
  set r := g.val 1 0
  set s := g.val 1 1
  have key : Y 1 0 * (Y 1 0 * s ^ 2 + (Y 0 0 - Y 1 1) * (r * s) - Y 0 1 * r ^ 2) =
      (Y 1 0 * s + (Y 0 0 - Y 1 1) * r / 2) ^ 2 - ((Y 0 0 - Y 1 1) ^ 2 + 4 * Y 0 1 * Y 1 0) / 4 * r ^ 2 := by
    ring
  have hpos : 0 < Y 1 0 * (Y 1 0 * s ^ 2 + (Y 0 0 - Y 1 1) * (r * s) - Y 0 1 * r ^ 2) := by
    rw [key]
    rcases hrs with hr | hs
    · have : 0 < r ^ 2 := by positivity
      nlinarith [sq_nonneg (Y 1 0 * s + (Y 0 0 - Y 1 1) * r / 2)]
    · by_cases hr : r = 0
      · rw [hr]
        have : 0 < (Y 1 0 * s) ^ 2 := by positivity
        nlinarith
      · have : 0 < r ^ 2 := by positivity
        nlinarith [sq_nonneg (Y 1 0 * s + (Y 0 0 - Y 1 1) * r / 2)]
  linarith


lemma sign_lemma (u v w : ℝ) (h : 0 < u * v * w) :
    (if 0 < u then (1 : ℝ) else -1) = (if 0 < v then (1 : ℝ) else -1) * (if 0 < w then (1 : ℝ) else -1) := by
  rcases mul_pos_iff.1 h with ⟨h12, hw'⟩ | ⟨h12, hw'⟩
  · rcases mul_pos_iff.1 h12 with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
    · simp [hu', hv', hw']
    · simp [hu'.not_gt, hv'.not_gt, hw']
  · rcases mul_neg_iff.1 h12 with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
    · simp [hu', hv'.not_gt, hw'.not_gt]
    · simp [hu'.not_gt, hv', hw'.not_gt]

lemma comp_continuous : Continuous comp := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [comp] <;> fun_prop

lemma comp_mem (X : M2) (Ω : Set M2) (hXΩ : X ∈ Ω)
    (hinv : ∀ (g : GL (Fin 2) ℝ) (Y : M2), Y ∈ Ω → g.val * Y * (g⁻¹).val ∈ Ω)
    (hX : disc X < 0) : comp (piMap X) ∈ Ω := by
  obtain ⟨P, hP⟩ := conj_companion X (ne_of_disc_neg X hX)
  have h := hinv P⁻¹ X hXΩ
  rw [inv_inv] at h
  have h1 : (P⁻¹).val * P.val = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  have key : ∀ C : M2, P.val * C * (P⁻¹).val = X → (P⁻¹).val * X * P.val = C := by
    intro C hC
    rw [← hC]
    calc (P⁻¹).val * (P.val * C * (P⁻¹).val) * P.val
        = ((P⁻¹).val * P.val) * C * ((P⁻¹).val * P.val) := by simp only [mul_assoc]
      _ = C := by rw [h1]; simp
  have := key _ hP
  rw [this] at h
  exact h


lemma part_three (X : M2) (hX : disc X < 0) (Ω : Set M2) (hΩ : IsOpen Ω) (hXΩ : X ∈ Ω)
    (hinv : ∀ (g : GL (Fin 2) ℝ) (Y : M2), Y ∈ Ω → g.val * Y * (g⁻¹).val ∈ Ω) :
    ∃ f : M2 → ℂ, QuasiInv f ∧ ContDiff ℝ ∞ f ∧ (∀ᶠ Y in nhds X, f Y = 1) ∧
      (∀ Y, ‖f Y‖ ≤ 1) ∧ tsupport f ⊆ Ω := by
  classical
  set p0 : E2 := piMap X with hp0
  set U : Set E2 := {p : E2 | p 0 ^ 2 - 4 * p 1 < 0} ∩ (comp ⁻¹' Ω) with hU
  have hUopen : IsOpen U := by
    refine IsOpen.inter ?_ (hΩ.preimage comp_continuous)
    exact isOpen_lt (by fun_prop) continuous_const
  have hp0U : p0 ∈ U := ⟨by show (piMap X) 0 ^ 2 - 4 * piMap X 1 < 0; rw [← disc_eq]; exact hX, comp_mem X Ω hXΩ hinv hX⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUopen p0 hp0U
  let b : ContDiffBump p0 := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hκ : X 1 0 ≠ 0 := ne_of_disc_neg X hX
  have hκ2 : 0 < X 1 0 * X 1 0 := mul_self_pos.2 hκ
  let B : M2 → ℝ := fun Y => b (piMap Y)
  let σ : M2 → ℝ := fun Y => if 0 < Y 1 0 * X 1 0 then 1 else -1
  let g0 : M2 → ℝ := fun Y => σ Y * B Y
  have hB_ball : ∀ Y, B Y ≠ 0 → piMap Y ∈ Metric.ball p0 (ε / 2) := by
    intro Y hY
    have h : piMap Y ∈ Function.support b := hY
    rw [b.support_eq] at h
    exact h
  have hCB : ∀ Y, piMap Y ∈ Metric.closedBall p0 (ε / 2) → disc Y < 0 ∧ comp (piMap Y) ∈ Ω := by
    intro Y hY
    have h := hball (Metric.closedBall_subset_ball (by linarith) hY)
    exact ⟨by rw [disc_eq]; exact h.1, h.2⟩
  have hBsm : ContDiff ℝ ∞ B := b.contDiff.comp piMap_contDiff
  have hcont10 : Continuous fun Y : M2 => Y 1 0 * X 1 0 :=
    ((entry_contDiff 1 0).continuous).mul continuous_const
  have hg0 : ContDiff ℝ ∞ g0 := by
    rw [contDiff_iff_contDiffAt]
    intro Y0
    by_cases hY0 : piMap Y0 ∈ Metric.closedBall p0 (ε / 2)
    · obtain ⟨hd0, -⟩ := hCB Y0 hY0
      have hprod : Y0 1 0 * X 1 0 ≠ 0 := mul_ne_zero (ne_of_disc_neg Y0 hd0) hκ
      rcases lt_or_gt_of_ne hprod with hneg | hpos
      · have hev : ∀ᶠ Y in nhds Y0, Y 1 0 * X 1 0 < 0 :=
          hcont10.continuousAt.eventually_lt continuousAt_const hneg
        have h2 : (fun Y => -B Y) =ᶠ[nhds Y0] g0 := by
          filter_upwards [hev] with Y hY
          simp [g0, σ, hY.not_gt]
        exact (hBsm.contDiffAt.neg).congr_of_eventuallyEq h2.symm
      · have hev : ∀ᶠ Y in nhds Y0, 0 < Y 1 0 * X 1 0 :=
          continuousAt_const.eventually_lt hcont10.continuousAt hpos
        have h2 : B =ᶠ[nhds Y0] g0 := by
          filter_upwards [hev] with Y hY
          simp [g0, σ, hY]
        exact hBsm.contDiffAt.congr_of_eventuallyEq h2.symm
    · have hev : ∀ᶠ Y in nhds Y0, piMap Y ∈ (Metric.closedBall p0 (ε / 2))ᶜ :=
        (Metric.isClosed_closedBall.isOpen_compl.preimage piMap_contDiff.continuous).mem_nhds hY0
      have h2 : (fun _ => (0 : ℝ)) =ᶠ[nhds Y0] g0 := by
        filter_upwards [hev] with Y hY
        have : ε / 2 < dist (piMap Y) p0 := by
          rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hY
          exact hY
        have hb : B Y = 0 := b.zero_of_le_dist this.le
        simp [g0, hb]
      exact contDiffAt_const.congr_of_eventuallyEq h2.symm
  refine ⟨fun Y => ((g0 Y : ℝ) : ℂ), ?_, ?_, ?_, ?_, ?_⟩
  · intro g Y
    have hpi := piMap_conj g Y
    have hB' : B (g.val * Y * (g⁻¹).val) = B Y := by simp only [B, hpi]
    have hη : eta g = ((if 0 < g.val.det then (1 : ℝ) else -1 : ℝ) : ℂ) := by
      unfold eta; split_ifs <;> simp
    by_cases hBY : B Y = 0
    · show ((g0 (g.val * Y * (g⁻¹).val) : ℝ) : ℂ) = eta g * ((g0 Y : ℝ) : ℂ)
      simp only [g0]
      rw [hB', hBY]
      simp
    · have hd : disc Y < 0 := (hCB Y (Metric.ball_subset_closedBall (hB_ball Y hBY))).1
      have hs := sign_conj g Y hd
      have hσ : σ (g.val * Y * (g⁻¹).val) =
          (if 0 < g.val.det then (1 : ℝ) else -1) * σ Y := by
        apply sign_lemma
        have : (g.val * Y * (g⁻¹).val) 1 0 * X 1 0 * g.val.det * (Y 1 0 * X 1 0) =
            ((g.val * Y * (g⁻¹).val) 1 0 * g.val.det * Y 1 0) * (X 1 0 * X 1 0) := by ring
        rw [this]
        exact mul_pos hs hκ2
      show ((g0 (g.val * Y * (g⁻¹).val) : ℝ) : ℂ) = eta g * ((g0 Y : ℝ) : ℂ)
      simp only [g0, hB', hσ, hη]
      push_cast
      ring
  · exact Complex.ofRealCLM.contDiff.comp hg0
  · have h1 : ∀ᶠ Y in nhds X, piMap Y ∈ Metric.ball p0 (ε / 4) :=
      piMap_contDiff.continuous.continuousAt.eventually
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
    have h2 : ∀ᶠ Y in nhds X, 0 < Y 1 0 * X 1 0 :=
      continuousAt_const.eventually_lt hcont10.continuousAt hκ2
    filter_upwards [h1, h2] with Y hY1 hY2
    have hb : B Y = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hY1)
    simp [g0, σ, hb, hY2]
  · intro Y
    have h0 : 0 ≤ B Y := b.nonneg
    have h1 : B Y ≤ 1 := b.le_one
    rw [Complex.norm_real, Real.norm_eq_abs]
    simp only [g0, σ]
    split_ifs <;> simp [abs_of_nonneg h0, h1]
  · have hS : IsClosed {Y : M2 | piMap Y ∈ Metric.closedBall p0 (ε / 2)} :=
      Metric.isClosed_closedBall.preimage piMap_contDiff.continuous
    have hsupp : Function.support (fun Y => ((g0 Y : ℝ) : ℂ)) ⊆
        {Y : M2 | piMap Y ∈ Metric.closedBall p0 (ε / 2)} := by
      intro Y hY
      refine Metric.ball_subset_closedBall (hB_ball Y ?_)
      intro h0
      apply hY
      simp [g0, h0]
    intro Y hY
    have hYS := closure_minimal hsupp hS hY
    obtain ⟨hd, hcm⟩ := hCB Y hYS
    obtain ⟨P, hP⟩ := conj_companion Y (ne_of_disc_neg Y hd)
    rw [← hP]
    exact hinv P _ hcm

theorem OMA.solution : type_of% @OMA.S_mo_486996.main := by
  refine ⟨⟨eta_mul, eta_norm⟩, part_two, ?_⟩
  intro X hX Ω hΩ hXΩ hinv
  exact part_three X hX Ω hΩ hXΩ hinv
