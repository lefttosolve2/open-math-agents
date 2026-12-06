import OMAStatements.S_mo_229290

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace OMA.X

noncomputable def g (a b η : ℝ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (a * t^2 + b * t) - ((η * t^2 : ℝ) : ℂ))

lemma norm_g (a b η t : ℝ) : ‖g a b η t‖ = Real.exp (-η * t^2) := by
  unfold g; rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, pow_two]

lemma continuous_g (a b η : ℝ) : Continuous (g a b η) := by
  unfold g; fun_prop

lemma integrable_g (a b η : ℝ) (hη : 0 < η) : Integrable (g a b η) := by
  refine Integrable.mono' (integrable_exp_neg_mul_sq hη)
    (continuous_g a b η).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [norm_g]

lemma antitone_fin3 (x : Fin 3 → ℝ) : Antitone x ↔ x 1 ≤ x 0 ∧ x 2 ≤ x 1 := by
  constructor
  · intro h; exact ⟨h (by decide), h (by decide)⟩
  · rintro ⟨h1, h2⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> linarith

lemma fub (a b η : Fin 3 → ℝ) (hη : ∀ j, 0 < η j) :
    OMA.S_mo_229290.damped a b η = ∫ y, g (a 1) (b 1) (η 1) y *
      ((∫ t in Ici y, g (a 0) (b 0) (η 0) t) * ∫ t in Iic y, g (a 2) (b 2) (η 2) t) ∧
    Integrable (fun y => g (a 1) (b 1) (η 1) y *
      ((∫ t in Ici y, g (a 0) (b 0) (η 0) t) * ∫ t in Iic y, g (a 2) (b 2) (η 2) t)) := by
  set S : Set (Fin 3 → ℝ) := {x | Antitone x}
  have hS : MeasurableSet S := isClosed_antitone.measurableSet
  set F : (Fin 3 → ℝ) → ℂ := fun x => ∏ j, g (a j) (b j) (η j) (x j) with hFdef
  have hF : ∀ x : Fin 3 → ℝ, Complex.exp (∑ j, (Complex.I * (a j * (x j)^2 + b j * x j)
      - ((η j * (x j)^2 : ℝ) : ℂ))) = F x := by
    intro x; simp only [F, g, Complex.exp_sum]
  have hd : OMA.S_mo_229290.damped a b η = ∫ x, S.indicator F x := by
    unfold OMA.S_mo_229290.damped; simp_rw [hF]; rw [integral_indicator hS]
  have hFi : Integrable F :=
    Integrable.fintype_prod (f := fun j => g (a j) (b j) (η j)) (fun j => integrable_g _ _ _ (hη j))
  have hFSi : Integrable (S.indicator F) := hFi.indicator hS
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1
  have he : MeasurePreserving e := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 1
  set H : ℝ × (Fin 2 → ℝ) → ℂ := fun p => S.indicator F (e.symm p) with hHdef
  have hH : Integrable H :=
    ((he.symm _).integrable_comp_emb e.symm.measurableEmbedding).mpr hFSi
  have h1 : ∫ x, S.indicator F x = ∫ p, H p := ((he.symm _).integral_comp' _).symm
  have hpt : ∀ y (z : Fin 2 → ℝ), H (y, z) = g (a 1) (b 1) (η 1) y *
      ∏ j : Fin 2, (![(Ici y).indicator (g (a 0) (b 0) (η 0)),
        (Iic y).indicator (g (a 2) (b 2) (η 2))] j) (z j) := by
    intro y z
    have e0 : e.symm (y, z) 0 = z 0 := rfl
    have e1 : e.symm (y, z) 1 = y := rfl
    have e2 : e.symm (y, z) 2 = z 1 := rfl
    simp only [hHdef, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
]
    by_cases h0 : y ≤ z 0 <;> by_cases h2 : z 1 ≤ y
    all_goals simp [indicator, S, antitone_fin3, e0, e1, e2, h0, h2, F, Fin.prod_univ_three]
    all_goals ring
  have hinner : ∀ y, ∫ z, H (y, z) = g (a 1) (b 1) (η 1) y *
      ((∫ t in Ici y, g (a 0) (b 0) (η 0) t) * ∫ t in Iic y, g (a 2) (b 2) (η 2) t) := by
    intro y
    simp_rw [hpt y]
    rw [integral_const_mul, integral_fintype_prod_volume_eq_prod, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [integral_indicator measurableSet_Ici, integral_indicator measurableSet_Iic]
  refine ⟨?_, ?_⟩
  · rw [hd, h1, Measure.volume_eq_prod, integral_prod _ hH]
    simp_rw [hinner]
  · have := hH.integral_prod_left
    simp_rw [hinner] at this
    exact this


noncomputable def pp (b η t : ℝ) : ℂ := 2 * (Complex.I - η) * t + Complex.I * b
noncomputable def qq (η : ℝ) : ℂ := 2 * (Complex.I - η)

lemma g_eq (b η t : ℝ) :
    g 1 b η t = Complex.exp ((Complex.I - η) * (t:ℂ)^2 + Complex.I * b * t) := by
  unfold g; congr 1; push_cast; ring

lemma pp_norm (b η : ℝ) (hb : |b| ≤ 1) {t : ℝ} (ht : 1 ≤ t) : t ≤ ‖pp b η t‖ := by
  have him : (pp b η t).im = 2 * t + b := by simp [pp]
  rw [abs_le] at hb
  calc t ≤ |(pp b η t).im| := by rw [him, abs_of_nonneg] <;> linarith
    _ ≤ _ := Complex.abs_im_le_norm _

lemma qq_norm (η : ℝ) (hη : 0 ≤ η) (hη1 : η ≤ 1) : ‖qq η‖ ≤ 4 := by
  unfold qq
  rw [norm_mul]
  have h1 : ‖Complex.I - (η:ℂ)‖ ≤ 2 := by
    calc ‖Complex.I - (η:ℂ)‖ ≤ ‖Complex.I‖ + ‖(η:ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 := by simp [abs_of_nonneg hη]; linarith
  have h2 : ‖(2:ℂ)‖ = 2 := by simp
  rw [h2]; linarith

lemma hasDeriv_F (b η t : ℝ) (hp : pp b η t ≠ 0) :
    HasDerivAt (fun s : ℝ => g 1 b η s * (1 / pp b η s + qq η / (pp b η s) ^ 3))
      (g 1 b η t * (1 - 3 * qq η ^ 2 / (pp b η t) ^ 4)) t := by
  have hPt : (2 * (Complex.I - η) * (t:ℂ) + Complex.I * b) = pp b η t := rfl
  have hPd : HasDerivAt (fun z : ℂ => 2 * (Complex.I - η) * z + Complex.I * b)
      (2 * (Complex.I - η)) (t:ℂ) := by
    have := ((hasDerivAt_id' (t:ℂ)).const_mul (2 * (Complex.I - η))).add_const (Complex.I * b)
    exact this.congr_deriv (by ring)
  have hE : HasDerivAt (fun z : ℂ => (Complex.I - η) * z^2 + Complex.I * b * z)
      ((Complex.I - η) * (2 * (t:ℂ)) + Complex.I * b) (t:ℂ) := by
    have := ((hasDerivAt_pow 2 (t:ℂ)).const_mul (Complex.I - η)).add
      ((hasDerivAt_id' (t:ℂ)).const_mul (Complex.I * b))
    exact this.congr_deriv (by push_cast; ring)
  have hne : (2 * (Complex.I - η) * (t:ℂ) + Complex.I * b) ≠ 0 := by rw [hPt]; exact hp
  have h1 := (hasDerivAt_const (t:ℂ) (1:ℂ)).div hPd hne
  have h3 := (hasDerivAt_const (t:ℂ) (qq η)).div (hPd.fun_pow 3) (pow_ne_zero 3 hne)
  have hall := (hE.cexp.mul (h1.add h3)).comp_ofReal
  have hfun : (fun s : ℝ => g 1 b η s * (1 / pp b η s + qq η / (pp b η s) ^ 3)) =
      (fun s : ℝ => Complex.exp ((Complex.I - η) * (s:ℂ)^2 + Complex.I * b * s) *
        (1 / (2 * (Complex.I - η) * (s:ℂ) + Complex.I * b) +
          qq η / (2 * (Complex.I - η) * (s:ℂ) + Complex.I * b) ^ 3)) := by
    funext s; rw [g_eq]; rfl
  rw [hfun]
  refine hall.congr_deriv ?_
  rw [g_eq, ← hPt]
  simp only [qq, Pi.add_apply, Pi.div_apply]
  have hEP : (Complex.I - ↑η) * (2 * (t:ℂ)) + Complex.I * ↑b =
      2 * (Complex.I - η) * t + Complex.I * b := by ring
  rw [hEP]
  generalize (2 * (Complex.I - η) * (t:ℂ) + Complex.I * b) = p at hne ⊢
  generalize Complex.exp ((Complex.I - ↑η) * ↑t ^ 2 + Complex.I * ↑b * ↑t) = E
  generalize (2 * (Complex.I - η)) = q
  push_cast
  field_simp
  ring

lemma norm_g_le (a b η t : ℝ) (hη : 0 ≤ η) : ‖g a b η t‖ ≤ 1 := by
  rw [norm_g, Real.exp_le_one_iff]; nlinarith [sq_nonneg t]

lemma pp_ne (b η : ℝ) (hb : |b| ≤ 1) {t : ℝ} (ht : 1 ≤ t) : pp b η t ≠ 0 := by
  intro h; have := pp_norm b η hb ht; rw [h, norm_zero] at this; linarith

lemma continuous_pp (b η : ℝ) : Continuous (pp b η) := by unfold pp; fun_prop

lemma tail_est (b η : ℝ) (hb : |b| ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1) {y : ℝ} (hy : 1 ≤ y) :
    ‖(∫ t in Ioi y, g 1 b η t) + g 1 b η y / pp b η y‖ ≤ 20 / y^3 := by
  have hy0 : 0 < y := by linarith
  set F := fun s : ℝ => g 1 b η s * (1 / pp b η s + qq η / (pp b η s) ^ 3) with hF
  set F' := fun s : ℝ => g 1 b η s * (1 - 3 * qq η ^ 2 / (pp b η s) ^ 4) with hF'
  set R := fun s : ℝ => g 1 b η s / (pp b η s)^4 with hR
  have hq := qq_norm η hη.le hη1
  have hgi : IntegrableOn (g 1 b η) (Ioi y) := (integrable_g _ _ _ hη).integrableOn
  have hRc : ContinuousOn R (Ioi y) := by
    refine (continuous_g _ _ _).continuousOn.div ((continuous_pp b η).pow 4).continuousOn ?_
    intro t ht; exact pow_ne_zero _ (pp_ne b η hb (le_trans hy (le_of_lt ht)))
  have hRle : ∀ t ∈ Ioi y, ‖R t‖ ≤ t ^ (-4:ℝ) := by
    intro t ht
    have ht1 : 1 ≤ t := le_trans hy (le_of_lt ht)
    have hpn := pp_norm b η hb ht1
    have hg1 := norm_g_le 1 b η t hη.le
    simp only [hR, norm_div, norm_pow]
    rw [Real.rpow_neg (by linarith), show ((4:ℝ)) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    rw [div_le_iff₀ (pow_pos (by linarith) 4)]
    calc ‖g 1 b η t‖ ≤ 1 := hg1
      _ = (t ^ 4)⁻¹ * t ^ 4 := by field_simp
      _ ≤ (t ^ 4)⁻¹ * ‖pp b η t‖ ^ 4 := by gcongr
  have hRi : IntegrableOn R (Ioi y) := by
    refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4:ℝ) < -1) hy0)
      (hRc.aestronglyMeasurable measurableSet_Ioi) ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioi hRle
  have hF'i : IntegrableOn F' (Ioi y) := by
    refine (hgi.sub (hRi.const_mul (3 * qq η ^ 2))).congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [hF', hR, Pi.sub_apply]; ring
  have hFT : Tendsto F atTop (𝓝 0) := by
    have h5 : Tendsto (fun s : ℝ => 5 / s) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero_norm' ?_ h5
    filter_upwards [eventually_ge_atTop 1] with s hs
    have hpn := pp_norm b η hb hs
    have hg1 := norm_g_le 1 b η s hη.le
    have hs0 : 0 < s := by linarith
    simp only [hF, norm_mul]
    have e1 : 1 / ‖pp b η s‖ ≤ 1 / s := one_div_le_one_div_of_le hs0 hpn
    have e2 : ‖qq η‖ / ‖pp b η s‖ ^ 3 ≤ 4 / s := by
      rw [div_le_div_iff₀ (pow_pos (by linarith) 3) hs0]
      have : s ≤ ‖pp b η s‖ ^ 3 := by
        calc s = s * 1 * 1 := by ring
          _ ≤ ‖pp b η s‖ * ‖pp b η s‖ * ‖pp b η s‖ := by
            gcongr <;> linarith
          _ = _ := by ring
      nlinarith [norm_nonneg (qq η)]
    calc ‖g 1 b η s‖ * (‖1 / pp b η s + qq η / pp b η s ^ 3‖) ≤ 1 * (1 / s + 4 / s) := by
          gcongr
          calc _ ≤ ‖1 / pp b η s‖ + ‖qq η / pp b η s ^ 3‖ := norm_add_le _ _
            _ ≤ _ := by simp only [norm_div, norm_one, norm_pow]; linarith
      _ = 5 / s := by ring
  have hFTC : ∫ t in Ioi y, F' t = 0 - F y :=
    integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t ht => hasDeriv_F b η t (pp_ne b η hb (le_trans hy ht))) hF'i hFT
  have hsplit : ∫ t in Ioi y, g 1 b η t = (∫ t in Ioi y, F' t) + 3 * qq η ^ 2 * ∫ t in Ioi y, R t := by
    rw [← integral_const_mul, ← integral_add hF'i (hRi.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp only [hF', hR]; ring
  have hpy := pp_ne b η hb hy
  have hkey : (∫ t in Ioi y, g 1 b η t) + g 1 b η y / pp b η y =
      -(g 1 b η y * qq η / (pp b η y)^3) + 3 * qq η ^ 2 * ∫ t in Ioi y, R t := by
    rw [hsplit, hFTC]; simp only [hF]; field_simp; ring
  have hIR : ‖∫ t in Ioi y, R t‖ ≤ 1 / (3 * y^3) := by
    have := norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4:ℝ) < -1) hy0)
      (ae_restrict_of_forall_mem measurableSet_Ioi hRle)
    rw [integral_Ioi_rpow_of_lt (by norm_num) hy0] at this
    convert this using 1
    rw [show (-4:ℝ) + 1 = -((3:ℕ):ℝ) by norm_num, Real.rpow_neg hy0.le, Real.rpow_natCast]
    field_simp
    norm_num
  rw [hkey]
  have hpn := pp_norm b η hb hy
  have hg1 := norm_g_le 1 b η y hη.le
  have hy3 : y^3 ≤ ‖pp b η y‖^3 := by gcongr
  calc ‖-(g 1 b η y * qq η / (pp b η y)^3) + 3 * qq η ^ 2 * ∫ t in Ioi y, R t‖
      ≤ ‖g 1 b η y * qq η / (pp b η y)^3‖ + ‖3 * qq η ^ 2 * ∫ t in Ioi y, R t‖ := by
        rw [← norm_neg (g 1 b η y * qq η / (pp b η y)^3)]; exact norm_add_le _ _
    _ ≤ 1 * 4 / y^3 + 3 * 4^2 * (1 / (3 * y^3)) := by
        gcongr
        · simp only [norm_div, norm_mul, norm_pow]
          gcongr
        · simp only [norm_mul, norm_pow]
          have : ‖(3:ℂ)‖ = 3 := by simp
          rw [this]; gcongr
    _ = 20 / y^3 := by field_simp; ring

lemma exp_bound (ε y : ℝ) (hε : 0 < ε) (hy : y ≠ 0) :
    Real.exp (-ε * y^2) ≤ 4 / (ε^2 * y^4) := by
  have hpos : 0 < ε^2 * y^4 := by positivity
  have h1 : ε * y^2 / 2 + 1 ≤ Real.exp (ε * y^2 / 2) := Real.add_one_le_exp _
  have h2 : (ε * y^2 / 2)^2 ≤ Real.exp (ε * y^2) := by
    have : Real.exp (ε * y^2) = Real.exp (ε * y^2 / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [this]
    have h0 : 0 ≤ ε * y^2 / 2 := by positivity
    nlinarith
  rw [show -ε * y^2 = -(ε * y^2) by ring, Real.exp_neg, le_div_iff₀ hpos,
    inv_mul_le_iff₀ (Real.exp_pos _)]
  nlinarith

lemma setInt_le_M (b ε : ℝ) (hε : 0 < ε) (s : Set ℝ) :
    ‖∫ t in s, g 1 b ε t‖ ≤ ∫ t, ‖g 1 b ε t‖ :=
  (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral (integrable_g _ _ _ hε).norm (Eventually.of_forall fun _ => norm_nonneg _))

lemma tail_decay (b ε : ℝ) (hb : |b| ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) {y : ℝ} (hy : 1 ≤ y) :
    ‖∫ t in Ioi y, g 1 b ε t‖ ≤ 4 / (ε^2 * y^4) + 20 / y^3 := by
  have h := tail_est b ε hb hε hε1 hy
  have hpn := pp_norm b ε hb hy
  have hgp : ‖g 1 b ε y / pp b ε y‖ ≤ 4 / (ε^2 * y^4) := by
    rw [norm_div, norm_g]
    calc Real.exp (-ε * y^2) / ‖pp b ε y‖ ≤ Real.exp (-ε * y^2) / 1 := by
          gcongr; linarith
      _ ≤ _ := by rw [div_one]; exact exp_bound ε y hε (by linarith)
  calc ‖∫ t in Ioi y, g 1 b ε t‖
      = ‖((∫ t in Ioi y, g 1 b ε t) + g 1 b ε y / pp b ε y) - g 1 b ε y / pp b ε y‖ := by
        congr 1; ring
    _ ≤ ‖(∫ t in Ioi y, g 1 b ε t) + g 1 b ε y / pp b ε y‖ + ‖g 1 b ε y / pp b ε y‖ :=
        norm_sub_le _ _
    _ ≤ 20 / y^3 + 4 / (ε^2 * y^4) := add_le_add h hgp
    _ = _ := by ring

lemma left_decay (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) {y : ℝ} (hy : y ≤ -1) :
    ‖∫ t in Iic y, g 1 1 ε t‖ ≤ 4 / (ε^2 * y^4) + 20 / (-y)^3 := by
  have hrefl : ∫ t in Iic y, g 1 1 ε t = ∫ t in Ioi (-y), g 1 (-1) ε t := by
    rw [← integral_comp_neg_Iic]
    refine setIntegral_congr_fun measurableSet_Iic (fun t _ => ?_)
    unfold g; congr 1; push_cast; ring
  rw [hrefl]
  have := tail_decay (-1) ε (by norm_num) hε hε1 (y := -y) (by linarith)
  convert this using 2; ring

lemma G_left (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {y : ℝ} (hy : y ≤ 1) :
    ‖∫ t in Ioi y, g 1 1 δ t‖ ≤ 22 - y := by
  have hi := (integrable_g 1 1 δ hδ)
  have hsplit : ∫ t in Ioi y, g 1 1 δ t =
      (∫ t in Ioc y 1, g 1 1 δ t) + ∫ t in Ioi 1, g 1 1 δ t := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi.integrableOn
      hi.integrableOn, Ioc_union_Ioi_eq_Ioi hy]
  have h1 : ‖∫ t in Ioc y 1, g 1 1 δ t‖ ≤ 1 - y := by
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc y 1) (f := g 1 1 δ)
      (C := 1) measure_Ioc_lt_top (fun t _ => norm_g_le 1 1 δ t hδ.le)
    rwa [Real.volume_real_Ioc, one_mul, max_eq_left (by linarith)] at this
  have h2 : ‖∫ t in Ioi 1, g 1 1 δ t‖ ≤ 21 := by
    have h := tail_est 1 δ (by norm_num) hδ hδ1 (le_refl 1)
    have hgp : ‖g 1 1 δ 1 / pp 1 δ 1‖ ≤ 1 := by
      rw [norm_div]
      have := pp_norm 1 δ (by norm_num) (le_refl (1:ℝ))
      rw [div_le_one (by linarith)]
      linarith [norm_g_le 1 1 δ 1 hδ.le]
    calc ‖∫ t in Ioi 1, g 1 1 δ t‖
        = ‖((∫ t in Ioi 1, g 1 1 δ t) + g 1 1 δ 1 / pp 1 δ 1) - g 1 1 δ 1 / pp 1 δ 1‖ := by
          congr 1; ring
      _ ≤ _ := norm_sub_le _ _
      _ ≤ 20 / 1^3 + 1 := add_le_add h hgp
      _ = 21 := by norm_num
  rw [hsplit]
  linarith [norm_add_le (∫ t in Ioc y 1, g 1 1 δ t) (∫ t in Ioi 1, g 1 1 δ t)]

lemma aux_ineq (A u : ℝ) (hA : 0 ≤ A) (hu : 1 ≤ u) :
    (22 + u) * (A / u^4 + 20 / u^3) ≤ 46 * (A + 20) / (1 + u^2) := by
  have hu0 : 0 < u := by linarith
  have hX : A / u^4 + 20 / u^3 ≤ (A + 20) / u^3 := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have : u^3 ≤ u^4 := by nlinarith [pow_pos hu0 3]
    nlinarith [pow_pos hu0 3, pow_pos hu0 4, pow_pos hu0 7, mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 20 * u^3)]
  rw [le_div_iff₀ (by positivity)]
  have h0 : 0 ≤ A / u^4 + 20 / u^3 := by positivity
  calc (22 + u) * (A / u^4 + 20 / u^3) * (1 + u^2)
      ≤ (23 * u) * ((A + 20) / u^3) * (2 * u^2) := by
        gcongr <;> nlinarith
    _ = 46 * (A + 20) := by field_simp; ring

lemma left_bound (ε δ : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {y : ℝ} (hy : y ≤ 1) :
    ‖g (-1) (-1) δ y * ((∫ t in Ioi y, g 1 1 δ t) * ∫ t in Iic y, g 1 1 ε t)‖ ≤
      (46 * (∫ t, ‖g 1 1 ε t‖) + 46 * (4 / ε^2 + 20)) / (1 + y^2) := by
  set M := ∫ t, ‖g 1 1 ε t‖
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  have hG := G_left δ hδ hδ1 hy
  have h1 := norm_g_le (-1) (-1) δ y hδ.le
  rw [norm_mul, norm_mul]
  have hHM : ‖∫ t in Iic y, g 1 1 ε t‖ ≤ M := setInt_le_M 1 ε hε _
  have hHn := norm_nonneg (∫ t in Iic y, g 1 1 ε t)
  have hGn := norm_nonneg (∫ t in Ioi y, g 1 1 δ t)
  have step : ‖g (-1) (-1) δ y‖ * (‖∫ t in Ioi y, g 1 1 δ t‖ * ‖∫ t in Iic y, g 1 1 ε t‖)
      ≤ (22 - y) * ‖∫ t in Iic y, g 1 1 ε t‖ := by
    calc _ ≤ 1 * ((22 - y) * ‖∫ t in Iic y, g 1 1 ε t‖) := by gcongr
      _ = _ := one_mul _
  refine step.trans ?_
  by_cases hy1 : -1 ≤ y
  · rw [le_div_iff₀ (by positivity)]
    have : y^2 ≤ 1 := by nlinarith
    have hA : 0 ≤ 46 * (4 / ε^2 + 20) := by positivity
    calc (22 - y) * ‖∫ t in Iic y, g 1 1 ε t‖ * (1 + y^2) ≤ 23 * M * 2 := by
          gcongr <;> linarith
      _ ≤ _ := by linarith
  · push_neg at hy1
    have hL := left_decay ε hε hε1 hy1.le
    have hy4 : y^4 = (-y)^4 := by ring
    rw [hy4] at hL
    have hA : 0 ≤ 4 / ε^2 := by positivity
    have := aux_ineq (4 / ε^2) (-y) hA (by linarith)
    rw [show (-y)^2 = y^2 by ring, show 22 + -y = 22 - y by ring] at this
    have hL' : ‖∫ t in Iic y, g 1 1 ε t‖ ≤ 4 / ε^2 / (-y)^4 + 20 / (-y)^3 := by
      rw [div_div]; exact hL
    calc (22 - y) * ‖∫ t in Iic y, g 1 1 ε t‖ ≤ (22 - y) * (4 / ε^2 / (-y)^4 + 20 / (-y)^3) := by
          gcongr; linarith
      _ ≤ 46 * (4 / ε ^ 2 + 20) / (1 + y ^ 2) := this
      _ ≤ _ := by gcongr; linarith

lemma right_bound (ε δ : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {y : ℝ} (hy : 1 ≤ y) :
    ‖g (-1) (-1) δ y * ((∫ t in Ioi y, g 1 1 δ t) * ∫ t in Iic y, g 1 1 ε t) -
      (-((∫ t, g 1 1 ε t) / (2 * (Complex.I - δ))) * ((Real.exp (-2 * δ * y^2) / y : ℝ) : ℂ))‖ ≤
      (2 * (21 * (∫ t, ‖g 1 1 ε t‖) + 4 / ε^2 + 20)) / (1 + y^2) := by
  set M := ∫ t, ‖g 1 1 ε t‖
  set C3 := ∫ t, g 1 1 ε t
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  have hC3 : ‖C3‖ ≤ M := norm_integral_le_integral_norm _
  have hy0 : 0 < y := by linarith
  set G := ∫ t in Ioi y, g 1 1 δ t
  set p := pp 1 δ y
  set T := ∫ t in Ioi y, g 1 1 ε t
  set H := ∫ t in Iic y, g 1 1 ε t
  set E := G + g 1 1 δ y / p with hEdef
  have hpn : y ≤ ‖p‖ := pp_norm 1 δ (by norm_num) hy
  have hp0 : p ≠ 0 := pp_ne 1 δ (by norm_num) hy
  have hE : ‖E‖ ≤ 20 / y^3 := tail_est 1 δ (by norm_num) hδ hδ1 hy
  have hT : ‖T‖ ≤ 4 / (ε^2 * y^4) + 20 / y^3 := tail_decay 1 ε (by norm_num) hε hε1 hy
  have hHM : ‖H‖ ≤ M := setInt_le_M 1 ε hε _
  have hHT : H = C3 - T := by
    rw [eq_sub_iff_add_eq]
    exact intervalIntegral.integral_Iic_add_Ioi (b := y) (integrable_g 1 1 ε hε).integrableOn
      (integrable_g 1 1 ε hε).integrableOn
  set w : ℂ := ((Real.exp (-2 * δ * y^2) : ℝ) : ℂ)
  have hw : g (-1) (-1) δ y * g 1 1 δ y = w := by
    unfold g; rw [← Complex.exp_add]; simp only [w]; rw [Complex.ofReal_exp]; congr 1
    push_cast; ring
  have hwn : ‖w‖ ≤ 1 := by
    simp only [w, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg y]
  have hIδ : 1 ≤ ‖Complex.I - (δ:ℂ)‖ := by
    have := Complex.abs_im_le_norm (Complex.I - (δ:ℂ)); simpa using this
  have hGE : G = E - g 1 1 δ y / p := by rw [hEdef]; ring
  have hq0 : (2 * (Complex.I - δ) : ℂ) ≠ 0 := by
    intro h
    have h' : Complex.I - (δ:ℂ) = 0 := (mul_eq_zero.mp h).resolve_left two_ne_zero
    rw [h', norm_zero] at hIδ; linarith
  have hy0' : (y:ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
  have hident : g (-1) (-1) δ y * (G * H) -
      (-(C3 / (2 * (Complex.I - δ))) * ((Real.exp (-2 * δ * y^2) / y : ℝ) : ℂ)) =
      g (-1) (-1) δ y * E * H + w * T / p -
        C3 * w * (-Complex.I / (p * (2 * (Complex.I - δ) * y))) := by
    have hp' : p = 2 * (Complex.I - δ) * y + Complex.I * ((1:ℝ):ℂ) := rfl
    have hcast : ((Real.exp (-2 * δ * y^2) / y : ℝ) : ℂ) = w / y := by
      simp only [w, Complex.ofReal_div]
    rw [hcast, hGE, hHT, ← hw]
    clear_value p E G H T w C3
    generalize hqq : 2 * (Complex.I - (δ:ℂ)) = q at hp' hq0 ⊢
    have hI : Complex.I = p - q * y := by rw [hp']; push_cast; ring
    rw [hI]
    field_simp
    ring
  rw [hident]
  have hqn : 2 ≤ ‖(2 * (Complex.I - δ) : ℂ)‖ := by
    rw [norm_mul]; simp only [Complex.norm_ofNat]; linarith
  have hgm := norm_g_le (-1) (-1) δ y hδ.le
  have hEn := norm_nonneg E
  have hy2 : 1 ≤ y^2 := by nlinarith
  have b1 : ‖g (-1) (-1) δ y * E * H‖ ≤ 20 * M / y^2 := by
    rw [norm_mul, norm_mul]
    calc ‖g (-1) (-1) δ y‖ * ‖E‖ * ‖H‖ ≤ 1 * (20 / y^3) * M := by gcongr
      _ ≤ 20 * M / y^2 := by
        rw [one_mul, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : y^2 ≤ y^3 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 20 * M)]
  have b2 : ‖w * T / p‖ ≤ (4 / ε^2 + 20) / y^2 := by
    rw [norm_div, norm_mul]
    have hy4 : y^2 ≤ y^4 := by nlinarith
    have hy3 : y^2 ≤ y^3 := by nlinarith
    have hT' : ‖T‖ ≤ (4 / ε^2 + 20) / y^2 := by
      refine hT.trans ?_
      rw [add_div]
      refine add_le_add ?_ ?_
      · rw [← div_div]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hy4
      · exact div_le_div_of_nonneg_left (by positivity) (by positivity) hy3
    calc ‖w‖ * ‖T‖ / ‖p‖ ≤ 1 * ((4 / ε^2 + 20) / y^2) / 1 := by
          gcongr; linarith
      _ = _ := by ring
  have b3 : ‖C3 * w * (-Complex.I / (p * (2 * (Complex.I - δ) * y)))‖ ≤ M / y^2 := by
    rw [norm_mul, norm_mul, norm_div, norm_neg, Complex.norm_I, norm_mul, norm_mul]
    have hyn : ‖(y:ℂ)‖ = y := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0]
    rw [hyn]
    calc ‖C3‖ * ‖w‖ * (1 / (‖p‖ * (‖(2 * (Complex.I - δ) : ℂ)‖ * y))) ≤ M * 1 * (1 / (y * (2 * y))) := by
          gcongr
      _ ≤ M / y^2 := by
          rw [mul_one, mul_one_div]; gcongr; nlinarith
  have hB : (20 * M + (4 / ε^2 + 20) + M) / y^2 ≤ (2 * (21 * M + 4 / ε^2 + 20)) / (1 + y^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ 21 * M + 4 / ε^2 + 20 := by positivity
    nlinarith
  calc _ ≤ ‖g (-1) (-1) δ y * E * H + w * T / p‖ +
        ‖C3 * w * (-Complex.I / (p * (2 * (Complex.I - δ) * y)))‖ := norm_sub_le _ _
    _ ≤ ‖g (-1) (-1) δ y * E * H‖ + ‖w * T / p‖ +
        ‖C3 * w * (-Complex.I / (p * (2 * (Complex.I - δ) * y)))‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ 20 * M / y^2 + (4 / ε^2 + 20) / y^2 + M / y^2 := by gcongr
    _ = (20 * M + (4 / ε^2 + 20) + M) / y^2 := by ring
    _ ≤ _ := hB


lemma bound_set (s : Set ℝ) (hs : MeasurableSet s) (F : ℝ → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ y ∈ s, ‖F y‖ ≤ K / (1 + y^2)) : ‖∫ y in s, F y‖ ≤ K * Real.pi := by
  have hi : Integrable (fun y : ℝ => K * (1 + y^2)⁻¹) := integrable_inv_one_add_sq.const_mul K
  calc ‖∫ y in s, F y‖ ≤ ∫ y in s, K * (1 + y^2)⁻¹ := by
        refine norm_integral_le_of_norm_le hi.integrableOn ?_
        refine ae_restrict_of_forall_mem hs (fun y hy => ?_)
        rw [← div_eq_mul_inv]; exact h y hy
    _ ≤ ∫ y, K * (1 + y^2)⁻¹ :=
        setIntegral_le_integral hi (Eventually.of_forall fun y => by positivity)
    _ = K * Real.pi := by rw [integral_const_mul, integral_univ_inv_one_add_sq]

noncomputable def rr (δ : ℝ) (y : ℝ) : ℝ := Real.exp (-2 * δ * y^2) / y

lemma rr_integrable (δ : ℝ) (hδ : 0 < δ) : IntegrableOn (rr δ) (Ioi 1) := by
  have hb : Integrable (fun y : ℝ => Real.exp (-(2 * δ) * y^2)) := integrable_exp_neg_mul_sq (by linarith)
  refine Integrable.mono' hb.integrableOn ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    unfold rr
    refine ContinuousOn.div (by fun_prop) continuousOn_id ?_
    intro y hy; exact ne_of_gt (lt_trans one_pos hy)
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
    have hy1 : 1 < y := hy
    unfold rr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by linarith)]
    have := Real.exp_pos (-(2 * δ) * y^2)
    rw [show -(2 * δ) * y^2 = -2 * δ * y^2 by ring] at this ⊢
    nlinarith

lemma rr_lower (δ R : ℝ) (hδ : 0 < δ) (hR : 1 ≤ R) (hδR : δ * R^2 ≤ 1) :
    Real.exp (-2) * Real.log R ≤ ∫ y in Ioi 1, rr δ y := by
  have h1 : ∫ y in Ioc 1 R, rr δ y ≤ ∫ y in Ioi 1, rr δ y := by
    refine setIntegral_mono_set (rr_integrable δ hδ) ?_ (Eventually.of_forall fun y hy => ?_)
    · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
      have hy1 : 1 < y := hy
      unfold rr; positivity
    · exact hy.1
  have hii : IntervalIntegrable (fun y : ℝ => y⁻¹) volume 1 R :=
    intervalIntegral.intervalIntegrable_inv (fun x hx => by
      rw [Set.uIcc_of_le hR] at hx; linarith [hx.1]) continuousOn_id
  have h2 : Real.exp (-2) * ∫ y in Ioc 1 R, y⁻¹ ≤ ∫ y in Ioc 1 R, rr δ y := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ?_ ((rr_integrable δ hδ).mono_set Ioc_subset_Ioi_self)
      measurableSet_Ioc (fun y hy => ?_)
    · have := (hii.const_mul (Real.exp (-2)))
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR] at this
      exact this
    · obtain ⟨hy1, hyR⟩ := hy
      have hy0 : 0 < y := by linarith
      unfold rr
      rw [div_eq_mul_inv]
      gcongr
      have : δ * y^2 ≤ 1 := le_trans (by gcongr) hδR
      linarith
  have h3 : ∫ y in Ioc 1 R, y⁻¹ = Real.log R := by
    rw [← intervalIntegral.integral_of_le hR, integral_inv_of_pos one_pos (by linarith), div_one]
  rw [h3] at h2
  linarith

noncomputable def ff (δ ε : ℝ) (y : ℝ) : ℂ :=
  g (-1) (-1) δ y * ((∫ t in Ioi y, g 1 1 δ t) * ∫ t in Iic y, g 1 1 ε t)

lemma damped_eq (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    OMA.S_mo_229290.damped ![1, -1, 1] ![1, -1, 1] ![δ, δ, ε] = ∫ y, ff δ ε y ∧
      Integrable (ff δ ε) := by
  have h := fub ![1, -1, 1] ![1, -1, 1] ![δ, δ, ε] (by
    intro j; fin_cases j <;> simp [hδ, hε])
  simp only [integral_Ici_eq_integral_Ioi] at h
  exact h

lemma C3_ne (ε : ℝ) (hε : 0 < ε) : (∫ t, g 1 1 ε t) ≠ 0 := by
  have hfun : (fun t : ℝ => g 1 1 ε t) =
      fun t : ℝ => Complex.exp ((Complex.I - ε) * (t:ℂ)^2 + Complex.I * t + 0) := by
    funext t; rw [g_eq]; congr 1; push_cast; ring
  have hre : (Complex.I - (ε:ℂ)).re < 0 := by simp; linarith
  rw [hfun, integral_cexp_quadratic hre]
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  rw [Ne, Complex.cpow_eq_zero_iff]
  rintro ⟨h, -⟩
  have hne : Complex.I - (ε:ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this
  have hpi : ((Real.pi:ℝ):ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact div_ne_zero hpi (neg_ne_zero.mpr hne) h


lemma main_lower (ε δ : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ‖∫ t, g 1 1 ε t‖ / 4 * (∫ y in Ioi 1, rr δ y) -
      ((46 * (∫ t, ‖g 1 1 ε t‖) + 46 * (4 / ε^2 + 20)) +
        (2 * (21 * (∫ t, ‖g 1 1 ε t‖) + 4 / ε^2 + 20))) * Real.pi ≤ ‖∫ y, ff δ ε y‖ := by
  set M := ∫ t, ‖g 1 1 ε t‖
  set C3 := ∫ t, g 1 1 ε t
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  set K1 := 46 * M + 46 * (4 / ε^2 + 20)
  set K2 := 2 * (21 * M + 4 / ε^2 + 20)
  have hK1 : 0 ≤ K1 := by positivity
  have hK2 : 0 ≤ K2 := by positivity
  have hi := (damped_eq δ ε hδ hε).2
  set c0 : ℂ := -(C3 / (2 * (Complex.I - δ)))
  set m : ℝ → ℂ := fun y => c0 * ((rr δ y : ℝ) : ℂ)
  have hm : IntegrableOn m (Ioi 1) := ((rr_integrable δ hδ).ofReal).const_mul c0
  set J := ∫ y in Ioi 1, rr δ y
  have hJ : 0 ≤ J := setIntegral_nonneg measurableSet_Ioi (fun y hy => by
    have hy1 : 1 < y := hy
    unfold rr; positivity)
  have hsplit : ∫ y, ff δ ε y = (∫ y in Iic 1, ff δ ε y) + ((∫ y in Ioi 1, (ff δ ε y - m y)) + c0 * (J:ℂ)) := by
    rw [integral_sub hi.integrableOn hm, ← intervalIntegral.integral_Iic_add_Ioi (b := 1) hi.integrableOn hi.integrableOn]
    simp only [m]
    rw [integral_const_mul, show (∫ a in Ioi 1, ((rr δ a : ℝ) : ℂ)) = (J:ℂ) from integral_complex_ofReal]
    ring
  have hA : ‖∫ y in Iic 1, ff δ ε y‖ ≤ K1 * Real.pi :=
    bound_set _ measurableSet_Iic _ K1 hK1 (fun y hy => left_bound ε δ hε hε1 hδ hδ1 hy)
  have hB : ‖∫ y in Ioi 1, (ff δ ε y - m y)‖ ≤ K2 * Real.pi :=
    bound_set _ measurableSet_Ioi _ K2 hK2 (fun y hy => by
      have := right_bound ε δ hε hε1 hδ hδ1 (y := y) (le_of_lt hy)
      simpa [m, rr, c0, ff] using this)
  have hc0 : ‖C3‖ / 4 ≤ ‖c0‖ := by
    simp only [c0, norm_neg, norm_div, norm_mul, Complex.norm_ofNat]
    have h2 : ‖Complex.I - (δ:ℂ)‖ ≤ 2 := by
      calc ‖Complex.I - (δ:ℂ)‖ ≤ ‖Complex.I‖ + ‖(δ:ℂ)‖ := norm_sub_le _ _
        _ ≤ 2 := by simp [abs_of_pos hδ]; linarith
    have h1 : 0 < ‖Complex.I - (δ:ℂ)‖ := by
      have := Complex.abs_im_le_norm (Complex.I - (δ:ℂ)); simp at this; linarith
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [norm_nonneg C3]
  have hC : ‖c0 * (J:ℂ)‖ = ‖c0‖ * J := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hJ]
  rw [hsplit]
  have t1 := norm_add_le (∫ y in Iic 1, ff δ ε y) ((∫ y in Ioi 1, (ff δ ε y - m y)) + c0 * (J:ℂ))
  have t2 : ‖c0 * (J:ℂ)‖ ≤ ‖(∫ y in Iic 1, ff δ ε y) + ((∫ y in Ioi 1, (ff δ ε y - m y)) + c0 * (J:ℂ))‖ +
      ‖∫ y in Iic 1, ff δ ε y‖ + ‖∫ y in Ioi 1, (ff δ ε y - m y)‖ := by
    have e : c0 * (J:ℂ) = ((∫ y in Iic 1, ff δ ε y) + ((∫ y in Ioi 1, (ff δ ε y - m y)) + c0 * (J:ℂ)))
        - (∫ y in Iic 1, ff δ ε y) - (∫ y in Ioi 1, (ff δ ε y - m y)) := by ring
    calc ‖c0 * (J:ℂ)‖ = ‖_ - _ - _‖ := congrArg norm e
      _ ≤ _ := norm_sub_le_of_le (norm_sub_le _ _) le_rfl
  have : ‖C3‖ / 4 * J ≤ ‖c0‖ * J := mul_le_mul_of_nonneg_right hc0 hJ
  nlinarith

end OMA.X

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_229290.main) := by
  intro hmain
  obtain ⟨L, hL⟩ := hmain 3 (by norm_num) ![1, -1, 1] ![1, -1, 1] (by
    intro j; fin_cases j <;> norm_num)
  rw [Metric.tendsto_nhdsWithin_nhds] at hL
  obtain ⟨r, hr, hrL⟩ := hL 1 one_pos
  set ε0 : ℝ := min 1 (r / 2)
  have hε0 : 0 < ε0 := lt_min one_pos (by linarith)
  have hε01 : ε0 ≤ 1 := min_le_left _ _
  have hε0r : ε0 < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  set M := ∫ t, ‖OMA.X.g 1 1 ε0 t‖
  set C3 := ∫ t, OMA.X.g 1 1 ε0 t
  set K := ((46 * M + 46 * (4 / ε0^2 + 20)) + (2 * (21 * M + 4 / ε0^2 + 20))) * Real.pi
  have hC3 : 0 < ‖C3‖ := norm_pos_iff.mpr (OMA.X.C3_ne ε0 hε0)
  set c : ℝ := ‖C3‖ / 4 * Real.exp (-2)
  have hc : 0 < c := by positivity
  set N : ℝ := (K + ‖L‖ + 1) / c + 1
  set R : ℝ := Real.exp N
  have hN0 : 0 ≤ N := by
    have : 0 ≤ K := by
      have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
      positivity
    positivity
  have hR : 1 ≤ R := Real.one_le_exp hN0
  have hR0 : 0 < R := by linarith
  set δ : ℝ := ε0 / R^2
  have hδ : 0 < δ := by positivity
  have hδε : δ ≤ ε0 := div_le_self hε0.le (by nlinarith)
  have hδR : δ * R^2 ≤ 1 := by
    simp only [δ]; rw [div_mul_cancel₀ _ (by positivity)]; exact hε01
  have hlow := OMA.X.main_lower ε0 δ hε0 hε01 hδ (by linarith)
  have hJ := OMA.X.rr_lower δ R hδ hR hδR
  rw [Real.log_exp] at hJ
  obtain ⟨hdeq, -⟩ := OMA.X.damped_eq δ ε0 hδ hε0
  have hmem : (![δ, δ, ε0] : Fin 3 → ℝ) ∈ {η : Fin 3 → ℝ | ∀ j, 0 < η j} := by
    intro j; fin_cases j <;> simp [hδ, hε0]
  have hdist : dist (![δ, δ, ε0] : Fin 3 → ℝ) 0 < r := by
    rw [dist_pi_lt_iff hr]
    intro j; fin_cases j <;> simp [Real.dist_eq, abs_of_pos hδ, abs_of_pos hε0] <;> linarith
  have h1 := hrL hmem hdist
  rw [hdeq, dist_eq_norm] at h1
  have h2 := norm_sub_norm_le (∫ y, OMA.X.ff δ ε0 y) L
  have h3 : c * N ≤ ‖C3‖ / 4 * ∫ y in Ioi 1, OMA.X.rr δ y := by
    simp only [c]; rw [mul_assoc]; gcongr
  have h4 : c * N = K + ‖L‖ + 1 + c := by
    simp only [N]; field_simp
  have : ‖C3‖ / 4 * (∫ y in Ioi 1, OMA.X.rr δ y) - K ≤ ‖∫ y, OMA.X.ff δ ε0 y‖ := hlow
  linarith
