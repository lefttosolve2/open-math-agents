import OMAStatements.S_mo_378388
open MeasureTheory OMA.S_mo_378388

private lemma wp (δ x : ℝ) : 0 < w δ x := by unfold w; positivity

private lemma wm {δ : ℝ} (hd : 0 < δ) {x y : ℝ} (h : x^2 ≤ y^2) :
    w δ x ≤ w δ y :=
  Real.rpow_le_rpow (by positivity) (by linarith) hd.le

private lemma wc (δ : ℝ) : Continuous (w δ) := by
  unfold w
  exact (by fun_prop : Continuous (fun x : ℝ => 1 + x^2)).rpow_const
    (fun x => Or.inl (by positivity))

private lemma wi (δ a b : ℝ) :
    IntervalIntegrable (fun x => 1 / w δ x) volume a b :=
  (continuous_const.div (wc δ) (fun x => (wp δ x).ne')).intervalIntegrable _ _

private lemma mass {δ a b : ℝ} (hd : 0 < δ) (hab : a ≤ b) :
    (1 - 2*δ) * (∫ x in a..b, 1 / w δ x) ≤ b / w δ b - a / w δ a := by
  let F := fun x : ℝ => x / w δ x
  let G := fun x : ℝ => (1 - 2*δ + 2*δ/(1+x^2)) / w δ x
  have der (x : ℝ) : HasDerivAt F (G x) x := by
    have hp : 0 < 1 + x^2 := by positivity
    have h := (((hasDerivAt_id' x).pow 2).const_add 1).rpow_const
      (p := δ) (Or.inl hp.ne')
    have h' := (hasDerivAt_id' x).div h (wp δ x).ne'
    convert h' using 1 <;> try rfl
    unfold G w
    norm_num [Pi.pow_apply, Real.rpow_sub_one hp.ne']
    field_simp
    ring
  have cont : Continuous G := by
    have h' : Continuous (fun x : ℝ => 1 - 2*δ + 2*δ/(1+x^2)) := by fun_prop (disch := first | positivity | (intro x; positivity))
    exact h'.div (wc δ) (fun x => (wp δ x).ne')
  have hint := cont.intervalIntegrable a b (μ := volume)
  change _ ≤ F b - F a
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := G) (fun x _ => der x) hint,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab ((wi δ a b).const_mul _) hint
  intro x _
  unfold G
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (wp δ x).le

private lemma upper (δ : ℝ) (hd : 0 < δ) (hs : δ < 1/2) (a b : ℝ) (hab : a < b) :
    test δ a b ≤ 2/(1-2*δ) * (b-a)^2 := by
  let R := max (-a) b
  have ha : -a ≤ R := le_max_left _ _
  have hb : b ≤ R := le_max_right _ _
  have hr : 0 < R := by linarith
  have hc : 0 < 1 - 2*δ := by linarith
  have hR := wp δ R
  have hsup (x : ℝ) (hx : x ∈ Set.Icc a b) : w δ x ≤ w δ R :=
    wm hd (by nlinarith [mul_nonneg (show 0 ≤ R-x by linarith [hx.2]) (show 0 ≤ R+x by linarith [hx.1])])
  have hW := intervalIntegral.integral_mono_on hab.le
    ((wc δ).intervalIntegrable a b (μ := volume))
    (intervalIntegrable_const (c := w δ R)) hsup
  rw [intervalIntegral.integral_const,smul_eq_mul] at hW
  have hJ := intervalIntegral.integral_nonneg (μ := volume) hab.le
    (f := fun x => 1 / w δ x) (fun x _ => one_div_nonneg.mpr (wp δ x).le)
  have hmass : (1-2*δ) * (∫ x in a..b, 1 / w δ x) ≤ (2*(b-a)) / w δ R := by
    by_cases h : 0 ≤ a
    · have he : R = b := max_eq_right (by linarith)
      have hv := div_le_div_of_nonneg_left h (wp δ a) (hsup a ⟨le_rfl,hab.le⟩)
      refine (mass hd hab.le).trans ?_
      rw [he] at hv ⊢
      have hl := div_nonneg (sub_nonneg.mpr hab.le) (wp δ b).le
      rw [mul_div_assoc,sub_div]
      rw [sub_div] at hl
      linarith
    by_cases g : b ≤ 0
    · have he : R = -a := max_eq_left (by linarith)
      have hv := div_le_div_of_nonneg_left (neg_nonneg.mpr g) (wp δ b)
        (hsup b ⟨hab.le,le_rfl⟩)
      have he' : w δ R = w δ a := by rw [he]; simp [w]
      refine (mass hd hab.le).trans ?_
      rw [he',neg_div,neg_div] at hv
      rw [he',mul_div_assoc,sub_div]
      have hl := div_nonneg (sub_nonneg.mpr hab.le) (wp δ a).le
      rw [sub_div] at hl
      linarith
    have hlen : R ≤ b-a := max_le (by linarith) (by linarith)
    have hsub := intervalIntegral.integral_mono_interval
      (show -R ≤ a by linarith) hab.le hb
      (ae_of_all _ (fun x => one_div_nonneg.mpr (wp δ x).le)) (wi δ (-R) R)
    refine (mul_le_mul_of_nonneg_left hsub hc.le).trans
      ((mass hd (by linarith : -R ≤ R)).trans ?_)
    rw [show w δ (-R) = w δ R by simp [w],← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hR.le
  have ht := (le_div_iff₀ hR).mp hmass
  unfold test
  refine (mul_le_mul_of_nonneg_right hW hJ).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  convert mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hab.le) using 1 <;> ring



private lemma lower (δ : ℝ) (hd : 1/2 ≤ δ) (R : ℝ) (hR : 1 < R) :
    (R^2 / 2) * Real.log R ≤ test δ 1 (2*R) ∧
    Real.log R ≤ ∫ x in (1:ℝ)..R, w δ x / x^2 := by
  have hr : 0 < R := by linarith
  have hδ : 0 < δ := by linarith
  have h1 : IntervalIntegrable (fun x : ℝ => 1/x) volume 1 R := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hR.le]
    exact continuousOn_const.div continuousOn_id (fun x hx => by
      change x ≠ 0
      linarith [hx.1])
  have hlog : (∫ x in (1:ℝ)..R, 1/x) = Real.log R := by
    rw [integral_one_div_of_pos (by norm_num) hr,div_one]
  have hW := wp δ R
  constructor
  · have hratio (x : ℝ) (hx : x ∈ Set.Icc 1 R) :
        R/2 * (1/x) ≤ w δ R * (1 / w δ x) := by
      have hx' : 0 < x := by linarith [hx.1]
      have hp : 1 ≤ (1 + R^2)/(1 + x^2) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [hx.2]
      rw [← mul_div_assoc,← mul_div_assoc,mul_one,mul_one]
      unfold w
      rw [← Real.div_rpow (by positivity) (by positivity)]
      refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hp hd)
      rw [← Real.sqrt_eq_rpow]
      apply Real.le_sqrt_of_sq_le
      rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (sq_nonneg R) (show 0 ≤ x^2-1 by nlinarith [hx.1])]
    have hJ := intervalIntegral.integral_mono_on hR.le (h1.const_mul (R/2))
      ((wi δ 1 R).const_mul (w δ R)) hratio
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      hlog] at hJ
    have hsub := intervalIntegral.integral_mono_interval (le_refl 1) hR.le
      (show R ≤ 2*R by linarith) (ae_of_all _ (fun x => one_div_nonneg.mpr
        (wp δ x).le)) (wi δ 1 (2*R))
    have hW0 := intervalIntegral.integral_mono_on (show R ≤ 2*R by linarith)
      (intervalIntegrable_const (c := w δ R))
      ((wc δ).intervalIntegrable R (2*R) (μ := volume))
      (fun x hx => wm hδ (by nlinarith [hx.1]))
    rw [intervalIntegral.integral_const,smul_eq_mul,show 2*R-R=R by ring] at hW0
    have hW1 := hW0.trans (intervalIntegral.integral_mono_interval hR.le
      (by linarith) le_rfl (ae_of_all _ (fun x => (wp δ x).le))
      ((wc δ).intervalIntegrable 1 (2*R)))
    have hJ0 := intervalIntegral.integral_nonneg (μ := volume)
      (show 1 ≤ 2*R by linarith) (f := fun x => 1/w δ x)
      (fun x _ => one_div_nonneg.mpr (wp δ x).le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hW1 hJ0)
    convert mul_le_mul_of_nonneg_left
      (hJ.trans (mul_le_mul_of_nonneg_left hsub hW.le)) hr.le using 1 <;> ring
  rw [← hlog]
  apply intervalIntegral.integral_mono_on hR.le h1
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hR.le]
    exact (wc δ).continuousOn.div (by fun_prop) (fun x hx => by
      have : 0 < x := by linarith [hx.1]
      positivity)
  intro x hx
  have hx' : 0 < x := by linarith [hx.1]
  have he : x ≤ w δ x := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ 1 + x^2 by nlinarith) hd)
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith)
  rw [div_le_div_iff₀ hx' (by positivity)]
  nlinarith


theorem OMA.solution : type_of% @OMA.S_mo_378388.main := by
  intro δ hd
  refine ⟨⟨?_,fun h => ⟨2 / (1 - 2*δ),div_nonneg (by norm_num)
    (by linarith),upper δ hd h⟩⟩,upper δ hd,lower δ⟩
  rintro ⟨C,hC,h⟩
  by_contra! hδ
  let R := Real.exp (8*C + 2)
  have hr : 1 < R := Real.one_lt_exp_iff.mpr (by linarith)
  have he : Real.log R = 8*C + 2 := Real.log_exp _
  have ht := (lower δ hδ R hr).1.trans (h 1 (2*R) (by linarith))
  rw [he] at ht
  have hup := mul_le_mul_of_nonneg_left (show (2*R-1)^2 ≤ 4*R^2 by nlinarith) hC
  nlinarith [ht.trans hup, sq_pos_of_pos (show 0 < R by linarith)]

