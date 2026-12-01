import OMAStatements.S_mo_429519

open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GaussianMixture

open OMA.S_mo_429519

noncomputable def A (n : ℕ) : ℝ := (1 + Real.exp (-(n : ℝ)))⁻¹
noncomputable def B (n : ℕ) : ℝ := A n * Real.exp (-(n : ℝ))

lemma A_pos (n : ℕ) : 0 < A n := by unfold A; positivity

lemma B_pos (n : ℕ) : 0 < B n := mul_pos (A_pos n) (Real.exp_pos _)

lemma A_le_one (n : ℕ) : A n ≤ 1 := by
  unfold A
  exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (-(n : ℝ))])

lemma B_le_exp (n : ℕ) : B n ≤ Real.exp (-(n : ℝ)) := by
  simpa [B] using mul_le_mul_of_nonneg_right (A_le_one n) (Real.exp_nonneg (-(n : ℝ)))

noncomputable def mixture (n : ℕ) : Measure ℝ :=
  ENNReal.ofReal (A n) • gaussianReal 0 (n : ℝ≥0) +
    ENNReal.ofReal (B n) • gaussianReal (n : ℝ) (n : ℝ≥0)

lemma mixture_apply (n : ℕ) (E : Set ℝ) :
    mixture n E = ENNReal.ofReal (A n) * gaussianReal 0 (n : ℝ≥0) E +
      ENNReal.ofReal (B n) * gaussianReal (n : ℝ) (n : ℝ≥0) E := by
  simp [mixture, Measure.add_apply, Measure.smul_apply]

instance probability_mixture (n : ℕ) : IsProbabilityMeasure (mixture n) where
  measure_univ := by
    rw [mixture_apply]
    simp only [measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (A_pos n).le (B_pos n).le]
    have h : A n + B n = 1 := by
      unfold B A
      rw [← mul_one_add, inv_mul_cancel₀ (by positivity)]
    rw [h, ENNReal.ofReal_one]

lemma integrable_mix {n : ℕ} {f : ℝ → ℝ}
    (h₀ : Integrable f (gaussianReal 0 (n : ℝ≥0)))
    (h₁ : Integrable f (gaussianReal (n : ℝ) (n : ℝ≥0))) :
    Integrable f (mixture n) :=
  (h₀.smul_measure ENNReal.ofReal_ne_top).add_measure (h₁.smul_measure ENNReal.ofReal_ne_top)

lemma integral_mix {n : ℕ} {f : ℝ → ℝ}
    (h₀ : Integrable f (gaussianReal 0 (n : ℝ≥0)))
    (h₁ : Integrable f (gaussianReal (n : ℝ) (n : ℝ≥0))) :
    (∫ x, f x ∂mixture n) =
      A n * (∫ x, f x ∂gaussianReal 0 (n : ℝ≥0)) +
      B n * (∫ x, f x ∂gaussianReal (n : ℝ) (n : ℝ≥0)) := by
  unfold mixture
  rw [integral_add_measure (h₀.smul_measure ENNReal.ofReal_ne_top)
    (h₁.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure]
  simp only [ENNReal.toReal_ofReal (A_pos n).le, ENNReal.toReal_ofReal (B_pos n).le, smul_eq_mul]

lemma cgf_mix (n : ℕ) (t : ℝ) :
    cgf id (mixture n) t =
      (n : ℝ) * (t^2/2) + Real.log (1 + Real.exp ((n : ℝ) * (t - 1))) -
        Real.log (1 + Real.exp (-(n : ℝ))) := by
  let x := (n : ℝ) * (t^2/2)
  let y := (n : ℝ) * (t-1)
  let z := -(n : ℝ)
  have hmgf : mgf id (mixture n) t = Real.exp x * (1 + Real.exp y) / (1 + Real.exp z) := by
    change (∫ u, Real.exp (t * u) ∂mixture n) = _
    rw [integral_mix (integrable_exp_mul_gaussianReal t) (integrable_exp_mul_gaussianReal t)]
    change A n * mgf id (gaussianReal 0 (n : ℝ≥0)) t +
      B n * mgf id (gaussianReal (n : ℝ) (n : ℝ≥0)) t = _
    rw [mgf_id_gaussianReal, mgf_id_gaussianReal]
    simp only [zero_mul, zero_add, NNReal.coe_natCast]
    have hx : (n : ℝ) * t ^ 2 / 2 = x := by dsimp [x]; ring
    rw [hx]
    change A n * Real.exp x + (A n * Real.exp z) * Real.exp ((n : ℝ) * t + x) = _
    rw [mul_assoc, ← Real.exp_add, show z + ((n : ℝ) * t + x) = x+y by dsimp [x,y,z]; ring,
      Real.exp_add]
    unfold A
    change (1 + Real.exp z)⁻¹ * Real.exp x + (1 + Real.exp z)⁻¹ * (Real.exp x * Real.exp y) = _
    rw [div_eq_mul_inv]
    ring
  rw [cgf, hmgf, Real.log_div (by positivity) (by positivity),
    Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp]

lemma log_exp_bound (x : ℝ) :
    max 0 x ≤ Real.log (1 + Real.exp x) ∧ Real.log (1 + Real.exp x) ≤ max 0 x + Real.log 2 := by
  have h₀ : 1 ≤ Real.exp (max 0 x) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (le_max_left _ _)
  have hx : Real.exp x ≤ Real.exp (max 0 x) := Real.exp_le_exp.mpr (le_max_right _ _)
  have h₁ : Real.exp (max 0 x) ≤ 1 + Real.exp x := by
    rcases le_total x 0 with h | h
    · rw [max_eq_left h, Real.exp_zero]
      linarith [Real.exp_pos x]
    · rw [max_eq_right h]
      linarith
  have h₂ : 1 + Real.exp x ≤ Real.exp (max 0 x) * 2 := by linarith
  constructor
  · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h₁
  · simpa only [Real.log_mul (Real.exp_ne_zero _) (by norm_num : (2 : ℝ) ≠ 0), Real.log_exp]
      using Real.log_le_log (by positivity) h₂

noncomputable def limitCgf (t : ℝ) : ℝ := t^2/2 + max 0 (t-1)

lemma strictly_convex : StrictConvexOn ℝ univ limitCgf := by
  have hsq : StrictConvexOn ℝ univ (fun t : ℝ => t^2/2) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ hxy a b ha hb hab
    simp only [smul_eq_mul]
    have heq : a * (x^2/2) + b * (y^2/2) - (a*x+b*y)^2/2 =
        a*b*(x-y)^2/2 := by
      have he := congrArg (fun z : ℝ => z*(a*x^2+b*y^2)) hab
      nlinarith only [he]
    exact sub_pos.mp (heq.symm ▸ div_pos (mul_pos (mul_pos ha hb)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))) (by norm_num))
  have hmax : ConvexOn ℝ univ (fun t : ℝ => max 0 (t-1)) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul]
    apply max_le
    · exact add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _))
    · have hx := mul_le_mul_of_nonneg_left (le_max_right 0 (x-1)) ha
      have hy := mul_le_mul_of_nonneg_left (le_max_right 0 (y-1)) hb
      linarith only [hx, hy, hab]
  exact hsq.add_convexOn hmax

lemma converge_cgf (t : ℝ) :
    Tendsto (fun n => cgf id (mixture n) t / (n : ℝ)) atTop (𝓝 (limitCgf t)) := by
  have he := tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := limitCgf t)).sub he)
    (by simpa using (tendsto_const_nhds (x := limitCgf t)).add he) ?_ ?_
  all_goals
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h₁ := log_exp_bound ((n : ℝ) * (t-1))
    have h₂ := log_exp_bound (-(n : ℝ))
    rw [max_eq_left (neg_nonpos.mpr (Nat.cast_nonneg n) : -(n : ℝ) ≤ 0), zero_add] at h₂
    have hmax : max 0 ((n : ℝ) * (t-1)) = (n : ℝ) * max 0 (t-1) := by
      symm
      simpa only [mul_zero] using mul_max_of_nonneg (a := (n : ℝ)) 0 (t-1) hn'.le
    rw [hmax] at h₁
    rw [cgf_mix]
    dsimp [limitCgf]
    first
    | apply (le_div_iff₀ hn').2
      rw [sub_mul, div_mul_cancel₀ _ hn'.ne']
      nlinarith only [h₁.1, h₂.2]
    | apply (div_le_iff₀ hn').2
      rw [add_mul, div_mul_cancel₀ _ hn'.ne']
      nlinarith only [h₁.2, h₂.1]

lemma converge_mean : Tendsto (fun n => (∫ x, x ∂mixture n) / (n : ℝ)) atTop (𝓝 0) := by
  have hExp : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr tendsto_natCast_atTop_atTop)
  have hB : Tendsto B atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hExp
      (fun n => (B_pos n).le) B_le_exp
  refine hB.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hI : (∫ x, x ∂mixture n) =
      A n * (∫ x, x ∂gaussianReal 0 (n : ℝ≥0)) +
      B n * (∫ x, x ∂gaussianReal (n : ℝ) (n : ℝ≥0)) :=
    integral_mix (n := n) (f := id)
      ((memLp_id_gaussianReal 1).integrable (by simp))
      ((memLp_id_gaussianReal 1).integrable (by simp))
  rw [hI, integral_id_gaussianReal, integral_id_gaussianReal,
    mul_zero, zero_add, mul_div_cancel_right₀ _ (by exact_mod_cast hn.ne')]

lemma rate {a : ℝ} (ha : 1 ≤ a) (hb : a ≤ 2) :
    legendre limitCgf a = ((a - 1 / 2 : ℝ) : EReal) := by
  unfold legendre
  refine le_antisymm (iSup_le fun t => ?_) ?_
  · apply EReal.coe_le_coe_iff.mpr
    unfold limitCgf
    rcases le_total t 1 with h | h
    · rw [max_eq_left (by linarith : t-1 ≤ 0)]
      nlinarith only [mul_nonneg (by linarith : 0 ≤ 1-t) (by linarith : 0 ≤ a-(1+t)/2)]
    · rw [max_eq_right (by linarith : 0 ≤ t-1)]
      nlinarith only [mul_nonneg (by linarith : 0 ≤ t-1) (by linarith : 0 ≤ (t+1)/2+1-a)]
  · simpa [limitCgf] using le_iSup (fun t : ℝ => ((t*a-limitCgf t : ℝ) : EReal)) 1

lemma gaussian_tail (n : ℕ) (m a t : ℝ) (ht : 0 ≤ t) :
    gaussianReal m (n : ℝ≥0) (Ici ((n : ℝ)*a)) ≤
      ENNReal.ofReal (Real.exp (-t*((n : ℝ)*a) + (m*t+(n : ℝ)*t^2/2))) := by
  have h := measure_ge_le_exp_cgf (X := id) ((n : ℝ)*a) ht (integrable_exp_mul_gaussianReal t
    (μ := m) (v := (n : ℝ≥0)))
  rw [cgf_gaussianReal (μ := m) (v := (n : ℝ≥0)) (X := id) (by simp)] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal m (n : ℝ≥0)) (Ici ((n : ℝ)*a)))]
  apply ENNReal.ofReal_le_ofReal
  simpa [measureReal_def, Set.Ici] using h

lemma mixture_tail (n : ℕ) :
    mixture n (Ici ((n : ℝ)*(3/2))) ≤ ENNReal.ofReal (2 * Real.exp (-(9/8)*(n : ℝ))) := by
  have h₀ := gaussian_tail n 0 (3/2) (3/2) (by norm_num)
  have h₁ := gaussian_tail n (n : ℝ) (3/2) (1/2) (by norm_num)
  rw [show -(3/2:ℝ)*(n*(3/2)) + (0*(3/2) + n*(3/2)^2/2) = -(9/8)*n by ring] at h₀
  rw [show -(1/2:ℝ)*(n*(3/2)) + (n*(1/2) + n*(1/2)^2/2) = -(1/8)*n by ring] at h₁
  rw [mixture_apply]
  calc
    _ ≤ ENNReal.ofReal 1 * ENNReal.ofReal (Real.exp (-(9/8)*(n : ℝ))) +
        ENNReal.ofReal (Real.exp (-(n : ℝ))) * ENNReal.ofReal (Real.exp (-(1/8)*(n : ℝ))) :=
      add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal (A_le_one n)) h₀)
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (B_le_exp n)) h₁)
    _ = _ := by
      rw [ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
        show -(n : ℝ) + -(1/8)*(n : ℝ) = -(9/8)*(n : ℝ) by ring,
        ← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
      congr 1
      ring

lemma mul_coe_bound {x : EReal} {y r : ℝ} (hr : 0 < r) (hx : x ≤ (y : EReal)) :
    (r : EReal)*x ≤ ((r*y : ℝ) : EReal) := by
  cases x with
  | bot => rw [EReal.coe_mul_bot_of_pos hr]; exact bot_le
  | top => simp at hx
  | coe x =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
    exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hx) hr.le

lemma scaledLog_upper (n : ℕ) (hn : 0 < n) (p : ℝ≥0∞)
    (hp : p ≤ ENNReal.ofReal (2 * Real.exp (-(9/8)*(n : ℝ)))) :
    scaledLog n p ≤ ((Real.log 2 / (n : ℝ) - 9/8 : ℝ) : EReal) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog := ENNReal.log_le_log hp
  rw [ENNReal.log_ofReal_of_pos (by positivity), Real.log_mul (by norm_num) (Real.exp_ne_zero _),
    Real.log_exp] at hlog
  have hh := mul_coe_bound (one_div_pos.mpr hn') hlog
  unfold scaledLog
  convert hh using 1
  congr 1
  field_simp; ring

lemma converge_upper :
    Tendsto (fun n : ℕ => ((Real.log 2 / (n : ℝ) - 9/8 : ℝ) : EReal))
      atTop (𝓝 (((-(9/8) : ℝ)) : EReal)) := by
  apply continuous_coe_real_ereal.continuousAt.tendsto.comp
  simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).sub
    (tendsto_const_nhds (x := (9/8 : ℝ)))

lemma no_LDP : ¬ hasLDP mixture limitCgf := by
  intro h
  let G := Ioi (3/2 : ℝ)
  let x : G := ⟨25/16, by norm_num [G]⟩
  have hi : (⨅ a : G, legendre limitCgf a) ≤ ((17/16 : ℝ) : EReal) := by
    refine (iInf_le (fun a : G => legendre limitCgf a) x).trans_eq ?_
    change legendre limitCgf (25/16) = _
    rw [rate (by norm_num) (by norm_num)]
    norm_num
  have hlu := h.2 G isOpen_Ioi
  have hU : ∀ᶠ n : ℕ in atTop, ((Real.log 2 / (n : ℝ) - 9/8 : ℝ) : EReal) ≤
      (((-(35/32) : ℝ)) : EReal) := by
    have hlt : (((-(9/8) : ℝ)) : EReal) < (((-(35/32) : ℝ)) : EReal) := by
      exact_mod_cast (by norm_num : -(9/8 : ℝ) < -(35/32 : ℝ))
    have h := (tendsto_order.1 converge_upper).2 _ hlt
    exact h.mono fun _ hn => le_of_lt hn
  have hb : ∀ᶠ n : ℕ in atTop, scaledLog n (mixture n ((fun x : ℝ => x / (n : ℝ)) ⁻¹' G)) ≤
      (((-(35/32) : ℝ)) : EReal) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hU] with n hn hnU
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hsub : (fun x : ℝ => x / (n : ℝ)) ⁻¹' G ⊆ Ici ((n : ℝ) * (3/2)) := by
      intro w hw
      change 3/2 < w / (n : ℝ) at hw
      exact le_of_lt (by simpa only [mul_comm] using (lt_div_iff₀ hn').mp hw)
    exact (scaledLog_upper n hn _ ((measure_mono hsub).trans (mixture_tail n))).trans hnU
  have hle := liminf_le_of_frequently_le' hb.frequently
  have hd : -(((17/16 : ℝ)) : EReal) ≤ (((-(35/32) : ℝ)) : EReal) :=
    (EReal.neg_le_neg_iff.mpr hi).trans (hlu.trans hle)
  have hd' : -(17/16 : ℝ) ≤ -(35/32 : ℝ) := by exact_mod_cast hd
  norm_num at hd'

end GaussianMixture

open OMA.S_mo_429519 GaussianMixture in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429519.main) := by
  intro h
  obtain ⟨_, m, hm, htail⟩ := h mixture (fun n _ => inferInstance)
    (fun n t _ => integrable_mix (integrable_exp_mul_gaussianReal t) (integrable_exp_mul_gaussianReal t))
    limitCgf converge_cgf strictly_convex
  have hm0 : m = 0 := tendsto_nhds_unique hm converge_mean
  have ht := htail (3/2) (by rw [hm0]; norm_num)
  have hRate : legendre limitCgf (3/2) = (1 : ℝ) := by
    rw [rate (by norm_num) (by norm_num)]
    norm_num
  rw [hRate, ← EReal.coe_neg] at ht
  have hle : ∀ᶠ n : ℕ in atTop,
      scaledLog n (mixture n (Ici ((n : ℝ)*(3/2)))) ≤ ((Real.log 2 / (n : ℝ) - 9/8 : ℝ) : EReal) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact scaledLog_upper n hn _ (mixture_tail n)
  have hcontr := le_of_tendsto_of_tendsto ht converge_upper hle
  have hb : (-1 : ℝ) ≤ -(9/8 : ℝ) := by exact_mod_cast hcontr
  norm_num at hb
