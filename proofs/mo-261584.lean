import OMAStatements.S_mo_261584
import Mathlib

open MeasureTheory Filter Topology

namespace OMA.LCLT

noncomputable section

variable {ι : Type*} [Fintype ι] {k : ℕ}

def box (k : ℕ) : Set (Fin k → ℝ) := Set.univ.pi (fun _ => Set.Icc (-Real.pi) Real.pi)

def th (X : ι → Fin k → ℤ) (t : Fin k → ℝ) (y : ι) : ℝ := ∑ j, t j * (X y j : ℝ)

lemma fourier1 (m : ℤ) :
    ∫ x in Set.Icc (-Real.pi) Real.pi, Complex.exp (((x * m : ℝ) : ℂ) * Complex.I)
      = if m = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp [Real.volume_real_Icc]
    rw [max_eq_left (by linarith [Real.pi_pos])]; push_cast; ring
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hc : ((m:ℂ) * Complex.I) ≠ 0 := mul_ne_zero (by exact_mod_cast hm) Complex.I_ne_zero
    have : (fun x : ℝ => Complex.exp (((x * m : ℝ) : ℂ) * Complex.I))
        = fun x : ℝ => Complex.exp (((m:ℂ) * Complex.I) * x) := by
      funext x; push_cast; ring_nf
    rw [this, integral_exp_mul_complex hc]
    have h2 : Complex.exp ((m:ℂ) * Complex.I * ((Real.pi:ℝ):ℂ))
        = Complex.exp ((m:ℂ) * Complex.I * ((-Real.pi:ℝ):ℂ)) := by
      have := Complex.exp_int_mul_two_pi_mul_I m
      rw [show ((m:ℂ) * Complex.I * ((Real.pi:ℝ):ℂ))
          = ((m:ℂ) * Complex.I * ((-Real.pi:ℝ):ℂ)) + m * (2 * Real.pi * Complex.I) by
            push_cast; ring, Complex.exp_add, this, mul_one]
    rw [h2, sub_self, zero_div]

lemma fourierK (m : Fin k → ℤ) :
    ∫ t in box k, Complex.exp (((∑ j, t j * (m j : ℝ) : ℝ) : ℂ) * Complex.I)
      = if m = 0 then ((2 * Real.pi : ℝ) : ℂ) ^ k else 0 := by
  have h1 : ∀ t : Fin k → ℝ, Complex.exp (((∑ j, t j * (m j : ℝ) : ℝ) : ℂ) * Complex.I)
      = ∏ j, Complex.exp (((t j * (m j : ℝ) : ℝ) : ℂ) * Complex.I) := by
    intro t; rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.sum_mul]
  simp_rw [h1]
  rw [box, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (f := fun j x => Complex.exp (((x * (m j : ℝ) : ℝ) : ℂ) * Complex.I))]
  simp_rw [fourier1]
  split_ifs with hm
  · subst hm; simp
  · obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
      by_contra h; push Not at h; exact hm (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

omit [Fintype ι] in
lemma th_cont (X : ι → Fin k → ℤ) (y : ι) : Continuous (fun t => th X t y) := by
  unfold th; fun_prop

lemma box_compact : IsCompact (box k) := isCompact_univ_pi (fun _ => isCompact_Icc)

lemma box_meas : MeasurableSet (box k) := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)

lemma count_eq (X : ι → Fin k → ℤ) (n : ℕ) :
    (((2 * Real.pi : ℝ) : ℂ) ^ k) *
      (((Finset.univ.filter (fun x : Fin n → ι => ∑ i, X (x i) = 0)).card : ℕ) : ℂ)
     = ∫ t in box k, (∑ y, Complex.exp (((th X t y : ℝ) : ℂ) * Complex.I)) ^ n := by
  classical
  have key : ∀ x : Fin n → ι, (if ∑ i, X (x i) = 0 then ((2 * Real.pi : ℝ) : ℂ) ^ k else 0)
      = ∫ t in box k, ∏ i, Complex.exp (((th X t (x i) : ℝ) : ℂ) * Complex.I) := by
    intro x
    rw [← fourierK]
    congr 1; funext t
    rw [← Complex.exp_sum]; congr 1
    rw [← Finset.sum_mul]; congr 1
    simp only [th, Finset.sum_apply, Int.cast_sum]; push_cast
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  calc _ = ∑ x : Fin n → ι, ∫ t in box k, ∏ i, Complex.exp (((th X t (x i) : ℝ) : ℂ) * Complex.I) :=
        Finset.sum_congr rfl (fun x _ => by rw [← key x]; split_ifs <;> simp)
    _ = _ := by
      rw [← integral_finsetSum]
      · congr 1; funext t; rw [Fintype.sum_pow]
      · intro x _
        apply ContinuousOn.integrableOn_compact box_compact
        apply Continuous.continuousOn
        exact continuous_finsetProd _ (fun i _ => Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (th_cont X _)).mul continuous_const))

lemma sum_sin_zero (X : ι → Fin k → ℤ) (σ : ι ≃ ι) (hσ : ∀ y, X (σ y) = -X y) (t : Fin k → ℝ) :
    ∑ y, Real.sin (th X t y) = 0 := by
  have h1 : ∀ y, th X t (σ y) = - th X t y := by
    intro y; simp [th, hσ, Finset.sum_neg_distrib]
  have h2 := Equiv.sum_comp σ (fun y => Real.sin (th X t y))
  simp only [h1, Real.sin_neg, Finset.sum_neg_distrib] at h2
  linarith

lemma count_real (X : ι → Fin k → ℤ) (σ : ι ≃ ι) (hσ : ∀ y, X (σ y) = -X y) (n : ℕ) :
    (2 * Real.pi) ^ k *
      ((Finset.univ.filter (fun x : Fin n → ι => ∑ i, X (x i) = 0)).card : ℝ)
     = ∫ t in box k, (∑ y, Real.cos (th X t y)) ^ n := by
  have h := count_eq X n
  have h2 : ∀ t, (∑ y, Complex.exp (((th X t y : ℝ) : ℂ) * Complex.I)) ^ n
      = (((∑ y, Real.cos (th X t y)) ^ n : ℝ) : ℂ) := by
    intro t
    have hs := sum_sin_zero X σ hσ t
    simp_rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have hs' : ∑ i, ((Real.sin (th X t i) : ℝ) : ℂ) = 0 := by exact_mod_cast hs
    rw [hs', zero_mul, add_zero]; push_cast; rfl
  simp_rw [h2, integral_complex_ofReal] at h
  exact_mod_cast h

def S (X : ι → Fin k → ℤ) (t : Fin k → ℝ) : ℝ := ∑ y, Real.cos (th X t y)

lemma T_le (t : Fin k → ℝ) (ht : t ∈ box k) : ∑ j, t j ^ 2 ≤ k * Real.pi ^ 2 := by
  have : ∀ j, t j ^ 2 ≤ Real.pi ^ 2 := by
    intro j
    have h := ht j (Set.mem_univ _)
    simp only [Set.mem_Icc] at h
    nlinarith [Real.pi_pos]
  calc ∑ j, t j ^ 2 ≤ ∑ _j : Fin k, Real.pi ^ 2 := Finset.sum_le_sum (fun j _ => this j)
    _ = k * Real.pi ^ 2 := by simp

lemma S_lower (X : ι → Fin k → ℤ) (y0 : ι) (hy0 : X y0 = 0) (t : Fin k → ℝ) :
    2 - (Fintype.card ι : ℝ) ≤ S X t := by
  have h1 : 1 + Real.cos (th X t y0) ≤ ∑ y, (1 + Real.cos (th X t y)) :=
    Finset.single_le_sum (f := fun y => 1 + Real.cos (th X t y))
      (fun y _ => by linarith [Real.neg_one_le_cos (th X t y)]) (Finset.mem_univ y0)
  have h2 : th X t y0 = 0 := by simp [th, hy0]
  rw [h2, Real.cos_zero, Finset.sum_add_distrib] at h1
  simp at h1
  unfold S; linarith

lemma S_upper (X : ι → Fin k → ℤ) (e : Fin k → ι) (he : ∀ j, X (e j) = Pi.single j 1)
    (t : Fin k → ℝ) (ht : t ∈ box k) :
    2 / Real.pi ^ 2 * ∑ j, t j ^ 2 ≤ (Fintype.card ι : ℝ) - S X t := by
  classical
  have hinj : Function.Injective e := by
    intro j j' h
    by_contra hne
    have := congrFun (he j) j
    rw [h, he j'] at this
    simp [Ne.symm hne] at this
  have hth : ∀ j, th X t (e j) = t j := by
    intro j; simp [th, he j, Pi.single_apply]
  have hsub : ∑ y ∈ Finset.univ.map ⟨e, hinj⟩, (1 - Real.cos (th X t y))
      ≤ ∑ y, (1 - Real.cos (th X t y)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun y _ _ => by linarith [Real.cos_le_one (th X t y)])
  rw [Finset.sum_map] at hsub
  simp only [Function.Embedding.coeFn_mk, hth] at hsub
  have hj : ∀ j, 2 / Real.pi ^ 2 * t j ^ 2 ≤ 1 - Real.cos (t j) := by
    intro j
    have h := ht j (Set.mem_univ _)
    simp only [Set.mem_Icc] at h
    have := Real.cos_le_one_sub_mul_cos_sq (x := t j) (abs_le.2 h)
    linarith
  have h3 : ∑ j, 2 / Real.pi ^ 2 * t j ^ 2 ≤ ∑ j, (1 - Real.cos (t j)) :=
    Finset.sum_le_sum (fun j _ => hj j)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at h3
  rw [Finset.sum_sub_distrib] at hsub
  simp at h3
  simp at hsub
  unfold S; linarith

lemma S_abs (X : ι → Fin k → ℤ) (y0 : ι) (hy0 : X y0 = 0) (e : Fin k → ι)
    (he : ∀ j, X (e j) = Pi.single j 1) (t : Fin k → ℝ) (ht : t ∈ box k) :
    |S X t| ≤ (Fintype.card ι : ℝ) - 2 / (Real.pi ^ 2 * (k + 1)) * ∑ j, t j ^ 2 := by
  have h1 := S_lower X y0 hy0 t
  have h2 := S_upper X e he t ht
  have h3 := T_le t ht
  have hT : 0 ≤ ∑ j, t j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hpi : 0 < Real.pi ^ 2 := by positivity
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have ha : 2 / (Real.pi ^ 2 * (k + 1)) * ∑ j, t j ^ 2 ≤ 2 / Real.pi ^ 2 * ∑ j, t j ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ hT
    apply div_le_div_of_nonneg_left (by norm_num) hpi
    nlinarith
  have hb : 2 / (Real.pi ^ 2 * (k + 1)) * ∑ j, t j ^ 2 ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  rw [abs_le]; constructor <;> linarith

lemma cos_lim (a : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ) * (Real.cos ((Real.sqrt n)⁻¹ * a) - 1)) atTop (𝓝 (-(a^2)/2)) := by
  have hD : Tendsto (fun n : ℕ => (n:ℝ) * (Real.cos ((Real.sqrt n)⁻¹ * a) - 1) - (-(a^2)/2))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n : ℕ => a^4 * (5/96) / (n:ℝ))
    · filter_upwards [eventually_ge_atTop (Nat.ceil (a^2) + 1)] with n hn
      have hn' : (a^2 + 1 : ℝ) ≤ n := by
        have := Nat.le_ceil (a^2)
        have : ((Nat.ceil (a^2) + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
        push_cast at this; linarith
      have npos : (0:ℝ) < n := by nlinarith [sq_nonneg a]
      set x := (Real.sqrt n)⁻¹ * a with hxdef
      have hx2 : x^2 = a^2 / n := by
        rw [hxdef, mul_pow, inv_pow, Real.sq_sqrt npos.le]; ring
      have hx1 : |x| ≤ 1 := by
        have : x^2 ≤ 1 := by rw [hx2, div_le_one npos]; linarith
        nlinarith [abs_nonneg x, sq_abs x]
      have hb := Real.cos_bound hx1
      have heq : (n:ℝ) * (Real.cos x - 1) - (-(a^2)/2) = n * (Real.cos x - (1 - x^2/2)) := by
        rw [hx2]; field_simp; ring
      rw [Real.norm_eq_abs, heq, abs_mul, abs_of_pos npos]
      have h4 : |x|^4 = (a^2/n)^2 := by
        rw [show |x|^4 = (|x|^2)^2 by ring, sq_abs, hx2]
      calc (n:ℝ) * |Real.cos x - (1 - x^2/2)| ≤ n * (|x|^4 * (5/96)) :=
            mul_le_mul_of_nonneg_left hb npos.le
        _ = a^4*(5/96)/n := by rw [h4]; field_simp
    · exact tendsto_const_div_atTop_nhds_zero_nat _
  have := hD.add_const (-(a^2)/2)
  simpa using this

omit [Fintype ι] in
lemma th_smul (X : ι → Fin k → ℤ) (r : ℝ) (s : Fin k → ℝ) (y : ι) :
    th X (r • s) y = r * th X s y := by
  simp [th, Finset.mul_sum, mul_assoc]

lemma sum_th_sq (X : ι → Fin k → ℤ) (q : Fin k → ℝ)
    (hcov : ∀ j l, ∑ y, (X y j : ℝ) * X y l = (Fintype.card ι : ℝ) * if j = l then q j else 0)
    (s : Fin k → ℝ) :
    ∑ y, th X s y ^ 2 = (Fintype.card ι : ℝ) * ∑ j, q j * s j ^ 2 := by
  have h1 : ∀ y, th X s y ^ 2 = ∑ j, ∑ l, s j * s l * ((X y j : ℝ) * X y l) := by
    intro y
    simp only [th, sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro l _; ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset ι)), ← Finset.mul_sum, hcov]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  simp [mul_ite]
  ring

lemma psi_lim (X : ι → Fin k → ℤ) (q : Fin k → ℝ)
    (hcov : ∀ j l, ∑ y, (X y j : ℝ) * X y l = (Fintype.card ι : ℝ) * if j = l then q j else 0)
    (hN : (0:ℝ) < Fintype.card ι) (s : Fin k → ℝ) :
    Tendsto (fun n : ℕ => (S X ((Real.sqrt n)⁻¹ • s) / (Fintype.card ι : ℝ)) ^ n) atTop
      (𝓝 (Real.exp (-(∑ j, q j * s j ^ 2) / 2))) := by
  set N := (Fintype.card ι : ℝ) with hNdef
  have hg : Tendsto (fun n : ℕ => (n:ℝ) * (S X ((Real.sqrt n)⁻¹ • s) / N - 1)) atTop
      (𝓝 (-(∑ j, q j * s j ^ 2) / 2)) := by
    have heq : ∀ n : ℕ, (n:ℝ) * (S X ((Real.sqrt n)⁻¹ • s) / N - 1)
        = (∑ y, (n:ℝ) * (Real.cos ((Real.sqrt n)⁻¹ * th X s y) - 1)) / N := by
      intro n
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      simp only [S, th_smul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [hNdef, div_sub_one (by rw [← hNdef]; exact hN.ne'), mul_div_assoc]
    simp_rw [heq]
    have hlim := tendsto_finsetSum (Finset.univ : Finset ι)
      (fun y _ => cos_lim (th X s y))
    have hval : (∑ y, -(th X s y ^ 2) / 2) / N = -(∑ j, q j * s j ^ 2) / 2 := by
      have hC : N ≠ 0 := hN.ne'
      rw [← Finset.sum_div, Finset.sum_neg_distrib, sum_th_sq X q hcov s, ← hNdef]
      field_simp
    rw [← hval]
    exact hlim.div_const N
  have := Real.tendsto_one_add_pow_exp_of_tendsto hg
  simpa using this

theorem lclt (X : ι → Fin k → ℤ) (σ : ι ≃ ι) (hσ : ∀ y, X (σ y) = -X y)
    (y0 : ι) (hy0 : X y0 = 0) (e : Fin k → ι) (he : ∀ j, X (e j) = Pi.single j 1)
    (q : Fin k → ℝ) (_hq : ∀ j, 0 < q j)
    (hcov : ∀ j l, ∑ y, (X y j : ℝ) * X y l = (Fintype.card ι : ℝ) * if j = l then q j else 0) :
    Tendsto (fun n : ℕ => Real.sqrt n ^ k *
      (((Finset.univ.filter (fun x : Fin n → ι => ∑ i, X (x i) = 0)).card : ℝ) /
        (Fintype.card ι : ℝ) ^ n)) atTop
      (𝓝 ((∏ j, Real.sqrt (Real.pi / (q j / 2))) / (2 * Real.pi) ^ k)) := by
  set N := (Fintype.card ι : ℝ) with hNdef
  have hN : 0 < N := by
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨y0⟩
    rw [hNdef]; exact_mod_cast this
  set a := 2 / (Real.pi ^ 2 * (k + 1)) with hadef
  have ha : 0 < a := by positivity
  set c := a / N with hcdef
  have hc : 0 < c := by positivity
  set F : ℕ → (Fin k → ℝ) → ℝ := fun n s =>
    (box k).indicator (fun t => (S X t / N) ^ n) ((Real.sqrt n)⁻¹ • s) with hFdef
  set f : (Fin k → ℝ) → ℝ := fun s => ∏ j, Real.exp (-(q j / 2) * s j ^ 2) with hfdef
  set bound : (Fin k → ℝ) → ℝ := fun s => ∏ j, Real.exp (-c * s j ^ 2) with hbdef
  have hcont : ∀ n : ℕ, Continuous (fun t => (S X t / N) ^ n) := by
    intro n
    exact ((continuous_finsetSum _ (fun y _ => Real.continuous_cos.comp (th_cont X y))).div_const
      _).pow n
  have hint : ∫ s, f s = ∏ j, Real.sqrt (Real.pi / (q j / 2)) := by
    rw [hfdef, integral_fintype_prod_volume_eq_prod (f := fun j x => Real.exp (-(q j / 2) * x ^ 2))]
    simp only [integral_gaussian]
  have heq : ∀ n : ℕ, Real.sqrt n ^ k *
      (((Finset.univ.filter (fun x : Fin n → ι => ∑ i, X (x i) = 0)).card : ℝ) / N ^ n)
      = (∫ s, F n s) / (2 * Real.pi) ^ k := by
    intro n
    have h1 : ∫ s, F n s = |Real.sqrt n ^ k| * ∫ t in box k, (S X t / N) ^ n := by
      rw [hFdef]
      have := Measure.integral_comp_inv_smul (μ := (volume : Measure (Fin k → ℝ)))
        ((box k).indicator (fun t => (S X t / N) ^ n)) (Real.sqrt n)
      rw [this, Module.finrank_fin_fun, integral_indicator box_meas, smul_eq_mul]
    have h2 := count_real X σ hσ n
    have h3 : ∫ t in box k, (S X t / N) ^ n = (∫ t in box k, (S X t) ^ n) / N ^ n := by
      simp_rw [div_pow]; rw [integral_div]
    rw [h1, h3, abs_of_nonneg (by positivity)]
    unfold S
    rw [← h2]
    have : (0:ℝ) < (2 * Real.pi) ^ k := by positivity
    field_simp
  have hmeas : ∀ n, AEStronglyMeasurable (F n) volume := by
    intro n
    refine Measurable.aestronglyMeasurable ?_
    show Measurable (fun s => (box k).indicator (fun t => (S X t / N) ^ n) ((Real.sqrt n)⁻¹ • s))
    exact ((hcont n).measurable.indicator box_meas).comp (continuous_const_smul _).measurable
  have hbint : Integrable bound volume := by
    rw [hbdef, volume_pi]
    exact Integrable.fintype_prod (f := fun _ x => Real.exp (-c * x ^ 2))
      (fun _ => integrable_exp_neg_mul_sq hc)
  have hbound : ∀ᶠ n in atTop, ∀ᵐ s ∂(volume : Measure (Fin k → ℝ)), ‖F n s‖ ≤ bound s := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine Filter.Eventually.of_forall (fun s => ?_)
    have hbpos : 0 ≤ bound s := by rw [hbdef]; positivity
    by_cases hs : (Real.sqrt n)⁻¹ • s ∈ box k
    · simp only [hFdef, Set.indicator_of_mem hs]
      set t := (Real.sqrt n)⁻¹ • s with htdef
      have hnpos : (0:ℝ) < n := by exact_mod_cast hn
      have hT : ∑ j, t j ^ 2 = (∑ j, s j ^ 2) / n := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro j _
        simp only [htdef, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow,
          Real.sq_sqrt hnpos.le]
        field_simp
      have hS := S_abs X y0 hy0 e he t hs
      rw [hT] at hS
      have hS' : |S X t / N| ≤ 1 - c * (∑ j, s j ^ 2) / n := by
        rw [abs_div, abs_of_pos hN]
        calc |S X t| / N ≤ (N - a * ((∑ j, s j ^ 2) / n)) / N :=
              div_le_div_of_nonneg_right hS hN.le
          _ = 1 - c * (∑ j, s j ^ 2) / n := by rw [hcdef]; field_simp
      have hle : c * (∑ j, s j ^ 2) ≤ n := by
        have h0 := abs_nonneg (S X t / N)
        have : c * (∑ j, s j ^ 2) / n ≤ 1 := by linarith
        rwa [div_le_one hnpos] at this
      rw [Real.norm_eq_abs, abs_pow]
      calc |S X t / N| ^ n ≤ (1 - c * (∑ j, s j ^ 2) / n) ^ n :=
            pow_le_pow_left₀ (abs_nonneg _) hS' n
        _ ≤ Real.exp (-(c * ∑ j, s j ^ 2)) := Real.one_sub_div_pow_le_exp_neg hle
        _ = bound s := by
          show _ = ∏ j, Real.exp (-c * s j ^ 2)
          rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
          congr 1; apply Finset.sum_congr rfl; intro j _; ring
    · simp only [hFdef, Set.indicator_of_notMem hs, norm_zero]
      exact hbpos
  have hlim : ∀ᵐ s ∂(volume : Measure (Fin k → ℝ)), Tendsto (fun n => F n s) atTop (𝓝 (f s)) := by
    refine Filter.Eventually.of_forall (fun s => ?_)
    have hT0 : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹ • s) atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).smul_const s
      simpa using h
    have hbox : box k ∈ 𝓝 (0 : Fin k → ℝ) :=
      set_pi_mem_nhds Set.finite_univ (fun j _ => Icc_mem_nhds (by rw [Pi.zero_apply]; linarith [Real.pi_pos])
        (by rw [Pi.zero_apply]; exact Real.pi_pos))
    have hev : ∀ᶠ n : ℕ in atTop, (Real.sqrt n)⁻¹ • s ∈ box k := hT0 hbox
    have hfs : f s = Real.exp (-(∑ j, q j * s j ^ 2) / 2) := by
      show ∏ j, Real.exp (-(q j / 2) * s j ^ 2) = _
      rw [← Real.exp_sum]; congr 1
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hfs]
    refine (psi_lim X q hcov hN s).congr' ?_
    filter_upwards [hev] with n hn
    simp only [hFdef, Set.indicator_of_mem hn]
    rfl
  have hDCT := tendsto_integral_filter_of_dominated_convergence bound
    (Filter.Eventually.of_forall hmeas) hbound hbint hlim
  rw [hint] at hDCT
  simp_rw [heq]
  exact hDCT.div_const _

end

end OMA.LCLT

namespace OMA.SampleLemmas
open OMA.S_mo_261584 OMA.LCLT

lemma centered_rev (m : ℕ) (i : Fin (2*m+1)) : centered m (Fin.rev i) = - centered m i := by
  have := i.isLt
  simp only [centered, Fin.val_rev]
  omega

lemma sum_centered (m : ℕ) : ∑ i : Fin (2*m+1), (centered m i : ℝ) = 0 := by
  have h := Equiv.sum_comp Fin.revPerm (fun i : Fin (2*m+1) => (centered m i : ℝ))
  simp only [Fin.revPerm_apply, centered_rev, Int.cast_neg, Finset.sum_neg_distrib] at h
  linarith

lemma sq_sum_aux (m : ℝ) (N : ℕ) : ∑ i ∈ Finset.range N, ((i:ℝ) - m)^2
    = N*m^2 - m*N*(N-1) + (N-1)*N*(2*N-1)/6 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_centered_sq (m : ℕ) :
    ∑ i : Fin (2*m+1), (centered m i : ℝ) ^ 2 = (2*m+1) * variance m := by
  simp only [centered, Int.cast_sub, Int.cast_natCast]
  rw [Fin.sum_univ_eq_sum_range (fun i => ((i:ℝ) - m)^2), sq_sum_aux]
  unfold variance; push_cast; ring

lemma sum4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → ℝ) (g : β → ℝ) (h : γ → ℝ) (l : δ → ℝ) :
    ∑ x : α × β × γ × δ, f x.1 * g x.2.1 * h x.2.2.1 * l x.2.2.2
      = (∑ i, f i) * (∑ i, g i) * (∑ i, h i) * (∑ i, l i) := by
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

variable (a b c d : ℕ)

lemma card_sample : (Fintype.card (Sample a b c d) : ℝ) = (2*a+1)*(2*b+1)*(2*c+1)*(2*d+1) := by
  simp [Sample, Fintype.card_prod]; ring

lemma re_cast (x : Sample a b c d) : (reTerm a b c d x : ℝ) =
    (centered a x.1 : ℝ) * centered c x.2.2.1 + (centered b x.2.1 : ℝ) * centered d x.2.2.2 := by
  push_cast [reTerm]; ring

lemma im_cast (x : Sample a b c d) : (imTerm a b c d x : ℝ) =
    (centered a x.1 : ℝ) * centered d x.2.2.2 - (centered b x.2.1 : ℝ) * centered c x.2.2.1 := by
  push_cast [imTerm]; ring

lemma cov_rr : ∑ x : Sample a b c d, (reTerm a b c d x : ℝ) * (reTerm a b c d x)
    = (Fintype.card (Sample a b c d) : ℝ) * (variance a * variance c + variance b * variance d) := by
  have s1 : ∑ x : Sample a b c d, (centered a x.1 : ℝ)^2 * 1 * (centered c x.2.2.1 : ℝ)^2 * 1
      = (∑ i, (centered a i : ℝ)^2) * (∑ _i : Fin (2*b+1), (1:ℝ)) * (∑ i, (centered c i : ℝ)^2)
        * (∑ _i : Fin (2*d+1), (1:ℝ)) :=
    sum4 (fun i => (centered a i : ℝ)^2) (fun _ => 1) (fun i => (centered c i : ℝ)^2) (fun _ => 1)
  have s2 : ∑ x : Sample a b c d, (centered a x.1 : ℝ) * (centered b x.2.1 : ℝ)
      * (centered c x.2.2.1 : ℝ) * (centered d x.2.2.2 : ℝ)
      = (∑ i, (centered a i : ℝ)) * (∑ i, (centered b i : ℝ)) * (∑ i, (centered c i : ℝ))
        * (∑ i, (centered d i : ℝ)) :=
    sum4 (fun i => (centered a i : ℝ)) (fun i => (centered b i : ℝ)) (fun i => (centered c i : ℝ))
      (fun i => (centered d i : ℝ))
  have s3 : ∑ x : Sample a b c d, 1 * (centered b x.2.1 : ℝ)^2 * 1 * (centered d x.2.2.2 : ℝ)^2
      = (∑ _i : Fin (2*a+1), (1:ℝ)) * (∑ i, (centered b i : ℝ)^2) * (∑ _i : Fin (2*c+1), (1:ℝ))
        * (∑ i, (centered d i : ℝ)^2) :=
    sum4 (fun _ => 1) (fun i => (centered b i : ℝ)^2) (fun _ => 1) (fun i => (centered d i : ℝ)^2)
  rw [Finset.sum_congr rfl (fun x _ => show (reTerm a b c d x : ℝ) * (reTerm a b c d x) =
      (centered a x.1 : ℝ)^2 * 1 * (centered c x.2.2.1 : ℝ)^2 * 1
      + 2 * ((centered a x.1 : ℝ) * (centered b x.2.1 : ℝ) * (centered c x.2.2.1 : ℝ)
        * (centered d x.2.2.2 : ℝ))
      + 1 * (centered b x.2.1 : ℝ)^2 * 1 * (centered d x.2.2.2 : ℝ)^2 by rw [re_cast]; ring),
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, s1, s2, s3]
  simp only [sum_centered, sum_centered_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, mul_zero, add_zero]
  rw [card_sample]; push_cast; ring

lemma cov_ii : ∑ x : Sample a b c d, (imTerm a b c d x : ℝ) * (imTerm a b c d x)
    = (Fintype.card (Sample a b c d) : ℝ) * (variance a * variance d + variance b * variance c) := by
  have s1 : ∑ x : Sample a b c d, (centered a x.1 : ℝ)^2 * 1 * 1 * (centered d x.2.2.2 : ℝ)^2
      = (∑ i, (centered a i : ℝ)^2) * (∑ _i : Fin (2*b+1), (1:ℝ)) * (∑ _i : Fin (2*c+1), (1:ℝ))
        * (∑ i, (centered d i : ℝ)^2) :=
    sum4 (fun i => (centered a i : ℝ)^2) (fun _ => 1) (fun _ => 1) (fun i => (centered d i : ℝ)^2)
  have s2 : ∑ x : Sample a b c d, (centered a x.1 : ℝ) * (centered b x.2.1 : ℝ)
      * (centered c x.2.2.1 : ℝ) * (centered d x.2.2.2 : ℝ)
      = (∑ i, (centered a i : ℝ)) * (∑ i, (centered b i : ℝ)) * (∑ i, (centered c i : ℝ))
        * (∑ i, (centered d i : ℝ)) :=
    sum4 (fun i => (centered a i : ℝ)) (fun i => (centered b i : ℝ)) (fun i => (centered c i : ℝ))
      (fun i => (centered d i : ℝ))
  have s3 : ∑ x : Sample a b c d, 1 * (centered b x.2.1 : ℝ)^2 * (centered c x.2.2.1 : ℝ)^2 * 1
      = (∑ _i : Fin (2*a+1), (1:ℝ)) * (∑ i, (centered b i : ℝ)^2) * (∑ i, (centered c i : ℝ)^2)
        * (∑ _i : Fin (2*d+1), (1:ℝ)) :=
    sum4 (fun _ => 1) (fun i => (centered b i : ℝ)^2) (fun i => (centered c i : ℝ)^2) (fun _ => 1)
  rw [Finset.sum_congr rfl (fun x _ => show (imTerm a b c d x : ℝ) * (imTerm a b c d x) =
      (centered a x.1 : ℝ)^2 * 1 * 1 * (centered d x.2.2.2 : ℝ)^2
      + (-2) * ((centered a x.1 : ℝ) * (centered b x.2.1 : ℝ) * (centered c x.2.2.1 : ℝ)
        * (centered d x.2.2.2 : ℝ))
      + 1 * (centered b x.2.1 : ℝ)^2 * (centered c x.2.2.1 : ℝ)^2 * 1 by rw [im_cast]; ring),
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, s1, s2, s3]
  simp only [sum_centered, sum_centered_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, mul_zero, add_zero]
  rw [card_sample]; push_cast; ring

lemma cov_ri : ∑ x : Sample a b c d, (reTerm a b c d x : ℝ) * (imTerm a b c d x) = 0 := by
  have s1 : ∑ x : Sample a b c d, (centered a x.1 : ℝ)^2 * 1 * (centered c x.2.2.1 : ℝ)
      * (centered d x.2.2.2 : ℝ)
      = (∑ i, (centered a i : ℝ)^2) * (∑ _i : Fin (2*b+1), (1:ℝ)) * (∑ i, (centered c i : ℝ))
        * (∑ i, (centered d i : ℝ)) :=
    sum4 (fun i => (centered a i : ℝ)^2) (fun _ => 1) (fun i => (centered c i : ℝ))
      (fun i => (centered d i : ℝ))
  have s2 : ∑ x : Sample a b c d, (centered a x.1 : ℝ) * (centered b x.2.1 : ℝ)
      * (centered c x.2.2.1 : ℝ)^2 * 1
      = (∑ i, (centered a i : ℝ)) * (∑ i, (centered b i : ℝ)) * (∑ i, (centered c i : ℝ)^2)
        * (∑ _i : Fin (2*d+1), (1:ℝ)) :=
    sum4 (fun i => (centered a i : ℝ)) (fun i => (centered b i : ℝ)) (fun i => (centered c i : ℝ)^2)
      (fun _ => 1)
  have s3 : ∑ x : Sample a b c d, (centered a x.1 : ℝ) * (centered b x.2.1 : ℝ) * 1
      * (centered d x.2.2.2 : ℝ)^2
      = (∑ i, (centered a i : ℝ)) * (∑ i, (centered b i : ℝ)) * (∑ _i : Fin (2*c+1), (1:ℝ))
        * (∑ i, (centered d i : ℝ)^2) :=
    sum4 (fun i => (centered a i : ℝ)) (fun i => (centered b i : ℝ)) (fun _ => 1)
      (fun i => (centered d i : ℝ)^2)
  have s4 : ∑ x : Sample a b c d, 1 * (centered b x.2.1 : ℝ)^2 * (centered c x.2.2.1 : ℝ)
      * (centered d x.2.2.2 : ℝ)
      = (∑ _i : Fin (2*a+1), (1:ℝ)) * (∑ i, (centered b i : ℝ)^2) * (∑ i, (centered c i : ℝ))
        * (∑ i, (centered d i : ℝ)) :=
    sum4 (fun _ => 1) (fun i => (centered b i : ℝ)^2) (fun i => (centered c i : ℝ))
      (fun i => (centered d i : ℝ))
  rw [Finset.sum_congr rfl (fun x _ => show (reTerm a b c d x : ℝ) * (imTerm a b c d x) =
      (centered a x.1 : ℝ)^2 * 1 * (centered c x.2.2.1 : ℝ) * (centered d x.2.2.2 : ℝ)
      - (centered a x.1 : ℝ) * (centered b x.2.1 : ℝ) * (centered c x.2.2.1 : ℝ)^2 * 1
      + (centered a x.1 : ℝ) * (centered b x.2.1 : ℝ) * 1 * (centered d x.2.2.2 : ℝ)^2
      - 1 * (centered b x.2.1 : ℝ)^2 * (centered c x.2.2.1 : ℝ) * (centered d x.2.2.2 : ℝ)
      by rw [re_cast, im_cast]; ring),
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, s1, s2, s3, s4]
  simp only [sum_centered, mul_zero, zero_mul, sub_zero, add_zero]

lemma centered_zero (i : Fin (2*0+1)) : centered 0 i = 0 := by
  have := i.isLt; simp only [centered]; omega

lemma var_eq_zero {m : ℕ} (h : variance m = 0) : m = 0 := by
  unfold variance at h
  have h' : (m:ℝ) * ((m:ℝ) + 1) = 0 := by linarith
  rcases mul_eq_zero.1 h' with h1 | h1
  · exact_mod_cast h1
  · have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith

lemma var_nonneg (m : ℕ) : 0 ≤ variance m := by unfold variance; positivity

lemma var_zero : variance 0 = 0 := by simp [variance]

lemma prod_zero_cases {p q r s : ℕ} (h : variance p * variance q + variance r * variance s = 0) :
    (p = 0 ∨ q = 0) ∧ (r = 0 ∨ s = 0) := by
  have h1 := mul_nonneg (var_nonneg p) (var_nonneg q)
  have h2 := mul_nonneg (var_nonneg r) (var_nonneg s)
  have e1 : variance p * variance q = 0 := by linarith
  have e2 : variance r * variance s = 0 := by linarith
  constructor
  · rcases mul_eq_zero.1 e1 with h | h
    · exact Or.inl (var_eq_zero h)
    · exact Or.inr (var_eq_zero h)
  · rcases mul_eq_zero.1 e2 with h | h
    · exact Or.inl (var_eq_zero h)
    · exact Or.inr (var_eq_zero h)

lemma prod_pos_cases {p q r s : ℕ} (h : 0 < variance p * variance q + variance r * variance s) :
    (0 < p ∧ 0 < q) ∨ (0 < r ∧ 0 < s) := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have e1 : variance p * variance q = 0 := by
    by_cases hp : p = 0
    · simp [hp, var_zero]
    · have : q = 0 := by have := h1 (by omega); omega
      simp [this, var_zero]
  have e2 : variance r * variance s = 0 := by
    by_cases hp : r = 0
    · simp [hp, var_zero]
    · have : s = 0 := by have := h2 (by omega); omega
      simp [this, var_zero]
  linarith

def zz (m : ℕ) : Fin (2*m+1) := ⟨m, by omega⟩
def pp (m : ℕ) : Fin (2*m+1) := ⟨min (m+1) (2*m), by omega⟩
def mm (m : ℕ) : Fin (2*m+1) := ⟨m-1, by omega⟩

lemma c_zz (m : ℕ) : centered m (zz m) = 0 := by simp [centered, zz]
lemma c_pp {m : ℕ} (h : 0 < m) : centered m (pp m) = 1 := by
  simp only [centered, pp]; omega
lemma c_mm {m : ℕ} (h : 0 < m) : centered m (mm m) = -1 := by
  simp only [centered, mm]; omega

lemma ex_re1 (h : (0 < a ∧ 0 < c) ∨ (0 < b ∧ 0 < d)) :
    ∃ y : Sample a b c d, reTerm a b c d y = 1 ∧ imTerm a b c d y = 0 := by
  rcases h with ⟨ha, hc⟩ | ⟨hb, hd⟩
  · exact ⟨(pp a, zz b, pp c, zz d), by simp [reTerm, imTerm, c_pp, c_zz, ha, hc]⟩
  · exact ⟨(zz a, pp b, zz c, pp d), by simp [reTerm, imTerm, c_pp, c_zz, hb, hd]⟩

lemma ex_im1 (h : (0 < a ∧ 0 < d) ∨ (0 < b ∧ 0 < c)) :
    ∃ y : Sample a b c d, reTerm a b c d y = 0 ∧ imTerm a b c d y = 1 := by
  rcases h with ⟨ha, hd⟩ | ⟨hb, hc⟩
  · exact ⟨(pp a, zz b, zz c, pp d), by simp [reTerm, imTerm, c_pp, c_zz, ha, hd]⟩
  · exact ⟨(zz a, mm b, pp c, zz d), by simp [reTerm, imTerm, c_pp, c_zz, c_mm, hb, hc]⟩

def sig : Sample a b c d ≃ Sample a b c d :=
  Equiv.prodCongr Fin.revPerm (Equiv.prodCongr Fin.revPerm (Equiv.refl _))

lemma re_sig (y : Sample a b c d) : reTerm a b c d (sig a b c d y) = - reTerm a b c d y := by
  simp [sig, reTerm, centered_rev]; ring

lemma im_sig (y : Sample a b c d) : imTerm a b c d (sig a b c d y) = - imTerm a b c d y := by
  simp [sig, imTerm, centered_rev]; ring

def y0 : Sample a b c d := (zz a, zz b, zz c, zz d)

lemma re_y0 : reTerm a b c d (y0 a b c d) = 0 := by simp [y0, reTerm, c_zz]
lemma im_y0 : imTerm a b c d (y0 a b c d) = 0 := by simp [y0, imTerm, c_zz]

lemma probZero_eq (n : ℕ) (P : (Fin n → Sample a b c d) → Prop) [DecidablePred P]
    (hP : ∀ x, (∑ i, reTerm a b c d (x i) = 0 ∧ ∑ i, imTerm a b c d (x i) = 0) ↔ P x) :
    probZero a b c d n = ((Finset.univ.filter P).card : ℝ) /
      (Fintype.card (Sample a b c d) : ℝ) ^ n := by
  unfold probZero
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  congr 3
  ext x
  simp [hP x]

lemma case1 (hu : 0 < variance a * variance c + variance b * variance d)
    (hv : 0 < variance a * variance d + variance b * variance c) :
    Tendsto (fun n : ℕ => (n : ℝ) * probZero a b c d n) atTop
      (𝓝 (1 / (2 * Real.pi * Real.sqrt ((variance a * variance c + variance b * variance d) *
        (variance a * variance d + variance b * variance c))))) := by
  set u := variance a * variance c + variance b * variance d with hudef
  set v := variance a * variance d + variance b * variance c with hvdef
  let X : Sample a b c d → Fin 2 → ℤ := fun y => ![reTerm a b c d y, imTerm a b c d y]
  obtain ⟨y1, h1, h1'⟩ := ex_re1 a b c d (prod_pos_cases hu)
  obtain ⟨y2, h2, h2'⟩ := ex_im1 a b c d (prod_pos_cases hv)
  have hσ : ∀ y, X (sig a b c d y) = -X y := by
    intro y; funext j; fin_cases j <;> simp [X, re_sig, im_sig]
  have hy0 : X (y0 a b c d) = 0 := by
    funext j; fin_cases j <;> simp [X, re_y0, im_y0]
  have he : ∀ j, X (![y1, y2] j) = Pi.single j 1 := by
    intro j; funext l; fin_cases j <;> fin_cases l <;> simp [X, h1, h1', h2, h2']
  have hq : ∀ j, 0 < (![u, v] : Fin 2 → ℝ) j := by
    intro j; fin_cases j <;> simp [hu, hv]
  have hcov : ∀ j l, ∑ y, (X y j : ℝ) * X y l =
      (Fintype.card (Sample a b c d) : ℝ) * if j = l then (![u, v] : Fin 2 → ℝ) j else 0 := by
    intro j l
    fin_cases j <;> fin_cases l
    · simpa [X] using cov_rr a b c d
    · simpa [X] using cov_ri a b c d
    · simp only [X]
      simp
      rw [Finset.sum_congr rfl (fun x _ => mul_comm _ _)]
      exact cov_ri a b c d
    · simpa [X] using cov_ii a b c d
  have hL := lclt X (sig a b c d) hσ (y0 a b c d) hy0 ![y1, y2] he ![u, v] hq hcov
  have hconst : (∏ j, Real.sqrt (Real.pi / ((![u, v] : Fin 2 → ℝ) j / 2))) / (2 * Real.pi) ^ 2
      = 1 / (2 * Real.pi * Real.sqrt (u * v)) := by
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hpi := Real.pi_pos
    have key : Real.sqrt (Real.pi / (u / 2)) * Real.sqrt (Real.pi / (v / 2)) * Real.sqrt (u * v)
        = 2 * Real.pi := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
        show Real.pi / (u / 2) * (Real.pi / (v / 2)) * (u * v) = (2 * Real.pi) ^ 2 by
          field_simp, Real.sqrt_sq (by positivity)]
    have hs : 0 < Real.sqrt (u * v) := Real.sqrt_pos.2 (by positivity)
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (2 * Real.pi) * key
  rw [hconst] at hL
  refine hL.congr (fun n => ?_)
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  congr 1
  symm
  apply probZero_eq
  intro x
  rw [funext_iff, Fin.forall_fin_two]
  simp [X, Finset.sum_apply]

lemma im_zero (h1 : a = 0 ∨ d = 0) (h2 : b = 0 ∨ c = 0) (x : Sample a b c d) :
    imTerm a b c d x = 0 := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp [imTerm, centered_zero]

lemma case2 (hu : 0 < variance a * variance c + variance b * variance d)
    (hv : variance a * variance d + variance b * variance c = 0) :
    Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * probZero a b c d n) atTop
      (𝓝 (1 / Real.sqrt (2 * Real.pi * (variance a * variance c + variance b * variance d)))) := by
  set u := variance a * variance c + variance b * variance d with hudef
  obtain ⟨hv1, hv2⟩ := prod_zero_cases hv
  have him := im_zero a b c d hv1 hv2
  let X : Sample a b c d → Fin 1 → ℤ := fun y => ![reTerm a b c d y]
  obtain ⟨y1, h1, h1'⟩ := ex_re1 a b c d (prod_pos_cases hu)
  have hσ : ∀ y, X (sig a b c d y) = -X y := by
    intro y; funext j; fin_cases j; simp [X, re_sig]
  have hy0 : X (y0 a b c d) = 0 := by
    funext j; fin_cases j; simp [X, re_y0]
  have he : ∀ j, X (![y1] j) = Pi.single j 1 := by
    intro j; funext l; fin_cases j; fin_cases l; simp [X, h1]
  have hq : ∀ j, 0 < (![u] : Fin 1 → ℝ) j := by
    intro j; fin_cases j; simp [hu]
  have hcov : ∀ j l, ∑ y, (X y j : ℝ) * X y l =
      (Fintype.card (Sample a b c d) : ℝ) * if j = l then (![u] : Fin 1 → ℝ) j else 0 := by
    intro j l
    fin_cases j; fin_cases l
    simpa [X] using cov_rr a b c d
  have hL := lclt X (sig a b c d) hσ (y0 a b c d) hy0 ![y1] he ![u] hq hcov
  have hconst : (∏ j, Real.sqrt (Real.pi / ((![u] : Fin 1 → ℝ) j / 2))) / (2 * Real.pi) ^ 1
      = 1 / Real.sqrt (2 * Real.pi * u) := by
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero]
    have hpi := Real.pi_pos
    have hs : 0 < Real.sqrt (2 * Real.pi * u) := Real.sqrt_pos.2 (by positivity)
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← Real.sqrt_mul (by positivity),
      show Real.pi / (u / 2) * (2 * Real.pi * u) = (2 * Real.pi) ^ 2 by field_simp,
      Real.sqrt_sq (by positivity), pow_one]
  rw [hconst] at hL
  refine hL.congr (fun n => ?_)
  rw [pow_one]
  congr 1
  symm
  apply probZero_eq
  intro x
  rw [funext_iff, Fin.forall_fin_one]
  simp [X, Finset.sum_apply, him]

end OMA.SampleLemmas

theorem OMA.solution : type_of% @OMA.S_mo_261584.main := by
  intro a b c d hca hdb u v
  have cd0 : u = 0 → c = 0 ∧ d = 0 := by
    intro hu
    obtain ⟨h1, h2⟩ := OMA.SampleLemmas.prod_zero_cases hu
    constructor <;> omega
  refine ⟨fun hu hv => OMA.SampleLemmas.case1 a b c d hu hv,
    fun hu hv => OMA.SampleLemmas.case2 a b c d hu hv, fun hu hv => ?_, fun hu _ => ?_⟩
  · exfalso
    obtain ⟨rfl, rfl⟩ := cd0 hu
    have : v = 0 := by simp [v, OMA.SampleLemmas.var_zero]
    linarith
  · obtain ⟨rfl, rfl⟩ := cd0 hu
    intro n
    have hre : ∀ x : OMA.S_mo_261584.Sample a b 0 0, OMA.S_mo_261584.reTerm a b 0 0 x = 0 := by
      intro x; simp [OMA.S_mo_261584.reTerm, OMA.SampleLemmas.centered_zero]
    have him : ∀ x : OMA.S_mo_261584.Sample a b 0 0, OMA.S_mo_261584.imTerm a b 0 0 x = 0 := by
      intro x; simp [OMA.S_mo_261584.imTerm, OMA.SampleLemmas.centered_zero]
    unfold OMA.S_mo_261584.probZero
    simp only [hre, him, Finset.sum_const_zero, and_self, Finset.filter_true, Finset.card_univ]
    have : (0:ℝ) < Fintype.card (Fin n → OMA.S_mo_261584.Sample a b 0 0) := by
      exact_mod_cast Fintype.card_pos
    exact div_self this.ne'
