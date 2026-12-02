import OMAStatements.S_mo_322220
import Mathlib

namespace W275R

open OMA.S_mo_322220

noncomputable def D (θ : ℝ) (L : List (Fin 2)) : Set ℝ :=
  if L = [] then Set.Iic 0 else Set.Ioc (alpha θ L.dropLast) (alpha θ L)

noncomputable def g (θ : ℝ) (c : Fin 2 → ℂ) (t : ℝ) (L : List (Fin 2)) : ℂ :=
  (D θ L).indicator (fun _ => (L.map c).prod) t

noncomputable def G (θ : ℝ) (c : Fin 2 → ℂ) (t : ℝ) : ℂ := ∑' L, g θ c t L

noncomputable def Lset (n : ℕ) : Finset (List (Fin 2)) :=
  (List.finite_length_le (Fin 2) n).toFinset

lemma alpha_cons (θ : ℝ) (i : Fin 2) (L : List (Fin 2)) :
    alpha θ (i :: L) = (if i = 0 then θ else 1) + alpha θ L := by
  simp [alpha]

lemma alpha_ge (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (L : List (Fin 2)) :
    θ * L.length ≤ alpha θ L := by
  induction L with
  | nil => simp [alpha]
  | cons i L ih =>
    rw [alpha_cons]; simp only [List.length_cons]; push_cast
    split_ifs <;> nlinarith

lemma len_bound {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {t : ℝ} {L : List (Fin 2)}
    (h : t ∈ D θ L) : L.length ≤ ⌈t / θ⌉₊ + 1 := by
  unfold D at h
  split_ifs at h with hL
  · simp [hL]
  · have h1 := h.1
    have h2 := alpha_ge θ hθ.le hθ1 L.dropLast
    rw [List.length_dropLast] at h2
    have h4 : ((L.length - 1 : ℕ) : ℝ) < t / θ := by
      rw [lt_div_iff₀ hθ]; linarith
    have h3 : ((L.length - 1 : ℕ) : ℝ) < (⌈t / θ⌉₊ : ℝ) := h4.trans_le (Nat.le_ceil _)
    have h5 : L.length - 1 < ⌈t / θ⌉₊ := by exact_mod_cast h3
    omega

lemma g_zero {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (c : Fin 2 → ℂ) (t : ℝ) (n : ℕ)
    (hn : ⌈t / θ⌉₊ + 1 ≤ n) (L : List (Fin 2)) (hL : L ∉ Lset n) : g θ c t L = 0 := by
  unfold g
  apply Set.indicator_of_notMem
  intro ht
  apply hL
  unfold Lset
  rw [Set.Finite.mem_toFinset]
  exact (len_bound hθ hθ1 ht).trans hn

lemma G_eq_sum {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (c : Fin 2 → ℂ) (t : ℝ) (n : ℕ)
    (hn : ⌈t / θ⌉₊ + 1 ≤ n) : G θ c t = ∑ L ∈ Lset n, g θ c t L :=
  tsum_eq_sum (g_zero hθ hθ1 c t n hn)

lemma g_summable {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (c : Fin 2 → ℂ) (t : ℝ) :
    Summable (g θ c t) :=
  summable_of_ne_finset_zero (g_zero hθ hθ1 c t _ le_rfl)

lemma mem_D_cons {θ t : ℝ} (ht : 0 < t) (i : Fin 2) (L : List (Fin 2)) :
    t ∈ D θ (i :: L) ↔ t - (if i = 0 then θ else 1) ∈ D θ L := by
  unfold D
  rcases eq_or_ne L [] with rfl | hL
  · simp only [List.cons_ne_nil, if_false, if_true, List.dropLast_singleton, Set.mem_Ioc,
      Set.mem_Iic, alpha_cons]
    simp only [alpha, List.map_nil, List.sum_nil, add_zero]
    constructor
    · intro h; linarith [h.2]
    · intro h; exact ⟨ht, by linarith⟩
  · rw [if_neg (List.cons_ne_nil _ _), if_neg hL, List.dropLast_cons_of_ne_nil hL]
    simp only [Set.mem_Ioc, alpha_cons]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma g_cons {θ t : ℝ} (ht : 0 < t) (c : Fin 2 → ℂ) (i : Fin 2) (L : List (Fin 2)) :
    g θ c t (i :: L) = c i * g θ c (t - (if i = 0 then θ else 1)) L := by
  unfold g
  by_cases h : t - (if i = 0 then θ else 1) ∈ D θ L
  · rw [Set.indicator_of_mem ((mem_D_cons ht i L).2 h), Set.indicator_of_mem h]
    simp
  · rw [Set.indicator_of_notMem (fun h' => h ((mem_D_cons ht i L).1 h')),
      Set.indicator_of_notMem h, mul_zero]

lemma G_rec {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (c : Fin 2 → ℂ) {t : ℝ} (ht : 0 < t) :
    G θ c t = c 0 * G θ c (t - θ) + c 1 * G θ c (t - 1) := by
  have hinj : Function.Injective (fun p : Fin 2 × List (Fin 2) => p.1 :: p.2) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [List.cons.injEq] at h
    rw [h.1, h.2]
  have hsupp : Function.support (g θ c t) ⊆
      Set.range (fun p : Fin 2 × List (Fin 2) => p.1 :: p.2) := by
    intro L hL
    cases L with
    | nil =>
      exfalso; apply hL
      unfold g D
      apply Set.indicator_of_notMem
      simp only [if_true, Set.mem_Iic, not_le]; exact ht
    | cons i L => exact ⟨(i, L), rfl⟩
  unfold G
  rw [← hinj.tsum_eq hsupp]
  have hs := (g_summable hθ hθ1 c t).comp_injective hinj
  rw [Summable.tsum_prod' (f := fun p : Fin 2 × List (Fin 2) => g θ c t (p.1 :: p.2)) hs]
  · rw [tsum_fintype, Fin.sum_univ_two]
    simp only [Function.comp_apply, g_cons ht]
    rw [tsum_mul_left, tsum_mul_left]
    simp
  · intro i
    have := (g_summable hθ hθ1 c t).comp_injective (List.cons_injective (a := i))
    exact this

lemma G_nonpos {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (c : Fin 2 → ℂ) {t : ℝ} (ht : t ≤ 0) :
    G θ c t = 1 := by
  unfold G
  rw [tsum_eq_single []]
  · unfold g D; simp [ht]
  · intro L hL
    unfold g D
    rw [if_neg hL]
    apply Set.indicator_of_notMem
    simp only [Set.mem_Ioc, not_and, not_le]
    intro h
    have := alpha_ge θ hθ.le hθ1 L.dropLast
    have : (0 : ℝ) ≤ θ * L.dropLast.length := by positivity
    linarith

lemma prod_norm_le (c : Fin 2 → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) (L : List (Fin 2)) :
    ‖(L.map c).prod‖ ≤ 1 := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons, norm_mul]
    exact mul_le_one₀ (hc i) (norm_nonneg _) ih

lemma G_meas {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (c : Fin 2 → ℂ) : Measurable (G θ c) := by
  apply measurable_of_tendsto_metrizable (f := fun n t => ∑ L ∈ Lset n, g θ c t L)
  · intro n
    apply Finset.measurable_sum
    intro L _
    unfold g
    apply Measurable.indicator measurable_const
    unfold D
    split_ifs
    exacts [measurableSet_Iic, measurableSet_Ioc]
  · rw [tendsto_pi_nhds]
    intro t
    apply tendsto_const_nhds.congr'
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    exact ⟨⌈t / θ⌉₊ + 1, fun n hn => G_eq_sum hθ hθ1 c t n hn⟩

lemma G_bound {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (c : Fin 2 → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1)
    (b t : ℝ) (ht : t ≤ b) : ‖G θ c t‖ ≤ (Lset (⌈b / θ⌉₊ + 1)).card := by
  have hn : ⌈t / θ⌉₊ + 1 ≤ ⌈b / θ⌉₊ + 1 := by
    have := Nat.ceil_mono (div_le_div_of_nonneg_right ht hθ.le)
    omega
  rw [G_eq_sum hθ hθ1 c t _ hn]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ L ∈ Lset (⌈b / θ⌉₊ + 1), ‖g θ c t L‖ ≤ 1 := by
    intro L _
    unfold g
    refine (norm_indicator_le_norm_self _ _).trans ?_
    exact prod_norm_le c hc L
  refine (Finset.sum_le_sum this).trans ?_
  simp

/-- the main argument, for general weights -/
lemma key {θ p : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hp : 0 < p) (hp1 : p < 1)
    (c : Fin 2 → ℂ) (hc0 : c 0 = (p : ℂ) * Complex.exp (2 * Real.pi * Complex.I * θ))
    (hc1 : c 1 = ((1 - p : ℝ) : ℂ))
    (hlim : Filter.Tendsto (G θ c) Filter.atTop (nhds 0)) : False := by
  have hθ1' : θ ≤ 1 := hθ1.le
  have hc : ∀ i, ‖c i‖ ≤ 1 := by
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, hc0, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [show (2 * Real.pi * Complex.I * θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, abs_of_pos hp]
      linarith
    · simp only [Fin.mk_one, hc1, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (by linarith)]; linarith
  set y : ℝ → ℂ := fun t => Complex.exp (-(2 * Real.pi * Complex.I * t)) * G θ c t with hy
  have hrec : ∀ t : ℝ, 0 < t → y t = p * y (t - θ) + (1 - p) * y (t - 1) := by
    intro t ht
    simp only [hy]
    rw [G_rec hθ hθ1' c ht, hc0, hc1]
    have e1 : Complex.exp (-(2 * Real.pi * Complex.I * ((t - θ : ℝ) : ℂ))) =
        Complex.exp (-(2 * Real.pi * Complex.I * t)) *
          Complex.exp (2 * Real.pi * Complex.I * θ) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : Complex.exp (-(2 * Real.pi * Complex.I * ((t - 1 : ℝ) : ℂ))) =
        Complex.exp (-(2 * Real.pi * Complex.I * t)) := by
      rw [show -(2 * Real.pi * Complex.I * ((t - 1 : ℝ) : ℂ)) =
          -(2 * Real.pi * Complex.I * t) + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [e1, e2]
    push_cast
    ring
  have hneg : ∀ t : ℝ, t ≤ 0 → y t = Complex.exp (-(2 * Real.pi * Complex.I) * t) := by
    intro t ht
    simp only [hy]
    rw [G_nonpos hθ hθ1' c ht, mul_one]
    congr 1; ring
  have hmeas : Measurable y := by
    apply Measurable.mul
    · apply Continuous.measurable
      fun_prop
    · exact G_meas hθ hθ1' c
  have hII : ∀ a b : ℝ, IntervalIntegrable y MeasureTheory.volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    apply MeasureTheory.Measure.integrableOn_of_bounded (M := (Lset (⌈max a b / θ⌉₊ + 1)).card)
    · rw [Set.uIoc]; exact measure_Ioc_lt_top.ne
    · exact hmeas.aestronglyMeasurable
    · rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      apply Filter.Eventually.of_forall
      intro t ht
      simp only [hy, norm_mul]
      rw [show (2 * Real.pi * Complex.I * t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
      apply G_bound hθ hθ1' c hc
      rw [Set.uIoc] at ht
      exact ht.2
  -- conservation identity
  have hcons : ∀ R : ℝ, 0 < R →
      (p : ℂ) * (∫ t in (R - θ)..R, y t) + ((1 - p : ℝ) : ℂ) * (∫ t in (R - 1)..R, y t) =
      (p : ℂ) * (∫ t in (-θ)..0, y t) + ((1 - p : ℝ) : ℂ) * (∫ t in (-1)..0, y t) := by
    intro R hR
    have h1 : (∫ t in (0 : ℝ)..R, y t) =
        ∫ t in (0 : ℝ)..R, ((p : ℂ) * y (t - θ) + ((1 - p : ℝ) : ℂ) * y (t - 1)) := by
      apply intervalIntegral.integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t ht
      rw [Set.uIoc_of_le hR.le] at ht
      rw [hrec t ht.1]
      push_cast; ring
    have hA : IntervalIntegrable (fun t => y (t - θ)) MeasureTheory.volume 0 R := by
      simpa using (hII (0 - θ) (R - θ)).comp_sub_right θ
    have hB : IntervalIntegrable (fun t => y (t - 1)) MeasureTheory.volume 0 R := by
      simpa using (hII (0 - 1) (R - 1)).comp_sub_right 1
    rw [intervalIntegral.integral_add (hA.const_mul _) (hB.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun t => y t) θ,
      intervalIntegral.integral_comp_sub_right (fun t => y t) 1] at h1
    have a1 := intervalIntegral.integral_add_adjacent_intervals (hII (0 - θ) 0) (hII 0 (R - θ))
    have a2 := intervalIntegral.integral_add_adjacent_intervals (hII 0 (R - θ)) (hII (R - θ) R)
    have a3 := intervalIntegral.integral_add_adjacent_intervals (hII (0 - 1) 0) (hII 0 (R - 1))
    have a4 := intervalIntegral.integral_add_adjacent_intervals (hII 0 (R - 1)) (hII (R - 1) R)
    simp only [zero_sub] at a1 a3 h1
    push_cast at h1 ⊢
    linear_combination h1 + (p : ℂ) * a2 - (p : ℂ) * a1 + (1 - (p : ℂ)) * a4
      - (1 - (p : ℂ)) * a3
  have hcI : (-(2 * Real.pi * Complex.I) : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hint : ∀ a : ℝ, a ≤ 0 → (∫ t in a..0, y t) =
      (Complex.exp (-(2 * Real.pi * Complex.I) * (0 : ℝ)) -
        Complex.exp (-(2 * Real.pi * Complex.I) * a)) / (-(2 * Real.pi * Complex.I)) := by
    intro a ha
    rw [← integral_exp_mul_complex hcI]
    apply intervalIntegral.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro t ht
    rw [Set.uIoc_of_le ha] at ht
    exact hneg t ht.2
  have hK1 : (∫ t in (-1 : ℝ)..0, y t) = 0 := by
    rw [hint (-1) (by norm_num)]
    have : Complex.exp (-(2 * Real.pi * Complex.I) * ((-1 : ℝ) : ℂ)) = 1 := by
      rw [show (-(2 * Real.pi * Complex.I) * ((-1 : ℝ) : ℂ)) = 2 * Real.pi * Complex.I by
        push_cast; ring, Complex.exp_two_pi_mul_I]
    rw [this]; simp
  set K : ℂ := (p : ℂ) * (∫ t in (-θ)..0, y t) with hK
  have hKne : K ≠ 0 := by
    rw [hK, hint (-θ) (by linarith)]
    apply mul_ne_zero (by exact_mod_cast hp.ne')
    apply div_ne_zero _ hcI
    rw [sub_ne_zero]
    intro h
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
    have h' := Complex.exp_eq_one_iff.mp h.symm
    obtain ⟨n, hn⟩ := h'
    have : (θ : ℂ) = n := by
      have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      apply mul_left_cancel₀ h2
      push_cast at hn
      linear_combination hn
    have h3 : θ = (n : ℝ) := by exact_mod_cast this
    have h4 : (0 : ℝ) < (n : ℝ) := h3 ▸ hθ
    have h5 : (n : ℝ) < 1 := h3 ▸ hθ1
    have h6 : (0 : ℤ) < n := by exact_mod_cast h4
    have h7 : n < (1 : ℤ) := by exact_mod_cast h5
    omega
  have hKpos : 0 < ‖K‖ := norm_pos_iff.mpr hKne
  -- y tends to zero
  have hyl : Filter.Tendsto y Filter.atTop (nhds 0) := by
    have : Filter.Tendsto (fun t : ℝ => Complex.exp (-(2 * Real.pi * Complex.I * t)) * G θ c t)
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h0 := (tendsto_zero_iff_norm_tendsto_zero.mp hlim)
      refine h0.congr ?_
      intro t
      rw [norm_mul]
      rw [show (2 * Real.pi * Complex.I * t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I,
        one_mul]
    exact this
  have hev := (hyl.eventually (Metric.closedBall_mem_nhds (0 : ℂ) (half_pos hKpos)))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R0, hR0⟩ := hev
  set R := max R0 0 + 1 with hR
  have hRpos : 0 < R := by positivity
  have hsmall : ∀ t, R - 1 ≤ t → ‖y t‖ ≤ ‖K‖ / 2 := by
    intro t ht
    have := hR0 t (by
      have : R0 ≤ max R0 0 := le_max_left _ _
      linarith)
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  have b1 : ‖∫ t in (R - θ)..R, y t‖ ≤ ‖K‖ / 2 * |R - (R - θ)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le (by linarith)] at ht
    exact hsmall t (by linarith [ht.1])
  have b2 : ‖∫ t in (R - 1)..R, y t‖ ≤ ‖K‖ / 2 * |R - (R - 1)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le (by linarith)] at ht
    exact hsmall t (by linarith [ht.1])
  have e := hcons R hRpos
  rw [hK1, mul_zero, add_zero] at e
  have r1 : |R - (R - θ)| = θ := by rw [sub_sub_cancel, abs_of_pos hθ]
  have r2 : |R - (R - 1)| = 1 := by norm_num
  rw [r1] at b1; rw [r2] at b2
  have hle : ‖K‖ ≤ p * ‖∫ t in (R - θ)..R, y t‖ + (1 - p) * ‖∫ t in (R - 1)..R, y t‖ := by
    rw [← e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hp, abs_of_pos (by linarith : (0:ℝ) < 1 - p)]
  have q1 : p * ‖∫ t in (R - θ)..R, y t‖ ≤ p * (‖K‖ / 2 * θ) :=
    mul_le_mul_of_nonneg_left b1 hp.le
  have q2 : (1 - p) * ‖∫ t in (R - 1)..R, y t‖ ≤ (1 - p) * (‖K‖ / 2 * 1) :=
    mul_le_mul_of_nonneg_left b2 (by linarith)
  have q3 : p * (‖K‖ / 2 * θ) ≤ p * (‖K‖ / 2) := by
    apply mul_le_mul_of_nonneg_left _ hp.le
    nlinarith
  nlinarith

noncomputable def cc (θ p : ℝ) (i : Fin 2) : ℂ :=
  ((if i = 0 then p else 1 - p : ℝ) : ℂ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((if i = 0 then θ else 1 : ℝ) : ℂ))

lemma prod_eq (θ p : ℝ) (L : List (Fin 2)) :
    ((prob p L : ℝ) : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((alpha θ L : ℝ) : ℂ)) =
      (L.map (cc θ p)).prod := by
  induction L with
  | nil => simp [prob, alpha]
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons, ← ih, alpha_cons]
    have hp : prob p (i :: L) = (if i = 0 then p else 1 - p) * prob p L := by simp [prob]
    rw [hp]
    unfold cc
    push_cast
    rw [mul_add, Complex.exp_add]
    ring

lemma T_iff {θ R : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hR : 0 < R) (L : List (Fin 2)) :
    L ∈ T θ R ↔ R ∈ D θ L := by
  unfold T D
  by_cases hL : L = []
  · subst hL; simp only [Set.mem_ofPred_eq, ne_eq, not_true_eq_false, false_and, if_true,
      Set.mem_Iic, false_iff, not_le]; exact hR
  · simp only [Set.mem_ofPred_eq, ne_eq, hL, not_false_eq_true, true_and, if_false, Set.mem_Ioc]
    tauto

lemma H_eq {θ p R : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hR : 0 < R) :
    H θ p R = G θ (cc θ p) R := by
  classical
  unfold H G
  rw [tsum_subtype (T θ R) (fun I => ((prob p I : ℝ) : ℂ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((alpha θ I : ℝ) : ℂ)))]
  congr 1
  funext L
  unfold g
  rw [Set.indicator_apply, Set.indicator_apply]
  have := T_iff hθ hθ1 hR L
  by_cases h : L ∈ T θ R
  · rw [if_pos h, if_pos (this.1 h)]; exact prod_eq θ p L
  · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]

end W275R

open W275R in
theorem OMA.solution : type_of% @OMA.S_mo_322220.main := by
  intro h
  have h2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2' : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set θ : ℝ := Real.sqrt 2 - 1 with hθdef
  have hθ : 0 < θ := by rw [hθdef]; linarith
  have hθ1 : θ < 1 := by rw [hθdef]; linarith
  have hirr : Irrational θ := by
    rw [hθdef]; simpa using irrational_sqrt_two.sub_intCast 1
  have hl := h θ (1 / 2) ⟨hθ.le, hθ1.le⟩ hirr (by norm_num) (by norm_num)
  apply W275R.key hθ hθ1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (W275R.cc θ (1 / 2))
  · simp [W275R.cc]
  · simp [W275R.cc]
  · refine hl.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    exact ⟨1, fun R hR => W275R.H_eq hθ hθ1.le (by linarith)⟩
