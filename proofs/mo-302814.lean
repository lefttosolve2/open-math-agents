import OMAStatements.S_mo_302814
import Mathlib

-- Credit: @treybeathard-jpg

namespace OMA.S_mo_302814

open Real MeasureTheory

private theorem sine_sq_interval_mul_pi {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (∫ x : ℝ in 0..((m : ℝ) * Real.pi / 2), Real.sin ((n : ℝ) * x) ^ 2)
      = (m : ℝ) * Real.pi / 4 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [intervalIntegral.integral_comp_mul_left (f := fun x : ℝ => Real.sin x ^ 2) hnR,
    smul_eq_mul, mul_zero, integral_sin_sq, Real.sin_zero, zero_mul]
  have hz : Real.sin ((n : ℝ) * ((m : ℝ) * Real.pi / 2)) *
      Real.cos ((n : ℝ) * ((m : ℝ) * Real.pi / 2)) = 0 := by
    have h := Real.sin_nat_mul_pi (n * m)
    rw [Nat.cast_mul] at h
    have he : 2 * ((n : ℝ) * ((m : ℝ) * Real.pi / 2)) =
        (n : ℝ) * (m : ℝ) * Real.pi := by ring
    rw [← he, Real.sin_two_mul] at h
    linarith
  rw [hz]
  field_simp
  ring

private theorem sine_sq_interval_pi {n : ℕ} (hn : 0 < n) :
    (∫ x : ℝ in 0..Real.pi, Real.sin ((n : ℝ) * x) ^ 2) = Real.pi / 2 := by
  simpa only [Nat.cast_ofNat, show (2 : ℝ) * π / 2 = π by ring,
    show (2 : ℝ) * π / 4 = π / 2 by ring] using sine_sq_interval_mul_pi hn 2

private theorem sine_sq_interval_half_pi {n : ℕ} (hn : 0 < n) :
    (∫ x : ℝ in 0..(Real.pi / 2), Real.sin ((n : ℝ) * x) ^ 2) = Real.pi / 4 := by
  simpa using sine_sq_interval_mul_pi hn 1

theorem mode_pde (T : ℝ) (n : ℕ) (A t x : ℝ) :
    mode T n A t 0 = 0 ∧ mode T n A t Real.pi = 0 ∧
    HasDerivAt (fun s => mode T n A s x) ((n : ℝ)^2 * mode T n A t x) t ∧
    HasDerivAt (mode T n A t)
      (A * exp ((n : ℝ)^2 * (t - T)) * cos (n * x) * n) x ∧
    HasDerivAt (deriv (mode T n A t)) (-((n : ℝ)^2) * mode T n A t x) x := by
  have ht := ((((hasDerivAt_id t).sub_const T).const_mul ((n : ℝ) ^ 2)).exp.const_mul A).mul_const
    (sin ((n : ℝ) * x))
  have hs (y : ℝ) : HasDerivAt (mode T n A t)
      (A * exp ((n : ℝ)^2 * (t - T)) * cos (n * y) * n) y := by
    have h := ((hasDerivAt_id y).const_mul (n : ℝ)).sin.const_mul
      (A * exp ((n : ℝ)^2 * (t - T)))
    change HasDerivAt (fun u : ℝ => (A * exp ((n : ℝ)^2 * (t - T))) * sin (n * u)) _ y
    simpa only [id_eq, mul_one, mul_assoc] using h
  refine ⟨by simp [mode], by simp [mode], ?_, hs x, ?_⟩
  · simpa only [mode, id_eq, mul_one, mul_assoc, mul_comm, mul_left_comm] using ht
  · rw [show deriv (mode T n A t) =
        fun y => A * exp ((n : ℝ)^2 * (t - T)) * cos (n * y) * n
      from funext fun y => (hs y).deriv]
    have h := (((hasDerivAt_id x).const_mul (n : ℝ)).cos.const_mul
      (A * exp ((n : ℝ)^2 * (t - T)))).mul_const (n : ℝ)
    convert h using 1 <;> first | rfl | (simp only [mode, id_eq, mul_one]; ring)

theorem mode_energy (T : ℝ) (n : ℕ) (hn : 0 < n) (A t : ℝ) :
    energy (mode T n A) t = (A * exp ((n : ℝ)^2 * (t - T)))^2 * (Real.pi/2) := by
  simp only [energy, mode, mul_pow, intervalIntegral.integral_const_mul, sine_sq_interval_pi hn]

theorem mode_sq (T : ℝ) (n : ℕ) (hn : 0 < n) (A t : ℝ) :
    (∫ x in (0:ℝ)..Real.pi/2, mode T n A t x ^ 2) =
      (A * exp ((n : ℝ)^2 * (t - T)))^2 * (Real.pi/4) := by
  simp only [mode, mul_pow, intervalIntegral.integral_const_mul,
    sine_sq_interval_half_pi hn]

theorem mode_lin (T : ℝ) (n : ℕ) (hn : n = 1 ∨ n = 2) (A t : ℝ) :
    (∫ x in (0:ℝ)..Real.pi/2, mode T n A t x) = A * exp ((n : ℝ)^2 * (t - T)) := by
  simp only [mode, intervalIntegral.integral_const_mul]
  suffices h : (∫ x : ℝ in 0..π/2, sin ((n : ℝ) * x)) = 1 by rw [h, mul_one]
  rcases hn with rfl | rfl
  · simp [integral_sin]
  · norm_cast
    rw [intervalIntegral.integral_comp_mul_left (f := sin) (by norm_num : (2:ℝ) ≠ 0),
      smul_eq_mul, mul_zero, show (2 : ℝ) * (π / 2) = π by ring]
    norm_num [integral_sin]

end OMA.S_mo_302814
namespace OMA.S_mo_302814

open Real MeasureTheory Set

theorem global_spectral (T : ℝ) (hT : 0 < T) (a : ℕ → ℝ)
    (ha : Summable (fun n => a n ^ 2)) :
    let E := fun t : ℝ => ∑' n : ℕ, (a n * exp (((n : ℝ) + 1) ^ 2 * (t - T))) ^ 2
    MonotoneOn E (Icc 0 T) ∧ ContinuousOn E (Icc 0 T) ∧
      T * E 0 ≤ ∫ t in (0 : ℝ)..T, E t := by
  let term (n : ℕ) (t : ℝ) := (a n * exp (((n : ℝ) + 1) ^ 2 * (t - T))) ^ 2
  let E (t : ℝ) := ∑' n : ℕ, term n t
  change MonotoneOn E (Icc 0 T) ∧ ContinuousOn E (Icc 0 T) ∧
    T * E 0 ≤ ∫ t in (0 : ℝ)..T, E t
  have hmono (n : ℕ) : Monotone (term n) := by
    intro x y hxy
    dsimp [term]
    rw [mul_pow, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply pow_le_pow_left₀ (exp_nonneg _) _ 2
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy T) (sq_nonneg _))
  have hbound (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : term n t ≤ a n ^ 2 := by
    simpa [term] using hmono n ht.2
  have hsum (t : ℝ) (ht : t ∈ Icc 0 T) : Summable (fun n => term n t) :=
    ha.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => hbound n t ht)
  have hm : MonotoneOn E (Icc 0 T) := by
    intro x hx y hy hxy
    exact (hsum x hx).tsum_le_tsum (fun n => hmono n hxy) (hsum y hy)
  have hc : ContinuousOn E (Icc 0 T) := by
    refine continuousOn_tsum (f := term) ?_ ha ?_
    · intro n
      apply Continuous.continuousOn
      unfold term
      fun_prop
    · intro n t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hbound n t ht
  refine ⟨hm, hc, ?_⟩
  have hi : IntervalIntegrable E volume 0 T := hc.intervalIntegrable_of_Icc hT.le
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hb := intervalIntegral.integral_mono_on hT.le (intervalIntegrable_const (c := E 0)) hi
    (fun t ht => hm hzero ht ht.1)
  simpa using hb

end OMA.S_mo_302814

namespace OMA.S_mo_302814
open Real MeasureTheory

private lemma heat_int (T r a b : ℝ) (hr : 0 < r) :
    (∫ t in a..b, exp (r * (t - T))) =
      (exp (r * (b - T)) - exp (r * (a - T))) / r := by
  rw [sub_div]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => exp (r * (t - T)) / r)
  · intro x _
    have h := ((((hasDerivAt_id' x).sub_const T).const_mul r).exp).div_const r
    simpa [mul_div_cancel_right₀, hr.ne'] using h
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

private lemma heat_int_total (T r : ℝ) (hr : 0 < r) :
    (∫ t in (0 : ℝ)..T, exp (r * (t - T))) = (1 - exp (-(r*T))) / r := by
  rw [heat_int _ _ _ _ hr, sub_self, mul_zero, exp_zero, zero_sub, mul_neg]

private lemma heat_ratio (T r : ℝ) (hr : 0 < r) :
    (∫ t in T/4..3*T/4, exp (r * (t - T))) * (1 + exp (-(r*T)/4)^2) =
      exp (-(r*T)/4) * (∫ t in (0 : ℝ)..T, exp (r * (t - T))) := by
  rw [heat_int _ _ _ _ hr, heat_int_total _ _ hr,
    show r * (3*T/4 - T) = -(r*T)/4 by ring,
    show r * (T/4 - T) = ((3:ℕ):ℝ) * (-(r*T)/4) by push_cast; ring,
    exp_nat_mul, show exp (-(r*T)) = exp (-(r*T)/4)^4 by
      rw [← exp_nat_mul]; congr 1; push_cast; ring]
  ring

private lemma mode_signed (T a b : ℝ) (n : ℕ) (hn : n = 1 ∨ n = 2) (A : ℝ) :
    signedObs (mode T n A) a b = A * (∫ t in a..b, exp ((n : ℝ)^2 * (t - T))) := by
  simp only [signedObs, mode_lin T n hn, intervalIntegral.integral_const_mul]

private lemma mode_obs_total (T : ℝ) (n : ℕ) (hn : 0 < n) (A : ℝ) :
    obs (mode T n A) 0 T = A ^ 2 *
      ((1 - exp (-(2 * (n : ℝ)^2 * T))) / (2 * (n : ℝ)^2)) * (Real.pi / 4) := by
  have h : ∀ t : ℝ, exp ((n : ℝ)^2 * (t - T))^2 =
      exp (2 * (n : ℝ)^2 * (t - T)) := by
    intro t
    rw [sq, ← exp_add]
    congr 1
    ring
  simp only [obs, mode_sq T n hn, mul_pow, h, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul, heat_int_total T (2 * (n : ℝ)^2) (by positivity)]

private lemma linear_obstruction (T s : ℝ) :
    ¬ ∃ c : ℝ, ∀ n : ℕ, 0 < n → ∀ A : ℝ,
      energy (mode T n A) s ≤ c * signedObs (mode T n A) 0 T := by
  rintro ⟨c,h⟩
  have h₁ := h 1 (by decide) 1
  have h₂ := h 1 (by decide) (-1)
  have hn : (0:ℕ) < 1 := by decide
  rw [mode_energy _ _ hn, mode_signed _ _ _ _ (Or.inl rfl)] at h₁ h₂
  have he : 0 < (exp (((1 : ℕ) : ℝ)^2 * (s-T)))^2 * (Real.pi/2) := by positivity
  linarith

private lemma ratio_forced (T c : ℝ) (hT : 0 < T)
    (h : ∀ n : ℕ, 0 < n → ∀ A : ℝ,
      signedObs (mode T n A) (T/4) (3*T/4) ≤ c * signedObs (mode T n A) 0 T)
    (n : ℕ) (hn : n = 1 ∨ n = 2) :
    c * (1 + exp (-((n:ℝ)^2*T)/4)^2) = exp (-((n:ℝ)^2*T)/4) := by
  have hn' : 0 < n := by omega
  have hr : 0 < (n:ℝ)^2 := by positivity
  have h₁ := h n hn' 1
  have h₂ := h n hn' (-1)
  simp only [mode_signed T _ _ n hn, one_mul, neg_mul] at h₁ h₂
  have he : (∫ t in T/4..3*T/4, exp ((n:ℝ)^2 * (t - T))) =
      c * (∫ t in (0:ℝ)..T, exp ((n:ℝ)^2 * (t - T))) := by linarith
  have hp : 0 < (∫ t in (0:ℝ)..T, exp ((n:ℝ)^2 * (t - T))) := by
    rw [heat_int_total T _ hr]
    exact div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hr hT)))) hr
  have hh := heat_ratio T _ hr
  rw [he, mul_right_comm] at hh
  exact mul_right_cancel₀ hp.ne' hh

private lemma window_obstruction (T : ℝ) (hT : 0 < T) :
    ¬ ∃ c : ℝ, ∀ n : ℕ, 0 < n → ∀ A : ℝ,
      signedObs (mode T n A) (T/4) (3*T/4) ≤ c * signedObs (mode T n A) 0 T := by
  rintro ⟨c,h⟩
  have h₁ := ratio_forced T c hT h 1 (Or.inl rfl)
  have h₂ := ratio_forced T c hT h 2 (Or.inr rfl)
  let x := exp (-(((1 : ℕ):ℝ)^2*T)/4)
  let y := exp (-(((2 : ℕ):ℝ)^2*T)/4)
  have hx : x < 1 := exp_lt_one_iff.mpr (by norm_num; linarith)
  have hy : y < x := exp_lt_exp.mpr (by norm_num; linarith)
  have hy0 : 0 < y := exp_pos _
  change c * (1 + x^2) = x at h₁
  change c * (1 + y^2) = y at h₂
  have hz : (x - y) * (1 - x*y) = 0 := by
    linear_combination -(1+y^2)*h₁ + (1+x^2)*h₂
  exact (mul_pos (sub_pos.mpr hy) (sub_pos.mpr
    (show x*y < 1 by nlinarith [mul_pos (sub_pos.mpr hx) hy0]))).ne' hz

private lemma terminal_bound (T : ℝ) (hT : 0 < T) (n : ℕ) (hn : 0 < n) (c : ℝ)
    (h : energy (mode T n 1) T ≤ c * obs (mode T n 1) 0 T) :
    4 * (n:ℝ)^2 < c := by
  rw [mode_energy _ _ hn, mode_obs_total _ _ hn, sub_self, mul_zero,
    exp_zero, one_mul, one_pow, one_mul] at h
  have hn' : (0 : ℝ) < n := by positivity
  let z := exp (-(2 * (n : ℝ)^2 * T))
  have hz : 0 < z := exp_pos _
  have h1 : z < 1 := exp_lt_one_iff.mpr (by exact neg_neg_of_pos (by positivity))
  have h₂ : 4 * (n:ℝ)^2 ≤ c * (1 - z) := by
    field_simp at h
    unfold z
    linarith
  have hc : 0 < c := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) h₂)
    (sub_nonneg.mpr h1.le)
  linarith [mul_pos hc hz]

private lemma terminal_obstruction (T : ℝ) (hT : 0 < T) :
    ¬ ∃ c : ℝ, ∀ n : ℕ, 0 < n → ∀ A : ℝ,
      energy (mode T n A) T ≤ c * obs (mode T n A) 0 T := by
  rintro ⟨c,h⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (max c 1)
  have hc := (le_max_left c 1).trans_lt hn
  have h1 := (le_max_right c 1).trans_lt hn
  have hn' : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
  have h₂ := terminal_bound T hT n hn' c (h n hn' 1)
  nlinarith

private lemma local_window (T : ℝ) (hT : 0 < T) (F : ℝ → ℝ)
    (hf : ∀ t, 0 ≤ F t) (hi : IntervalIntegrable F volume 0 T) :
    (∫ t in T/4..3*T/4, F t) ≤ ∫ t in (0:ℝ)..T, F t := by
  exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
    (Filter.Eventually.of_forall hf) hi

private lemma reverse_time (T : ℝ) (E F : ℝ → ℝ) (c : ℝ) :
    (E 0 ≤ c * ∫ t in (0:ℝ)..T, F t) ↔
      ((fun s => E (T - s)) T ≤ c * ∫ s in (0:ℝ)..T, F (T - s)) := by
  rw [intervalIntegral.integral_comp_sub_left]
  simp

private lemma global_window (T : ℝ) (hT : 0 < T) (E : ℝ → ℝ)
    (hm : MonotoneOn E (Set.Icc 0 T)) (hc : ContinuousOn E (Set.Icc 0 T)) :
    T/2 * E 0 ≤ (∫ t in T/4..3*T/4, E t) ∧
      (∫ t in T/4..3*T/4, E t) ≤ T/2 * E (3*T/4) := by
  have h : T/4 ≤ 3*T/4 := by linarith
  have hsub : Set.Icc (T/4) (3*T/4) ⊆ Set.Icc 0 T :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hi : IntervalIntegrable E volume (T/4) (3*T/4) :=
    (hc.mono (by rwa [Set.uIcc_of_le h])).intervalIntegrable
  have eq (x : ℝ) : (∫ _t in T/4..3*T/4, E x) = T/2 * E x := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [← eq 0, ← eq (3*T/4)]
  exact ⟨intervalIntegral.integral_mono_on h intervalIntegrable_const hi fun t ht =>
      hm ⟨le_rfl,hT.le⟩ (hsub ht) (hsub ht).1,
    intervalIntegral.integral_mono_on h hi intervalIntegrable_const fun t ht =>
      hm (hsub ht) ⟨by linarith,by linarith⟩ ht.2⟩

private lemma recovery (T : ℝ) (hT : 0 < T) (E F : ℝ → ℝ)
    (hm : MonotoneOn E (Set.Icc 0 T)) (hc : ContinuousOn E (Set.Icc 0 T))
    (hf : ∀ t, 0 ≤ F t) (hi : IntervalIntegrable F volume 0 T) (C : ℝ) (hC : 0 ≤ C) :
    ((∫ t in T/4..3*T/4, E t) ≤ C * (∫ t in (0:ℝ)..T, F t) →
      E 0 ≤ 2/T * C * (∫ t in (0:ℝ)..T, F t)) ∧
    (E (3*T/4) ≤ C * (∫ t in 3*T/4..T, F t) →
      (∫ t in T/4..3*T/4, E t) ≤ T/2 * C * (∫ t in (0:ℝ)..T, F t)) := by
  have hw := global_window T hT E hm hc
  constructor
  · intro h
    have hh := hw.1.trans h
    field_simp
    linarith
  · intro h
    have hsub : (∫ t in 3*T/4..T, F t) ≤ ∫ t in (0:ℝ)..T, F t :=
      intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
        (Filter.Eventually.of_forall hf) hi
    rw [mul_assoc]
    exact hw.2.trans (mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_left hsub hC)) (by positivity))

end OMA.S_mo_302814

open OMA.S_mo_302814

theorem OMA.solution : type_of% @OMA.S_mo_302814.main := by
  intro T hT
  exact ⟨mode_pde T, linear_obstruction T 0, linear_obstruction T T, window_obstruction T hT,
    terminal_bound T hT, terminal_obstruction T hT, local_window T hT, reverse_time T,
    recovery T hT, global_spectral T hT⟩
