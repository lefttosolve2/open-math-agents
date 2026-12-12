import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1_H1_R1
import Mathlib

-- Reference: google-deepmind/formal-papers (PaperLib.NumberTheory.ExplicitPrimeAbundancy.DirichletMeanValue)
-- Credit: @Oceanswave

/-!
# Proof of `DensityHypothesis.guth_maynard_zero_density.R1.H1.R1.H4`

Discrete mean-value theorem for Dirichlet polynomials at `1`-separated points
(Montgomery–Vaughan / Gallagher):

1. **Continuous mean-value theorem**: via a Gaussian weight `exp(-t^2 / (4 T^2))` and its
   Fourier transform, we bound `∫ t in (-T)..T, ‖∑_{n=1}^N a_n n^{-it}‖^2 ≤ 10 (T + N) ∑ |a_n|^2`
   for all `T ≥ 1`.
2. **Weighted Gallagher–Sobolev inequality**: for `1`-separated points in `[-T/2, T/2]`,
   averaging `F(t) = ‖D(t)‖^2` on unit intervals `[τ - 1/2, τ + 1/2] ⊆ [-T₁, T₁]` with
   `T₁ = (T + 1) / 2` and applying weighted AM–GM `2 ‖D'‖ ‖D‖ ≤ L ‖D‖^2 + L⁻¹ ‖D'‖^2` with
   `L = log (N + 2)` yields a factor `O((T + N) log (N + 2))`.
3. **Translation invariance**: shifting `x ∈ [T₀, T₀ + T]` by `m₀ = T₀ + T / 2` multiplies each
   coefficient `b_n` by the unimodular factor `n^{-i m₀}`, preserving `‖b_n‖^2` and reducing to
   the centered case.
-/

namespace DirichletMeanValueH4

open Complex Real Filter Set Finset MeasureTheory
open scoped Topology

private lemma natCast_cpow_neg_mul_I {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(t : ℂ) * I) = Complex.exp (I * (-(Real.log n) : ℝ) * (t : ℂ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hn_pos.le]
  congr 1; push_cast; ring

private lemma norm_natCast_cpow_neg_mul_I {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ‖(n : ℂ) ^ (-(t : ℂ) * I)‖ = 1 := by
  rw [natCast_cpow_neg_mul_I hn,
    show I * (-(Real.log n) : ℝ) * (t : ℂ) = (((-(Real.log n) * t : ℝ) : ℂ) * I) by
      push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma gaussian_fourier_eval {T : ℝ} (hT : 0 < T) (ω : ℝ) :
    ∫ t : ℝ, Complex.exp (I * (ω : ℂ) * (t : ℂ)) *
        Complex.exp (-(((1 / (4 * T ^ 2) : ℝ) : ℂ)) * (t : ℂ) ^ 2) =
      ((2 * √π * T * Real.exp (-(T ^ 2 * ω ^ 2)) : ℝ) : ℂ) := by
  set b : ℝ := 1 / (4 * T ^ 2)
  have hb : 0 < b := by positivity
  have h := fourierIntegral_gaussian (b := (b : ℂ))
    (by simpa only [Complex.ofReal_re] using hb) (ω : ℂ)
  rw [h]
  have hpi_b : ((π : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) = ((2 * √π * T : ℝ) : ℂ) := by
    have hdiv : (π : ℂ) / (b : ℂ) = (((4 * π * T ^ 2 : ℝ) : ℂ)) := by
      dsimp only [b]; push_cast; field_simp [hT.ne']
    rw [hdiv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    have hsq : 4 * π * T ^ 2 = (2 * √π * T) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hexp : Complex.exp (-((ω : ℂ) ^ 2) / (4 * (b : ℂ))) =
      ((Real.exp (-(T ^ 2 * ω ^ 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    dsimp only [b]
    push_cast
    field_simp [hT.ne']
  rw [hpi_b, hexp, ← Complex.ofReal_mul]

private lemma gaussian_sum_Icc_le {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, Real.exp (-c * (k : ℝ) ^ 2) ≤ √(π / c) / 2 := by
  have hsum_int :
      ∑ k ∈ Finset.Icc 1 N, ∫ u in ((k : ℝ) - 1)..(k : ℝ), Real.exp (-c * u ^ 2) =
        ∫ u in (0 : ℝ)..(N : ℝ), Real.exp (-c * u ^ 2) := by
    induction N with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih, add_comm]
      have hcont : Continuous (fun u : ℝ ↦ Real.exp (-c * u ^ 2)) := by fun_prop
      have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
      rw [hsub]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have hstep : ∀ k ∈ Finset.Icc 1 N,
      Real.exp (-c * (k : ℝ) ^ 2) ≤
        ∫ u in ((k : ℝ) - 1)..(k : ℝ), Real.exp (-c * u ^ 2) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1
    have hle : (k : ℝ) - 1 ≤ (k : ℝ) := by linarith
    have hcont : Continuous (fun u : ℝ ↦ Real.exp (-c * u ^ 2)) := by fun_prop
    calc Real.exp (-c * (k : ℝ) ^ 2)
        = ∫ _ in ((k : ℝ) - 1)..(k : ℝ), Real.exp (-c * (k : ℝ) ^ 2) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ u in ((k : ℝ) - 1)..(k : ℝ), Real.exp (-c * u ^ 2) := by
            refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
              (hcont.intervalIntegrable _ _) fun u hu ↦ Real.exp_le_exp.mpr ?_
            have huk : u ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith [hu.1]) hu.2 2
            nlinarith
  calc ∑ k ∈ Finset.Icc 1 N, Real.exp (-c * (k : ℝ) ^ 2)
      ≤ ∑ k ∈ Finset.Icc 1 N, ∫ u in ((k : ℝ) - 1)..(k : ℝ), Real.exp (-c * u ^ 2) :=
        Finset.sum_le_sum hstep
    _ = ∫ u in (0 : ℝ)..(N : ℝ), Real.exp (-c * u ^ 2) := hsum_int
    _ = ∫ u in Set.Ioc (0 : ℝ) (N : ℝ), Real.exp (-c * u ^ 2) :=
        intervalIntegral.integral_of_le (Nat.cast_nonneg N)
    _ ≤ ∫ u in Set.Ioi (0 : ℝ), Real.exp (-c * u ^ 2) :=
        setIntegral_mono_set (integrable_exp_neg_mul_sq hc).integrableOn
          (Eventually.of_forall fun u ↦ (Real.exp_pos _).le)
          (Eventually.of_forall fun _ hu ↦ hu.1)
    _ = √(π / c) / 2 := integral_gaussian_Ioi c

private lemma sum_exp_log_diff_sq_le {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : 0 < T)
    {m : ℕ} (hm : m ∈ Finset.Icc 1 N) :
    ∑ n ∈ Finset.Icc 1 N, Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) ≤
      1 + √π * (N : ℝ) / T := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set c : ℝ := (T / (N : ℝ)) ^ 2
  have hc : 0 < c := by positivity
  have hlog_ge : ∀ n ∈ Finset.Icc 1 N,
      ((n : ℝ) - (m : ℝ)) ^ 2 / (N : ℝ) ^ 2 ≤ (Real.log n - Real.log m) ^ 2 := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hn).1
    have hnN : (n : ℝ) ≤ N := Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm).1
    have hmN : (m : ℝ) ≤ N := Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2
    suffices h : |(n : ℝ) - (m : ℝ)| / (N : ℝ) ≤ |Real.log n - Real.log m| by
      have hsq := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hNpos.le) h 2
      simpa only [div_pow, sq_abs] using hsq
    rcases le_total (m : ℝ) (n : ℝ) with hmn | hnm
    · rw [abs_of_nonneg (sub_nonneg.mpr hmn),
        abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) hmn)),
        ← Real.log_div (by linarith) (by linarith)]
      have h1 : 1 - (m : ℝ) / (n : ℝ) ≤ Real.log ((n : ℝ) / (m : ℝ)) := by
        simpa [inv_div] using Real.one_sub_inv_le_log_of_pos (div_pos (by linarith) (by linarith))
      refine le_trans ?_ h1
      rw [show 1 - (m : ℝ) / (n : ℝ) = ((n : ℝ) - m) / n by
        field_simp [show (n : ℝ) ≠ 0 by linarith]]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hmn) (by linarith) hnN
    · rw [abs_sub_comm (n : ℝ) m, abs_sub_comm (Real.log n) (Real.log m),
        abs_of_nonneg (sub_nonneg.mpr hnm),
        abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) hnm)),
        ← Real.log_div (by linarith) (by linarith)]
      have h1 : 1 - (n : ℝ) / (m : ℝ) ≤ Real.log ((m : ℝ) / (n : ℝ)) := by
        simpa [inv_div] using Real.one_sub_inv_le_log_of_pos (div_pos (by linarith) (by linarith))
      refine le_trans ?_ h1
      rw [show 1 - (n : ℝ) / (m : ℝ) = ((m : ℝ) - n) / m by
        field_simp [show (m : ℝ) ≠ 0 by linarith]]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hnm) (by linarith) hmN
  have h1 : ∑ n ∈ Finset.Icc 1 N, Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) ≤
      ∑ n ∈ Finset.Icc 1 N, Real.exp (-c * ((n : ℝ) - m) ^ 2) := by
    refine Finset.sum_le_sum fun n hn ↦ Real.exp_le_exp.mpr ?_
    have hge := hlog_ge n hn
    dsimp only [c]
    rw [div_pow, neg_mul, show T ^ 2 / (N : ℝ) ^ 2 * ((n : ℝ) - m) ^ 2 =
      T ^ 2 * (((n : ℝ) - m) ^ 2 / (N : ℝ) ^ 2) by ring]
    nlinarith [sq_nonneg T]
  refine h1.trans ?_
  have hsplit : ∑ n ∈ Finset.Icc 1 N, Real.exp (-c * ((n : ℝ) - m) ^ 2) =
      1 + ∑ n ∈ (Finset.Icc 1 N).filter (· < m), Real.exp (-c * ((n : ℝ) - m) ^ 2) +
        ∑ n ∈ (Finset.Icc 1 N).filter (m < ·), Real.exp (-c * ((n : ℝ) - m) ^ 2) := by
    have hdisj : Disjoint ((Finset.Icc 1 N).filter (· < m)) ((Finset.Icc 1 N).filter (m < ·)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
    have hunion : (Finset.Icc 1 N).erase m =
        (Finset.Icc 1 N).filter (· < m) ∪ (Finset.Icc 1 N).filter (m < ·) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [← Finset.add_sum_erase _ _ hm, hunion, Finset.sum_union hdisj]
    simp [add_assoc]
  have hlt_le : ∑ n ∈ (Finset.Icc 1 N).filter (· < m), Real.exp (-c * ((n : ℝ) - m) ^ 2) ≤
      ∑ k ∈ Finset.Icc 1 N, Real.exp (-c * (k : ℝ) ^ 2) := by
    have himg : ∑ n ∈ (Finset.Icc 1 N).filter (· < m), Real.exp (-c * ((n : ℝ) - m) ^ 2) =
        ∑ k ∈ ((Finset.Icc 1 N).filter (· < m)).image (fun n ↦ m - n),
          Real.exp (-c * (k : ℝ) ^ 2) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hlt := (Finset.mem_filter.mp hn).2
        rw [Nat.cast_sub hlt.le]; congr 1; ring
      · intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        dsimp only at hab; omega
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ (Real.exp_pos _).le)
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
    have hn1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hlt := (Finset.mem_filter.mp hn).2
    have hm1 := Finset.mem_Icc.mp hm
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hgt_le : ∑ n ∈ (Finset.Icc 1 N).filter (m < ·), Real.exp (-c * ((n : ℝ) - m) ^ 2) ≤
      ∑ k ∈ Finset.Icc 1 N, Real.exp (-c * (k : ℝ) ^ 2) := by
    have himg : ∑ n ∈ (Finset.Icc 1 N).filter (m < ·), Real.exp (-c * ((n : ℝ) - m) ^ 2) =
        ∑ k ∈ ((Finset.Icc 1 N).filter (m < ·)).image (fun n ↦ n - m),
          Real.exp (-c * (k : ℝ) ^ 2) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hgt := (Finset.mem_filter.mp hn).2
        rw [Nat.cast_sub hgt.le]
      · intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        dsimp only at hab; omega
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ (Real.exp_pos _).le)
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
    have hn1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hgt := (Finset.mem_filter.mp hn).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsqrt_c : √(π / c) = √π * (N : ℝ) / T := by
    dsimp only [c]
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq (by positivity), div_div_eq_mul_div]
  have hg := gaussian_sum_Icc_le hc N
  rw [hsqrt_c] at hg
  linarith

private lemma integral_norm_dirichletSum_sq_le (N : ℕ) (a : ℕ → ℂ) {T : ℝ} (hT : 1 ≤ T) :
    ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
      10 * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hTpos : 0 < T := by linarith
  set b : ℝ := 1 / (4 * T ^ 2)
  have hb : 0 < b := by positivity
  set S : ℝ → ℂ := fun t ↦ ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * I)
  have hS_cont : Continuous S := by
    refine continuous_finsetSum _ fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have heq : (fun t : ℝ ↦ a n * (n : ℂ) ^ (-(t : ℂ) * I)) =
        fun t : ℝ ↦ a n * Complex.exp (I * (-(Real.log n) : ℝ) * (t : ℂ)) :=
      funext fun t ↦ by rw [natCast_cpow_neg_mul_I hn1]
    rw [heq]; fun_prop
  have hS_bd : ∀ t : ℝ, ‖S t‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ := fun t ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ by
      rw [norm_mul, norm_natCast_cpow_neg_mul_I (Finset.mem_Icc.mp hn).1, mul_one])
  have hInt_w : Integrable (fun t : ℝ ↦ Real.exp (-b * t ^ 2) * ‖S t‖ ^ 2) := by
    refine ((integrable_exp_neg_mul_sq hb).mul_const
      ((∑ n ∈ Finset.Icc 1 N, ‖a n‖) ^ 2)).mono'
      (by fun_prop) (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hS_bd t) 2)
      (Real.exp_pos _).le
  have hstep1 : ∫ t in (-T)..T, ‖S t‖ ^ 2 ≤
      Real.exp (1 / 4) * ∫ t : ℝ, Real.exp (-b * t ^ 2) * ‖S t‖ ^ 2 := by
    rw [← MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le (by linarith)]
    calc ∫ t in Set.Ioc (-T) T, ‖S t‖ ^ 2
        ≤ ∫ t in Set.Ioc (-T) T,
            Real.exp (1 / 4) * (Real.exp (-b * t ^ 2) * ‖S t‖ ^ 2) := by
          have hintS : IntegrableOn (fun t : ℝ ↦ ‖S t‖ ^ 2) (Set.Ioc (-T) T) :=
            ((continuous_pow 2).comp hS_cont.norm).continuousOn.integrableOn_Icc.mono_set
              Set.Ioc_subset_Icc_self
          refine setIntegral_mono_on hintS (hInt_w.const_mul _).integrableOn
            measurableSet_Ioc fun t ht ↦ ?_
          have ht2 : t ^ 2 ≤ T ^ 2 := sq_le_sq' (by linarith [ht.1]) ht.2
          have hexp1 : 1 ≤ Real.exp (1 / 4) * Real.exp (-b * t ^ 2) := by
            rw [← Real.exp_add, Real.one_le_exp_iff]
            dsimp only [b]
            have hT2 : 0 < 4 * T ^ 2 := by positivity
            have : t ^ 2 / (4 * T ^ 2) ≤ 1 / 4 := by
              rw [div_le_div_iff₀ hT2 (by norm_num)]; linarith
            linarith [show -((1 / (4 * T ^ 2)) * t ^ 2) = -(t ^ 2 / (4 * T ^ 2)) by ring]
          calc ‖S t‖ ^ 2 = 1 * ‖S t‖ ^ 2 := (one_mul _).symm
            _ ≤ (Real.exp (1 / 4) * Real.exp (-b * t ^ 2)) * ‖S t‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hexp1 (sq_nonneg _)
            _ = Real.exp (1 / 4) * (Real.exp (-b * t ^ 2) * ‖S t‖ ^ 2) := mul_assoc _ _ _
      _ ≤ ∫ t : ℝ, Real.exp (1 / 4) * (Real.exp (-b * t ^ 2) * ‖S t‖ ^ 2) :=
          setIntegral_le_integral (hInt_w.const_mul _)
            (Eventually.of_forall fun t ↦ mul_nonneg (Real.exp_pos _).le
              (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
  have hterm_int : ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ Finset.Icc 1 N,
      Integrable (fun t : ℝ ↦ (a m * starRingEnd ℂ (a n)) *
        (Complex.exp (I * ((Real.log n - Real.log m : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (-((b : ℂ)) * (t : ℂ) ^ 2))) := by
    intro m _ n _
    refine ((integrable_exp_neg_mul_sq hb).const_mul (‖a m * starRingEnd ℂ (a n)‖)).mono'
      (by fun_prop) (Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul, norm_mul, norm_mul,
      show I * ((Real.log n - Real.log m : ℝ) : ℂ) * (t : ℂ) =
        (((Real.log n - Real.log m) * t : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, norm_cexp_neg_mul_sq, Complex.ofReal_re]
  have hquad_eq : ∀ t : ℝ, ((Real.exp (-b * t ^ 2) * ‖S t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (a m * starRingEnd ℂ (a n)) *
        (Complex.exp (I * ((Real.log n - Real.log m : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (-((b : ℂ)) * (t : ℂ) ^ 2)) := by
    intro t
    have hnormSq : ((‖S t‖ ^ 2 : ℝ) : ℂ) = S t * starRingEnd ℂ (S t) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_mul, hnormSq, Complex.ofReal_exp]
    dsimp only [S]
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [map_mul, natCast_cpow_neg_mul_I hm1, natCast_cpow_neg_mul_I hn1, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (I * (-(Real.log n) : ℝ) * (t : ℂ)) =
        I * (Real.log n : ℝ) * (t : ℂ) := by
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
      ring
    rw [hconj]
    have hexp_eq : Complex.exp ((-b * t ^ 2 : ℝ) : ℂ) =
        Complex.exp (-((b : ℂ)) * (t : ℂ) ^ 2) := by
      congr 1; push_cast; ring
    rw [hexp_eq]
    have hcomb : Complex.exp (I * (-(Real.log m) : ℝ) * (t : ℂ)) *
        Complex.exp (I * (Real.log n : ℝ) * (t : ℂ)) =
        Complex.exp (I * ((Real.log n - Real.log m : ℝ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp (-((b : ℂ)) * (t : ℂ) ^ 2) *
          (a m * Complex.exp (I * (-(Real.log m) : ℝ) * (t : ℂ)) *
            (starRingEnd ℂ (a n) * Complex.exp (I * (Real.log n : ℝ) * (t : ℂ))))
        = (a m * starRingEnd ℂ (a n)) *
            ((Complex.exp (I * (-(Real.log m) : ℝ) * (t : ℂ)) *
              Complex.exp (I * (Real.log n : ℝ) * (t : ℂ))) *
            Complex.exp (-((b : ℂ)) * (t : ℂ) ^ 2)) := by ring
      _ = _ := by rw [hcomb]
  have hval : ∫ t : ℝ, Real.exp (-b * t ^ 2) * ‖S t‖ ^ 2 ≤
      2 * √π * T * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ‖a m‖ * ‖a n‖ * Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) := by
    have hC : ((∫ t : ℝ, Real.exp (-b * t ^ 2) * ‖S t‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (a m * starRingEnd ℂ (a n)) *
          ((2 * √π * T * Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      simp_rw [hquad_eq]
      rw [integral_finsetSum _ fun m hm ↦ integrable_finsetSum _ fun n hn ↦ hterm_int m hm n hn]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [integral_finsetSum _ fun n hn ↦ hterm_int m hm n hn]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [integral_const_mul, gaussian_fourier_eval hTpos (Real.log n - Real.log m)]
    have hre := congrArg Complex.re hC
    simp only [Complex.ofReal_re] at hre
    rw [hre]
    calc (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (a m * starRingEnd ℂ (a n)) *
            ((2 * √π * T * Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) : ℝ) : ℂ)).re
        ≤ ‖∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (a m * starRingEnd ℂ (a n)) *
            ((2 * √π * T *
              Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) : ℝ) : ℂ)‖ :=
          Complex.re_le_norm _
      _ ≤ ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            ‖(a m * starRingEnd ℂ (a n)) *
              ((2 * √π * T *
                Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) : ℝ) : ℂ)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
      _ = 2 * √π * T * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            ‖a m‖ * ‖a n‖ * Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          ring
  have hsymm : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ‖a m‖ * ‖a n‖ * Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) ≤
      (1 + √π * (N : ℝ) / T) * ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 := by
    have ham : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ‖a m‖ * ‖a n‖ * Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) ≤
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) *
            Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) := by
      refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      nlinarith [sq_nonneg (‖a m‖ - ‖a n‖)]
    refine ham.trans ?_
    have hsplit : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) *
            Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) =
        ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 *
          ∑ n ∈ Finset.Icc 1 N, Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) := by
      have h1 : ∀ m n : ℕ, ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) *
          Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) =
          (‖a m‖ ^ 2 / 2) * Real.exp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) +
          (‖a n‖ ^ 2 / 2) *
            Real.exp (-(T ^ 2 * (Real.log m - Real.log n) ^ 2)) := fun m n ↦ by
        rw [show (Real.log m - Real.log n) ^ 2 = (Real.log n - Real.log m) ^ 2 by ring]; ring
      simp_rw [h1, Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := Finset.Icc 1 N) (t := Finset.Icc 1 N)
        (f := fun m n ↦
          (‖a n‖ ^ 2 / 2) * Real.exp (-(T ^ 2 * (Real.log m - Real.log n) ^ 2)))]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.mul_sum]; ring
    rw [hsplit, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    rw [mul_comm (1 + √π * (N : ℝ) / T)]
    exact mul_le_mul_of_nonneg_left (sum_exp_log_diff_sq_le hN hTpos hm) (sq_nonneg _)
  have hconst : Real.exp (1 / 4) * (2 * √π * T * (1 + √π * (N : ℝ) / T)) ≤
      10 * (T + (N : ℝ)) := by
    have hexp4 : Real.exp (1 / 4) ≤ 4 / 3 := by
      have h1 : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4) := by
        linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
      have h2 : (Real.exp (-1 / 4))⁻¹ ≤ (3 / 4)⁻¹ := inv_anti₀ (by norm_num) h1
      rw [← Real.exp_neg, neg_div, neg_neg] at h2
      linarith
    have hsqrt_le : √π ≤ π := by
      have h1 : 1 ≤ π := by linarith [Real.two_le_pi]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hmul : 2 * √π * T * (1 + √π * (N : ℝ) / T) =
        2 * √π * T + 2 * π * (N : ℝ) := by
      have hsq : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
      field_simp [hTpos.ne']
      nlinarith
    rw [hmul]
    have hpi_lt : π < 3.15 := Real.pi_lt_d2
    have hbd1 : 2 * √π * T + 2 * π * (N : ℝ) ≤ 2 * π * (T + (N : ℝ)) := by nlinarith
    calc Real.exp (1 / 4) * (2 * √π * T + 2 * π * (N : ℝ))
        ≤ (4 / 3) * (2 * π * (T + (N : ℝ))) :=
          mul_le_mul hexp4 hbd1 (by positivity) (by norm_num)
      _ ≤ 10 * (T + (N : ℝ)) := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
  calc ∫ t in (-T)..T, ‖S t‖ ^ 2
      ≤ Real.exp (1 / 4) * ∫ t : ℝ, Real.exp (-b * t ^ 2) * ‖S t‖ ^ 2 := hstep1
    _ ≤ Real.exp (1 / 4) * (2 * √π * T * ((1 + √π * (N : ℝ) / T) *
          ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hval.trans (mul_le_mul_of_nonneg_left hsymm (by positivity)))
          (Real.exp_pos _).le
    _ = (Real.exp (1 / 4) * (2 * √π * T * (1 + √π * (N : ℝ) / T))) *
          ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by ring
    _ ≤ 10 * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hconst (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma sobolev_pointwise_unit {F F' G : ℝ → ℝ}
    (hF : Continuous F) (hF' : Continuous F') (hG : Continuous G)
    (hderiv : ∀ t, HasDerivAt F (F' t) t) (hFG : ∀ t, |F' t| ≤ G t) (τ : ℝ) :
    F τ ≤ (∫ t in (τ - 1 / 2)..(τ + 1 / 2), F t) +
      ∫ s in (τ - 1 / 2)..(τ + 1 / 2), G s := by
  have hG_nn : ∀ s, 0 ≤ G s := fun s ↦ (abs_nonneg (F' s)).trans (hFG s)
  have hpt : ∀ t ∈ Set.Icc (τ - 1 / 2) (τ + 1 / 2),
      F τ ≤ F t + ∫ s in (τ - 1 / 2)..(τ + 1 / 2), G s := by
    intro t ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := τ)
      (fun s _ ↦ hderiv s) (hF'.intervalIntegrable _ _)
    have hdiff_le : F τ - F t ≤ ∫ s in (τ - 1 / 2)..(τ + 1 / 2), G s := by
      rw [← hftc]
      rcases le_total t τ with hle | hle
      · have h1 : ∫ s in t..τ, F' s ≤ ∫ s in t..τ, G s :=
          intervalIntegral.integral_mono_on hle (hF'.intervalIntegrable _ _)
            (hG.intervalIntegrable _ _) fun s _ ↦ (le_abs_self _).trans (hFG s)
        refine h1.trans ?_
        rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le (by linarith)]
        exact setIntegral_mono_set (hG.continuousOn.integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self) (Eventually.of_forall hG_nn)
          (Eventually.of_forall fun s hs ↦ ⟨ht.1.trans_lt hs.1, hs.2.trans (by linarith)⟩)
      · rw [intervalIntegral.integral_symm τ t]
        have h1 : -(∫ s in τ..t, F' s) ≤ ∫ s in τ..t, G s := by
          rw [← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_mono_on hle (hF'.neg.intervalIntegrable _ _)
            (hG.intervalIntegrable _ _) fun s _ ↦ (neg_le_abs _).trans (hFG s)
        refine h1.trans ?_
        rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le (by linarith)]
        exact setIntegral_mono_set (hG.continuousOn.integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self) (Eventually.of_forall hG_nn)
          (Eventually.of_forall fun s hs ↦ ⟨(by linarith : τ - 1 / 2 ≤ τ).trans_lt hs.1,
            hs.2.trans ht.2⟩)
    linarith
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ ∫ s in (τ - 1 / 2)..(τ + 1 / 2), G s)
      volume (τ - 1 / 2) (τ + 1 / 2) := intervalIntegrable_const
  calc F τ = ∫ _ in (τ - 1 / 2)..(τ + 1 / 2), F τ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ ∫ t in (τ - 1 / 2)..(τ + 1 / 2), (F t + ∫ s in (τ - 1 / 2)..(τ + 1 / 2), G s) :=
        intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          ((hF.intervalIntegrable _ _).add hint_c) hpt
    _ = (∫ t in (τ - 1 / 2)..(τ + 1 / 2), F t) + ∫ s in (τ - 1 / 2)..(τ + 1 / 2), G s := by
        rw [intervalIntegral.integral_add (hF.intervalIntegrable _ _) hint_c,
          intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma sum_integral_unit_intervals_le (S : Finset ℝ) {A B : ℝ} (hAB : A ≤ B)
    (hsub : ∀ τ ∈ S, A ≤ τ - 1 / 2 ∧ τ + 1 / 2 ≤ B)
    (hsep : (S : Set ℝ).Pairwise (fun t₁ t₂ ↦ 1 ≤ |t₁ - t₂|))
    {w : ℝ → ℝ} (hw_cont : Continuous w) (hw_nn : ∀ t, 0 ≤ w t) :
    ∑ τ ∈ S, ∫ t in (τ - 1 / 2)..(τ + 1 / 2), w t ≤ ∫ t in A..B, w t := by
  set J : ℝ → Set ℝ := fun τ ↦ Set.Ioc (τ - 1 / 2) (τ + 1 / 2)
  have hJ_sub : ∀ τ ∈ S, J τ ⊆ Set.Ioc A B := fun τ hτ t ht ↦
    ⟨(hsub τ hτ).1.trans_lt ht.1, ht.2.trans (hsub τ hτ).2⟩
  have hJ_disj : Pairwise (Function.onFun Disjoint fun x : {τ // τ ∈ S} ↦ J x.1) :=
    fun x y hxy ↦ Set.disjoint_left.mpr fun t htx hty ↦ by
      have hsp : 1 ≤ |x.1 - y.1| := hsep x.2 y.2 (Subtype.coe_ne_coe.mpr hxy)
      rcases le_total x.1 y.1 with hle | hle
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hsp; linarith [htx.2, hty.1]
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hsp; linarith [hty.2, htx.1]
  have hw_AB : IntegrableOn w (Set.Ioc A B) :=
    hw_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have heq : ∑ τ ∈ S, ∫ t in (τ - 1 / 2)..(τ + 1 / 2), w t =
      ∑ x : {τ // τ ∈ S}, ∫ t in J x.1, w t :=
    (Finset.sum_congr rfl fun τ _ ↦ intervalIntegral.integral_of_le (by linarith)).trans
      (Finset.sum_attach S fun τ ↦ ∫ t in J τ, w t).symm
  rw [heq, ← MeasureTheory.integral_iUnion_fintype (fun _ ↦ measurableSet_Ioc) hJ_disj
    (fun x ↦ hw_AB.mono_set (hJ_sub x.1 x.2)), intervalIntegral.integral_of_le hAB]
  exact setIntegral_mono_set hw_AB (Eventually.of_forall hw_nn)
    (Eventually.of_forall fun t ht ↦ by
      rcases Set.mem_iUnion.mp ht with ⟨x, htx⟩; exact hJ_sub x.1 x.2 htx)

private lemma discrete_mv_centered (N : ℕ) (a : ℕ → ℂ) {T : ℝ} (hT : 1 ≤ T) (S : Finset ℝ)
    (hS : ∀ t ∈ S, |t| ≤ T / 2)
    (hsep : (S : Set ℝ).Pairwise (fun t₁ t₂ ↦ 1 ≤ |t₁ - t₂|)) :
    ∑ t ∈ S, ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
      40 * (T + (N : ℝ)) * Real.log ((N : ℝ) + 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  set L : ℝ := Real.log ((N : ℝ) + 2)
  have hL_ge_log2 : Real.log 2 ≤ L :=
    Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hL_gt : (1 / 2 : ℝ) < L := by
    have := Real.log_two_gt_d9
    linarith
  have hL_pos : 0 < L := by linarith
  set a' : ℕ → ℂ := fun n ↦ (-I * ((Real.log n : ℝ) : ℂ)) * a n
  set D : (ℕ → ℂ) → ℝ → ℂ := fun c t ↦
    ∑ n ∈ Finset.Icc 1 N, c n * (n : ℂ) ^ (-(t : ℂ) * I)
  have hD_exp : ∀ (c : ℕ → ℂ) (t : ℝ),
      D c t = ∑ n ∈ Finset.Icc 1 N,
        c n * Complex.exp ((-I * ((Real.log n : ℝ) : ℂ)) * (t : ℂ)) := fun c t ↦ by
    dsimp only [D]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [natCast_cpow_neg_mul_I (Finset.mem_Icc.mp hn).1]
    congr 2; push_cast; ring
  have hD_cont : ∀ c : ℕ → ℂ, Continuous (D c) := fun c ↦ by
    rw [show D c = fun t : ℝ ↦ ∑ n ∈ Finset.Icc 1 N,
        c n * Complex.exp ((-I * ((Real.log n : ℝ) : ℂ)) * (t : ℂ)) from funext (hD_exp c)]
    exact continuous_finsetSum _ fun _ _ ↦ by fun_prop
  have hD_deriv : ∀ t : ℝ, HasDerivAt (D a) (D a' t) t := fun t ↦ by
    rw [show D a = fun τ : ℝ ↦ ∑ n ∈ Finset.Icc 1 N,
        a n * Complex.exp ((-I * ((Real.log n : ℝ) : ℂ)) * (τ : ℂ)) from funext (hD_exp a),
      hD_exp a' t]
    have hterm : ∀ n ∈ Finset.Icc 1 N, HasDerivAt
        (fun τ : ℝ ↦ a n * Complex.exp ((-I * ((Real.log n : ℝ) : ℂ)) * (τ : ℂ)))
        (a' n * Complex.exp ((-I * ((Real.log n : ℝ) : ℂ)) * (t : ℂ))) t := fun n _ ↦ by
      set c₀ : ℂ := -I * ((Real.log n : ℝ) : ℂ)
      have hlin : HasDerivAt (fun τ : ℝ ↦ c₀ * (τ : ℂ)) (c₀ * 1) t :=
        (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c₀
      have hexp : HasDerivAt (fun τ : ℝ ↦ Complex.exp (c₀ * (τ : ℂ)))
          (c₀ * Complex.exp (c₀ * (t : ℂ))) t := by
        simpa [mul_comm] using hlin.cexp
      have hmul := hexp.const_mul (a n)
      have hder : a' n * Complex.exp (c₀ * (t : ℂ)) = a n * (c₀ * Complex.exp (c₀ * (t : ℂ))) := by
        dsimp only [a', c₀]; ring
      rw [hder]
      exact hmul
    simpa [Finset.sum_fn] using HasDerivAt.sum hterm
  set F : ℝ → ℝ := fun t ↦ ‖D a t‖ ^ 2
  set F' : ℝ → ℝ := fun t ↦ 2 * (D a' t * starRingEnd ℂ (D a t)).re
  set Gf : ℝ → ℝ := fun t ↦ L * ‖D a t‖ ^ 2 + L⁻¹ * ‖D a' t‖ ^ 2
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t ↦ by
    have hEq : F = fun τ : ℝ ↦ (D a τ * starRingEnd ℂ (D a τ)).re := funext fun τ ↦ by
      dsimp only [F]; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hEq]
    have hd1 := hD_deriv t
    have hd2 : HasDerivAt (fun τ : ℝ ↦ starRingEnd ℂ (D a τ))
        (starRingEnd ℂ (D a' t)) t :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hd1
    have hprod := hd1.mul hd2
    have hre : HasDerivAt (fun τ : ℝ ↦ (D a τ * starRingEnd ℂ (D a τ)).re)
        ((D a' t * starRingEnd ℂ (D a t) + D a t * starRingEnd ℂ (D a' t)).re) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hprod
    have heq_d : (D a' t * starRingEnd ℂ (D a t) + D a t * starRingEnd ℂ (D a' t)).re =
        F' t := by
      dsimp only [F']
      rw [Complex.add_re]
      have hsym : (D a t * starRingEnd ℂ (D a' t)).re =
          (D a' t * starRingEnd ℂ (D a t)).re := by
        rw [← Complex.conj_re (D a t * starRingEnd ℂ (D a' t)), map_mul,
          RingHomCompTriple.comp_apply, RingHom.id_apply]
        simp [mul_comm]
      linarith
    rwa [heq_d] at hre
  have hFG : ∀ t : ℝ, |F' t| ≤ Gf t := fun t ↦ by
    dsimp only [F']
    have h1 : |2 * (D a' t * starRingEnd ℂ (D a t)).re| ≤ 2 * ‖D a' t‖ * ‖D a t‖ := by
      rw [abs_mul, abs_of_pos zero_lt_two]
      calc 2 * |(D a' t * starRingEnd ℂ (D a t)).re|
          ≤ 2 * ‖D a' t * starRingEnd ℂ (D a t)‖ :=
            mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) zero_le_two
        _ = 2 * ‖D a' t‖ * ‖D a t‖ := by rw [norm_mul, Complex.norm_conj, mul_assoc]
    have hsq : 2 * ‖D a' t‖ * ‖D a t‖ * L ≤ L ^ 2 * ‖D a t‖ ^ 2 + ‖D a' t‖ ^ 2 := by
      nlinarith [sq_nonneg (L * ‖D a t‖ - ‖D a' t‖)]
    have hdiv : 2 * ‖D a' t‖ * ‖D a t‖ ≤ (L ^ 2 * ‖D a t‖ ^ 2 + ‖D a' t‖ ^ 2) / L :=
      (le_div_iff₀ hL_pos).mpr hsq
    have heq : (L ^ 2 * ‖D a t‖ ^ 2 + ‖D a' t‖ ^ 2) / L = Gf t := by
      dsimp only [Gf]; field_simp [hL_pos.ne']
    linarith
  have hF_cont : Continuous F := (continuous_pow 2).comp (hD_cont a).norm
  have hF'_cont : Continuous F' := by
    dsimp only [F']
    exact continuous_const.mul (Complex.continuous_re.comp ((hD_cont a').mul
      (Complex.continuous_conj.comp (hD_cont a))))
  have hG_cont : Continuous Gf :=
    (continuous_const.mul ((continuous_pow 2).comp (hD_cont a).norm)).add
      (continuous_const.mul ((continuous_pow 2).comp (hD_cont a').norm))
  set T₁ : ℝ := (T + 1) / 2
  have hT₁_ge : 1 ≤ T₁ := by dsimp only [T₁]; linarith
  have hT₁_le : T₁ ≤ T := by dsimp only [T₁]; linarith
  have hsob_sum : ∑ τ ∈ S, F τ ≤
      (∫ t in (-T₁)..T₁, F t) + ∫ t in (-T₁)..T₁, Gf t := by
    have hsub : ∀ τ ∈ S, -T₁ ≤ τ - 1 / 2 ∧ τ + 1 / 2 ≤ T₁ := fun τ hτ ↦ by
      have := abs_le.mp (hS τ hτ); dsimp only [T₁]; exact ⟨by linarith, by linarith⟩
    calc ∑ τ ∈ S, F τ
        ≤ ∑ τ ∈ S, ((∫ t in (τ - 1 / 2)..(τ + 1 / 2), F t) +
            ∫ s in (τ - 1 / 2)..(τ + 1 / 2), Gf s) :=
          Finset.sum_le_sum fun τ _ ↦ sobolev_pointwise_unit hF_cont hF'_cont hG_cont
            hF_deriv hFG τ
      _ = (∑ τ ∈ S, ∫ t in (τ - 1 / 2)..(τ + 1 / 2), F t) +
            ∑ τ ∈ S, ∫ s in (τ - 1 / 2)..(τ + 1 / 2), Gf s := Finset.sum_add_distrib
      _ ≤ (∫ t in (-T₁)..T₁, F t) + ∫ t in (-T₁)..T₁, Gf t :=
          add_le_add (sum_integral_unit_intervals_le S (by linarith) hsub hsep hF_cont
            fun _ ↦ sq_nonneg _)
            (sum_integral_unit_intervals_le S (by linarith) hsub hsep hG_cont
              fun _ ↦ add_nonneg (mul_nonneg hL_pos.le (sq_nonneg _))
                (mul_nonneg (inv_nonneg.mpr hL_pos.le) (sq_nonneg _)))
  have hG_int : ∫ t in (-T₁)..T₁, Gf t =
      L * (∫ t in (-T₁)..T₁, ‖D a t‖ ^ 2) +
        L⁻¹ * (∫ t in (-T₁)..T₁, ‖D a' t‖ ^ 2) := by
    have hcont1 : Continuous (fun t : ℝ ↦ L * ‖D a t‖ ^ 2) :=
      continuous_const.mul ((continuous_pow 2).comp (hD_cont a).norm)
    have hcont2 : Continuous (fun t : ℝ ↦ L⁻¹ * ‖D a' t‖ ^ 2) :=
      continuous_const.mul ((continuous_pow 2).comp (hD_cont a').norm)
    dsimp only [Gf]
    rw [intervalIntegral.integral_add (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have ha'_le : ∑ n ∈ Finset.Icc 1 N, ‖a' n‖ ^ 2 ≤
      L ^ 2 * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn_mem := Finset.mem_Icc.mp hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_mem.1
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr hn_mem.1)
    have hlog_le : Real.log n ≤ L :=
      Real.log_le_log hn_pos (by linarith [Nat.cast_le (α := ℝ).mpr hn_mem.2])
    have hna : ‖a' n‖ = Real.log n * ‖a n‖ := by
      dsimp only [a']
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hlog_nn]
    rw [hna, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlog_nn hlog_le 2) (sq_nonneg _)
  set Q : ℝ := ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hI0 : ∫ t in (-T₁)..T₁, ‖D a t‖ ^ 2 ≤ 10 * (T + (N : ℝ)) * Q := by
    refine (integral_norm_dirichletSum_sq_le N a hT₁_ge).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hQ_nn
  have hI1 : ∫ t in (-T₁)..T₁, ‖D a' t‖ ^ 2 ≤ 10 * (T + (N : ℝ)) * (L ^ 2 * Q) := by
    refine (integral_norm_dirichletSum_sq_le N a' hT₁_ge).trans ?_
    refine (mul_le_mul_of_nonneg_left ha'_le (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (sq_nonneg _) hQ_nn)
  have hcomb : (1 + L) * (10 * (T + (N : ℝ)) * Q) +
      L⁻¹ * (10 * (T + (N : ℝ)) * (L ^ 2 * Q)) =
      (1 + 2 * L) * (10 * (T + (N : ℝ)) * Q) := by
    field_simp [hL_pos.ne']; ring
  calc ∑ t ∈ S, ‖D a t‖ ^ 2
      ≤ (∫ t in (-T₁)..T₁, F t) + ∫ t in (-T₁)..T₁, Gf t := hsob_sum
    _ = (1 + L) * (∫ t in (-T₁)..T₁, ‖D a t‖ ^ 2) +
          L⁻¹ * (∫ t in (-T₁)..T₁, ‖D a' t‖ ^ 2) := by
        rw [hG_int]; dsimp only [F]; ring
    _ ≤ (1 + L) * (10 * (T + (N : ℝ)) * Q) +
          L⁻¹ * (10 * (T + (N : ℝ)) * (L ^ 2 * Q)) :=
        add_le_add (mul_le_mul_of_nonneg_left hI0 (by linarith))
          (mul_le_mul_of_nonneg_left hI1 (inv_nonneg.mpr hL_pos.le))
    _ = (1 + 2 * L) * (10 * (T + (N : ℝ)) * Q) := hcomb
    _ ≤ (4 * L) * (10 * (T + (N : ℝ)) * Q) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 40 * (T + (N : ℝ)) * L * Q := by ring

end DirichletMeanValueH4

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H1_R1.H4 := by
  classical
  refine ⟨40, by norm_num, fun N b T₀ T P hT hP hsep ↦ ?_⟩
  set m₀ : ℝ := T₀ + T / 2
  set S : Finset ℝ := P.image (fun x ↦ x - m₀)
  set a : ℕ → ℂ := fun n ↦ b n * (n : ℂ) ^ (-(Complex.I * (m₀ : ℂ)))
  have hinj : Set.InjOn (fun x : ℝ ↦ x - m₀) P := fun x _ y _ hxy ↦ by linarith
  have hS : ∀ t ∈ S, |t| ≤ T / 2 := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨h1, h2⟩ := hP x hx
    dsimp only [m₀]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsepS : (S : Set ℝ).Pairwise (fun t₁ t₂ ↦ 1 ≤ |t₁ - t₂|) := by
    intro t₁ ht₁ t₂ ht₂ hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht₁)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht₂)
    have hxy : x ≠ y := fun h ↦ hne (h ▸ rfl)
    simpa only [sub_sub_sub_cancel_right] using hsep x hx y hy hxy
  have hsum_eq :
      ∑ x ∈ P, ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(Complex.I * (x : ℂ)))‖ ^ 2 =
        ∑ t ∈ S, ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 := by
    symm
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 2
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
    dsimp only [a]
    rw [mul_assoc, ← Complex.cpow_add _ _ hn_ne]
    congr 2
    push_cast
    ring
  have hnorm_eq : ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 = ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    dsimp only [a]
    rw [norm_mul, show -(Complex.I * (m₀ : ℂ)) = -(m₀ : ℂ) * Complex.I by ring,
      DirichletMeanValueH4.norm_natCast_cpow_neg_mul_I hn1 m₀, mul_one]
  rw [hsum_eq, ← hnorm_eq]
  exact DirichletMeanValueH4.discrete_mv_centered N a hT S hS hsepS
