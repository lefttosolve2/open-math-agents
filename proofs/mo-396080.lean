import OMAStatements.S_mo_396080
import Mathlib

open Set Filter Function MeasureTheory Complex
open scoped Topology BigOperators Polynomial ComplexConjugate

namespace OMA.X_mo_396080

open OMA.S_mo_396080

noncomputable def tau : ℝ := 2 * Real.pi

lemma tau_pos : 0 < tau := by unfold tau; positivity

noncomputable def wave (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)

lemma wave_continuous (k : ℤ) : Continuous (wave k) := by
  unfold wave
  fun_prop

@[simp] lemma wave_norm (k : ℤ) (t : ℝ) : ‖wave k t‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

lemma wave_add (i j : ℤ) (t : ℝ) : wave (i+j) t = wave i t * wave j t := by
  rw [wave, Int.cast_add, add_mul, add_mul, Complex.exp_add]
  rfl

lemma wave_pow (n : ℕ) (t : ℝ) : wave 1 t ^ n = wave (n : ℤ) t := by
  rw [wave, wave, ← Complex.exp_nat_mul]
  simp [mul_assoc]

lemma wave_conj (k : ℤ) (t : ℝ) : conj (wave k t) = wave (-k) t := by
  rw [wave, wave, ← Complex.exp_conj]
  simp [mul_neg, neg_mul]

lemma integral_wave (k : ℤ) :
    (∫ t in (0 : ℝ)..tau, wave k t) = if k = 0 then (tau : ℂ) else 0 := by
  by_cases h : k = 0
  · subst k
    simp [wave]
  · rw [if_neg h]
    have h' : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    have he : wave k = fun t : ℝ => ((k : ℂ) * Complex.I * t).exp := by
      ext t
      unfold wave
      congr 1
      ring
    rw [he, integral_exp_mul_complex h']
    have hr : Complex.exp ((k : ℂ) * Complex.I * (tau : ℂ)) = 1 := by
      rw [show (k : ℂ) * Complex.I * (tau : ℂ) = k * (2 * Real.pi * Complex.I) by
        unfold tau
        push_cast
        ring, Complex.exp_int_mul_two_pi_mul_I]
    simp [hr]

noncomputable def moment (f : ℝ → ℂ) (k : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..tau, f t * wave (-(k : ℤ)) t

lemma series_continuous {a : ℕ → ℂ} {f : ℝ → ℂ} (ha : Summable a)
    (hf : ∀ t, HasSum (fun n => a n * wave (n : ℤ) t) (f t)) : Continuous f := by
  have he : f = fun t => ∑' n, a n * wave (n : ℤ) t := funext fun t => (hf t).tsum_eq.symm
  rw [he]
  exact continuous_tsum (fun n => continuous_const.mul (wave_continuous _)) ha.norm
    (fun n t => by simp)

lemma moment_series {a : ℕ → ℂ} {f : ℝ → ℂ} (ha : Summable a)
    (hf : ∀ t, HasSum (fun n => a n * wave (n : ℤ) t) (f t)) (k : ℕ) :
    moment f k = (tau : ℂ) * a k := by
  have hs (t : ℝ) : HasSum (fun n => a n * wave ((n : ℤ) - k) t) (f t * wave (-(k : ℤ)) t) := by
    simpa only [sub_eq_add_neg, wave_add, mul_assoc] using (hf t).mul_right (wave (-(k : ℤ)) t)
  have hi := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := (0 : ℝ)) (b := tau) (μ := volume)
    (F := fun n t => a n * wave ((n : ℤ)-k) t)
    (f := fun t => f t * wave (-(k : ℤ)) t)
    (fun n _ => ‖a n‖)
    (fun n => (continuous_const.mul (wave_continuous _)).aestronglyMeasurable)
    (fun n => ae_of_all _ fun t _ => by simp)
    (ae_of_all _ fun _ _ => ha.norm)
    intervalIntegrable_const
    (ae_of_all _ fun t _ => hs t)
  have he (n : ℕ) : (∫ t in (0 : ℝ)..tau, a n * wave ((n : ℤ)-k) t) =
      if n = k then (tau : ℂ) * a k else 0 := by
    rw [intervalIntegral.integral_const_mul, integral_wave]
    simp only [sub_eq_zero]
    by_cases h : n = k
    · subst h
      simp [mul_comm]
    · have h' : (n : ℤ) ≠ (k : ℤ) := by exact_mod_cast h
      simp [h, h']
  simp_rw [he] at hi
  exact hi.unique (hasSum_ite_eq k ((tau : ℂ) * a k))

lemma moment_norm_le {f : ℝ → ℂ} {g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ t, ‖f t‖ ≤ g t) (k : ℕ) :
    ‖moment f k‖ ≤ ∫ t in (0 : ℝ)..tau, g t := by
  unfold moment
  apply (intervalIntegral.norm_integral_le_integral_norm tau_pos.le).trans
  apply intervalIntegral.integral_mono_on tau_pos.le
    ((hf.mul (wave_continuous _)).norm.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  intro t _
  simpa [norm_mul] using hfg t

lemma coefficient_bound {a : ℕ → ℂ} {f : ℝ → ℂ} (ha : Summable a)
    (hf : ∀ t, HasSum (fun n => a n * wave (n : ℤ) t) (f t)) (k : ℕ)
    (C : ℝ) (hC : ∀ t, ‖f t‖ ≤ C) : ‖a k‖ ≤ C := by
  have h := moment_norm_le (series_continuous ha hf) continuous_const hC k
  rw [moment_series ha hf, norm_mul, Complex.norm_real, Real.norm_of_nonneg tau_pos.le,
    intervalIntegral.integral_const] at h
  simp only [sub_zero, smul_eq_mul] at h
  exact (mul_le_mul_iff_right₀ tau_pos).mp h

lemma hasSum_poly (P : ℂ[X]) (w : ℂ) :
    HasSum (fun n => P.coeff n * w^n) (P.eval w) := by
  rw [P.eval_eq_sum_range]
  exact hasSum_sum_of_ne_finset_zero (fun n hn => by
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hn), zero_mul])

lemma hasSum_mul_poly {a : ℕ → ℂ} {A w : ℂ} (ha : HasSum (fun n => a n * w^n) A)
    (P : ℂ[X]) : HasSum (fun n => (∑ j ∈ Finset.range (n+1), a j * P.coeff (n-j)) * w^n)
      (A * P.eval w) := by
  have hp := hasSum_poly P w
  have h := hasSum_sum_range_mul_of_summable_norm ha.summable.norm hp.summable.norm
  rw [ha.tsum_eq, hp.tsum_eq] at h
  refine h.congr_fun fun n => ?_
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show w^n = w^j*w^(n-j) by rw [← pow_add, Nat.add_sub_of_le hle]]
  ring

noncomputable def weights : Fin 6 → ℝ := ![1, 1/2, 3/8, 5/16, 35/128, 63/256]

noncomputable def P : ℂ[X] :=
  Polynomial.ofFn 6 (fun i => (weights i : ℂ))

lemma P_coeff (i : ℕ) (hi : i < 6) : P.coeff i = (weights ⟨i, hi⟩ : ℂ) :=
  Polynomial.ofFn_coeff_eq_val_of_lt _ hi

lemma eval_P (w : ℂ) : P.eval w = ∑ i : Fin 6, (weights i : ℂ) * w^(i : ℕ) := by
  rw [P, Polynomial.ofFn_eq_sum_monomial]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial]

lemma P_sq_coeff (i : ℕ) (hi : i ≤ 5) : (P^2).coeff i = 1 := by
  rw [pow_two, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  interval_cases i <;> norm_num [Finset.sum_range_succ, P, Polynomial.ofFn_coeff_eq_val_of_lt, weights]

lemma P_energy : (∫ t in (0 : ℝ)..tau, ‖P.eval (wave 1 t)‖^2) =
    tau * (106405/65536) := by
  let z (t : ℝ) : ℂ := P.eval (wave 1 t)
  have hZ : Continuous z := P.continuous.comp (wave_continuous _)
  have he (t : ℝ) : (‖z t‖ ^ 2 : ℝ) = RCLike.re (z t * conj (z t)) := by
    rw [Complex.mul_conj, RCLike.re_to_complex, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  change (∫ t in (0 : ℝ)..tau, ‖z t‖^2) = _
  simp_rw [he]
  have hR : IntervalIntegrable (fun t => z t * conj (z t)) volume 0 tau :=
    (hZ.mul (Complex.continuous_conj.comp hZ)).intervalIntegrable _ _
  rw [intervalIntegral.intervalIntegral_re hR]
  have hp (t : ℝ) : z t = ∑ i : Fin 6, (weights i : ℂ) * wave (i : ℕ) t := by
    simp [z, eval_P, wave_pow]
  let term (i j : Fin 6) (t : ℝ) := ((weights i * weights j : ℝ) : ℂ) *
    wave ((i : ℕ) - (j : ℕ) : ℤ) t
  have hq (t : ℝ) : z t * conj (z t) = ∑ i : Fin 6, ∑ j : Fin 6, term i j t := by
    rw [hp, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [term]
    rw [map_mul, Complex.conj_ofReal, wave_conj, sub_eq_add_neg, wave_add, Complex.ofReal_mul]
    ring
  have hterm (i j : Fin 6) : Continuous (term i j) :=
    continuous_const.mul (wave_continuous _)
  have hq' (i j : Fin 6) : (∫ t in (0 : ℝ)..tau, term i j t) =
      if i = j then (tau : ℂ) * ((weights i * weights i : ℝ) : ℂ) else 0 := by
    rw [show term i j = (fun t => ((weights i * weights j : ℝ) : ℂ) *
      wave ((i : ℕ) - (j : ℕ) : ℤ) t) by rfl, intervalIntegral.integral_const_mul, integral_wave]
    simp only [sub_eq_zero]
    by_cases h : i = j
    · subst j
      simp [mul_comm]
    · have hn : ((i : ℕ) : ℤ) ≠ ((j : ℕ) : ℤ) := fun hh => h (Fin.ext (by exact_mod_cast hh))
      simp [h, hn]
  have hint : (∫ t in (0 : ℝ)..tau, z t * conj (z t)) =
      ∑ i : Fin 6, (tau : ℂ) * ((weights i * weights i : ℝ) : ℂ) := by
    simp_rw [hq]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_finsetSum (fun j _ => (hterm i j).intervalIntegrable _ _)]
      simp_rw [hq']
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    · intro i _
      exact (continuous_finsetSum _ fun j _ => hterm i j).intervalIntegrable _ _
  rw [hint, ← Finset.mul_sum]
  norm_num [Fin.sum_univ_succ, weights, RCLike.re_to_complex, Complex.mul_re]

noncomputable abbrev cutoff : ℝ := 43/8

lemma floor_cutoff : ⌊cutoff⌋₊ = 5 := by norm_num [Nat.floor_eq_iff, cutoff]

lemma admissible_upper {c : ℕ → ℂ} (hc : Admissible c) {z : ℂ} (hz : z ∈ disk) :
    ‖trunc cutoff c z‖ ≤ 106405/65536 := by
  obtain ⟨f, _, hf⟩ := hc
  let a (n : ℕ) := c n * z^n
  let b (n : ℕ) := ∑ j ∈ Finset.range (n+1), a j * (P^2).coeff (n-j)
  let F (t : ℝ) := f (z * wave 1 t) * (P.eval (wave 1 t))^2
  have ha : Summable a := (hf z hz).2.summable
  have hb : Summable b := by
    have hs : HasSum (fun n => a n * (1 : ℂ)^n) (f z) := by
      simpa [a] using (hf z hz).2
    simpa only [b, one_pow, mul_one] using (hasSum_mul_poly hs (P^2)).summable
  have hF (t : ℝ) : HasSum (fun n => b n * wave (n : ℤ) t) (F t) := by
    have ht : z * wave 1 t ∈ disk := by
      change ‖z * wave 1 t‖ < 1
      simpa [norm_mul, disk] using hz
    have hs : HasSum (fun n => a n * (wave 1 t)^n) (f (z * wave 1 t)) := by
      simpa only [a, mul_pow, mul_assoc] using (hf _ ht).2
    have hm := hasSum_mul_poly hs (P^2)
    rw [show (P^2).eval (wave 1 t) = (P.eval (wave 1 t))^2 by simp] at hm
    simpa only [F, b, wave_pow] using hm
  have hFb (t : ℝ) : ‖F t‖ ≤ ‖P.eval (wave 1 t)‖^2 := by
    have ht : z * wave 1 t ∈ disk := by
      change ‖z * wave 1 t‖ < 1
      simpa [norm_mul, disk] using hz
    simp only [F, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (hf _ ht).1
  have hh := moment_norm_le (series_continuous hb hF)
    (((P.continuous.comp (wave_continuous 1)).norm).pow 2) hFb 5
  change ‖moment F 5‖ ≤ (∫ t in (0 : ℝ)..tau, ‖P.eval (wave 1 t)‖^2) at hh
  rw [moment_series hb hF, norm_mul, Complex.norm_real, Real.norm_of_nonneg tau_pos.le, P_energy] at hh
  have hkey : b 5 = trunc cutoff c z := by
    rw [trunc, floor_cutoff]
    apply Finset.sum_congr rfl
    intro j hj
    rw [P_sq_coeff _ (Nat.sub_le _ _), mul_one]
  exact hkey ▸ (mul_le_mul_iff_right₀ tau_pos).mp hh

lemma disk_coeff_bound {a : ℕ → ℂ} {f : ℂ → ℂ} (C : ℝ)
    (h : ∀ z ∈ disk, ‖f z‖ ≤ C ∧ HasSum (fun n => a n * z^n) (f z)) (k : ℕ) :
    ‖a k‖ ≤ C * 2^k := by
  let r : ℂ := 1/2
  have hr : r ∈ disk := by
    change ‖r‖ < 1
    unfold r
    norm_num
  have hrn : ‖r‖ = (1/2 : ℝ) := by dsimp [r]; norm_num
  have ht (t : ℝ) : r * wave 1 t ∈ disk := by
    change ‖r * wave 1 t‖ < 1
    simpa [norm_mul, disk] using hr
  have ha : Summable (fun n => a n * r^n) := (h r hr).2.summable
  have hs (t : ℝ) : HasSum (fun n => (a n * r^n) * wave (n : ℤ) t) (f (r * wave 1 t)) := by
    simpa only [mul_pow, mul_assoc, wave_pow] using (h _ (ht t)).2
  have hk := coefficient_bound ha hs k C (fun t => (h _ (ht t)).1)
  rw [norm_mul, norm_pow, hrn, one_div, inv_pow] at hk
  exact (mul_inv_le_iff₀ (by positivity : 0 < (2 : ℝ)^k)).mp hk

lemma bidisk_coeff_bound {c : ℕ × ℕ → ℂ} (hc : Admissible₂ c) (i j : ℕ) :
    ‖c (i,j)‖ ≤ 2^j * 2^i := by
  obtain ⟨f, _, hf⟩ := hc
  let g (j : ℕ) (z : ℂ) := ∑' i, c (i,j) * z^i
  have hrow (z : ℂ) (hz : z ∈ disk) (j : ℕ) : HasSum (fun i => c (i,j) * z^i) (g j z) := by
    have hr : (1/2 : ℂ) ∈ disk := by change ‖(1/2 : ℂ)‖ < 1; norm_num
    have h := ((hf (z,1/2) ⟨hz,hr⟩).2.summable.prod_symm.prod_factor j)
    apply Summable.hasSum
    apply (summable_mul_right_iff (a := (1/2 : ℂ)^j) (by norm_num : (1/2:ℂ)^j ≠ 0)).mp
    exact h
  have hcol (z : ℂ) (hz : z ∈ disk) (w : ℂ) (hw : w ∈ disk) :
      HasSum (fun j => g j z * w^j) (f (z,w)) := by
    have hs : HasSum (fun p : ℕ × ℕ => c (p.2,p.1) * z^p.2 * w^p.1) (f (z,w)) :=
      (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr (hf (z,w) ⟨hz,hw⟩).2
    exact hs.prod_fiberwise fun j => (hrow z hz j).mul_right (w^j)
  have hgb (z : ℂ) (hz : z ∈ disk) : ‖g j z‖ ≤ (2:ℝ)^j := by
    simpa using disk_coeff_bound (a := fun l => g l z) (f := fun w => f (z,w)) 1
      (fun w hw => ⟨(hf (z,w) ⟨hz,hw⟩).1, hcol z hz w hw⟩) j
  exact disk_coeff_bound (f := g j) _ (fun z hz => ⟨hgb z hz,hrow z hz j⟩) i

lemma bidisk_bdd (a b x : ℝ) :
    BddAbove {r : ℝ | ∃ (c : ℕ × ℕ → ℂ) (p : ℂ × ℂ),
      Admissible₂ c ∧ p ∈ bidisk ∧ r = ‖trunc₂ a b x c p‖} := by
  classical
  let R := Finset.range (⌊x⌋₊ + 1)
  let J := (R ×ˢ R).filter (fun ij => a*(ij.1 : ℝ) + b*(ij.2 : ℝ) ≤ x)
  refine ⟨∑ ij ∈ J, (2:ℝ)^ij.2 * 2^ij.1, ?_⟩
  rintro _ ⟨c, p, hc, hp, rfl⟩
  change ‖∑ ij ∈ J, c ij * p.1^ij.1 * p.2^ij.2‖ ≤ _
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro ij _
  change ‖p.1‖ < 1 ∧ ‖p.2‖ < 1 at hp
  simp only [norm_mul, norm_pow]
  calc
    _ ≤ ‖c ij‖ * ‖p.1‖ ^ ij.1 := mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (norm_nonneg _) hp.2.le)
    _ ≤ ‖c ij‖ := mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hp.1.le)
    _ ≤ _ := bidisk_coeff_bound hc ij.1 ij.2

lemma P_eval_explicit (z : ℂ) :
    P.eval z = 1+z/2+(3/8)*z^2+(5/16)*z^3+(35/128)*z^4+(63/256)*z^5 := by
  rw [eval_P]
  norm_num [Fin.sum_univ_succ, weights]
  <;> ring

lemma P_ne_zero_on_closed {z : ℂ} (hz : ‖z‖ ≤ 1) : P.eval z ≠ 0 := by
  by_cases h : z = 1
  · subst z
    rw [P_eval_explicit]
    norm_num
  have hpow (n : ℕ) : (z^n).re ≤ 1 :=
    (Complex.re_le_norm _).trans (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz)
  have hlt : z.re < 1 := by
    apply lt_of_le_of_ne ((Complex.re_le_norm _).trans hz)
    intro he
    have hn : z.im ^ 2 ≤ 0 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg z) hz 2
      rw [Complex.sq_norm, Complex.normSq_apply, he] at hsq
      nlinarith
    have hi : z.im = 0 := by nlinarith
    exact h (Complex.ext (by simpa using he) (by simpa using hi))
  have he : (1-z) * P.eval z =
      1 - ((1/2)*z+(1/8)*z^2+(1/16)*z^3+(5/128)*z^4+(7/256)*z^5+(63/256)*z^6) := by
    rw [P_eval_explicit]
    ring
  have hs : 0 < ((1-z)*P.eval z).re := by
    rw [he]
    norm_num [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.div_re, Complex.div_im]
    nlinarith [hpow 2, hpow 3, hpow 4, hpow 5, hpow 6]
  intro hz'
  simp [hz'] at hs

noncomputable def reflected (z : ℂ) : ℂ :=
    63/256+(35/128)*z+(5/16)*z^2+(3/8)*z^3+z^4/2+z^5

lemma reflected_on_circle {z : ℂ} (hz : ‖z‖ = 1) :
    reflected z = z^5 * conj (P.eval z) := by
  have hu : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp
  have hpow (i : ℕ) (hi : i ≤ 5) : z^5 * (conj z)^i = z^(5-i) := by
    calc
      _ = z^(5-i) * z^i * (conj z)^i := by rw [← pow_add, Nat.sub_add_cancel hi]
      _ = z^(5-i) * (z * conj z)^i := by rw [mul_pow, mul_assoc]
      _ = _ := by simp [hu]
  rw [eval_P, map_sum, Finset.mul_sum]
  simp only [map_mul, map_pow, Complex.conj_ofReal]
  conv_rhs =>
    arg 2
    ext i
    rw [mul_left_comm, hpow _ (Nat.le_of_lt_succ i.isLt)]
  norm_num [reflected, Fin.sum_univ_succ, weights]
  <;> ring

noncomputable def extremal (z : ℂ) : ℂ := reflected z / P.eval z

lemma extremal_analytic : AnalyticOnNhd ℂ extremal (Metric.closedBall 0 1) := by
  intro z hz
  apply AnalyticAt.div
  · unfold reflected
    fun_prop
  · exact (AnalyticOnNhd.eval_polynomial P) z (mem_univ z)
  · apply P_ne_zero_on_closed
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz

lemma norm_extremal {z : ℂ} (hz : z ∈ disk) : ‖extremal z‖ ≤ 1 := by
  have hsub : Metric.ball (0 : ℂ) 1 ⊆ Metric.closedBall 0 1 := Metric.ball_subset_closedBall
  have hdiff : DiffContOnCl ℂ extremal (Metric.ball 0 1) := by
    refine ⟨extremal_analytic.differentiableOn.mono hsub, ?_⟩
    exact extremal_analytic.continuousOn.mono (closure_minimal hsub Metric.isClosed_closedBall)
  apply Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdiff
  · intro w hw
    have h := Metric.frontier_ball_subset_sphere hw
    have hw' : ‖w‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using h
    rw [extremal, reflected_on_circle hw', norm_div, norm_mul, norm_pow, hw',
      one_pow, one_mul, Complex.norm_conj]
    exact div_self_le_one _
  · exact subset_closure (by simpa only [disk, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right] using hz)

noncomputable def extHead : Fin 6 → ℝ :=
  ![63/256, 77/512, 297/2048, 693/4096, 8085/32768, 43659/65536]

noncomputable def extTail (z : ℂ) : ℂ :=
  (-(72765/131072)-(6699/16384)*z-(1330791/4194304)*z^2-
    (509355/2097152)*z^3-(2750517/16777216)*z^4) / P.eval z

lemma extTail_analytic : AnalyticOnNhd ℂ extTail (Metric.ball 0 1) := by
  intro z hz
  apply AnalyticAt.div
  · fun_prop
  · exact (AnalyticOnNhd.eval_polynomial P) z (mem_univ z)
  · apply P_ne_zero_on_closed
    have hz' : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right, disk, Set.mem_ofPred_eq] using hz
    exact hz'.le

noncomputable def extCoeff (n : ℕ) : ℂ :=
  if h : n < 6 then (extHead ⟨n,h⟩ : ℂ)
  else iteratedDeriv (n-6) extTail 0 / ((n-6).factorial : ℂ)

lemma ext_split {z : ℂ} (hz : z ∈ disk) :
    extremal z = (∑ i : Fin 6, (extHead i : ℂ) * z^(i : ℕ)) + z^6 * extTail z := by
  have hP : P.eval z ≠ 0 := P_ne_zero_on_closed (show ‖z‖ < 1 from hz).le
  rw [extremal, extTail]
  field_simp [hP]
  rw [P_eval_explicit]
  norm_num [reflected, Fin.sum_univ_succ, extHead]
  <;> ring

lemma ext_series {z : ℂ} (hz : z ∈ disk) :
    HasSum (fun n => extCoeff n * z^n) (extremal z) := by
  have hz' : z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa only [Metric.mem_ball, dist_zero_right, disk, Set.mem_ofPred_eq] using hz
  rw [ext_split hz]
  apply (hasSum_nat_add_iff' 6).mp
  have ht : HasSum (fun n => (iteratedDeriv n extTail 0 / (n.factorial : ℂ)) * z^n) (extTail z) := by
    refine (Complex.hasSum_taylorSeries_on_ball extTail_analytic.differentiableOn hz').congr_fun ?_
    intro n
    simp only [sub_zero, smul_eq_mul, div_eq_mul_inv]
    ring
  have ht' : HasSum (fun n => extCoeff (n+6) * z^(n+6)) (z^6 * extTail z) := by
    refine (ht.mul_left (z^6)).congr_fun fun n => ?_
    have hn : ¬ n+6 < 6 := by omega
    simp only [extCoeff, dif_neg hn, Nat.add_sub_cancel, pow_add]
    ring
  have he : (∑ i ∈ Finset.range 6, extCoeff i * z^i) =
      ∑ i : Fin 6, (extHead i : ℂ) * z^(i : ℕ) := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl (fun i _ => by simp [extCoeff, i.isLt])
  rw [he, add_comm, add_sub_cancel_right]
  exact ht'

noncomputable abbrev beta : ℝ := 1999/2000

noncomputable def mobius (w : ℂ) : ℂ := ((beta : ℂ) + w) / (1 + (beta : ℂ)*w)

lemma mobius_denom {w : ℂ} (hw : w ∈ disk) : 1 + (beta : ℂ)*w ≠ 0 := by
  have h : ‖(beta : ℂ)*w‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num [beta])]
    exact mul_lt_one_of_nonneg_of_lt_one_left (by norm_num [beta]) (by norm_num [beta])
      (show ‖w‖ < 1 from hw).le
  intro he
  have hz : (beta : ℂ)*w = -1 := eq_neg_of_add_eq_zero_right he
  rw [hz, norm_neg, norm_one] at h
  exact (lt_irrefl _ h)

lemma mobius_analytic : AnalyticOnNhd ℂ mobius disk := by
  intro w hw
  unfold mobius
  apply AnalyticAt.div
  · fun_prop
  · fun_prop
  · exact mobius_denom hw

lemma norm_mobius {w : ℂ} (hw : w ∈ disk) : ‖mobius w‖ ≤ 1 := by
  have h : ‖w‖ ≤ 1 := (show ‖w‖ < 1 from hw).le
  have he : Complex.normSq (1+(beta : ℂ)*w) -
      Complex.normSq ((beta : ℂ)+w) = (1-beta^2)*(1-Complex.normSq w) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
    ring
  have hb : 0 ≤ 1-beta^2 := by norm_num [beta]
  have hsq : 0 ≤ 1-Complex.normSq w := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [pow_le_pow_left₀ (norm_nonneg w) h 2]
  have hle := mul_nonneg hb hsq
  rw [← he, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hle
  rw [mobius, norm_div, div_le_one (norm_pos_iff.mpr (mobius_denom hw))]
  by_contra! hn
  have hlt := pow_lt_pow_left₀ hn (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)
  linarith

noncomputable def mobCoeff : ℕ → ℂ
  | 0 => (beta : ℂ)
  | n+1 => ((1-beta^2 : ℝ) : ℂ) * ((-beta : ℝ) : ℂ)^n

lemma mob_series {w : ℂ} (hw : w ∈ disk) :
    HasSum (fun n => mobCoeff n * w^n) (mobius w) := by
  apply (hasSum_nat_add_iff' 1).mp
  have hr : ‖((-beta : ℝ) : ℂ) * w‖ < 1 := by
    rw [Complex.ofReal_neg, neg_mul, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num [beta])]
    exact mul_lt_one_of_nonneg_of_lt_one_left (by norm_num [beta]) (by norm_num [beta])
      (show ‖w‖ < 1 from hw).le
  have hs := (hasSum_geometric_of_norm_lt_one hr).mul_left (((1-beta^2 : ℝ) : ℂ) * w)
  have hvalue :
      (((1-beta^2 : ℝ) : ℂ) * w) * (1 - ((-beta : ℝ) : ℂ) * w)⁻¹ =
        mobius w - (beta : ℂ) := by
    rw [Complex.ofReal_neg, neg_mul, sub_neg_eq_add, ← div_eq_mul_inv, mobius,
      div_sub' (mobius_denom hw)]
    congr 1
    push_cast
    ring
  have hv : mobius w - ∑ i ∈ Finset.range 1, mobCoeff i * w^i = mobius w - (beta : ℂ) := by
    simp [mobCoeff]
  rw [hv, ← hvalue]
  refine hs.congr_fun fun n => ?_
  simp only [mobCoeff, mul_pow, pow_succ]
  ring

noncomputable def productCoeff (ij : ℕ × ℕ) : ℂ := extCoeff ij.1 * mobCoeff ij.2

lemma product_admissible : Admissible₂ productCoeff := by
  refine ⟨fun p => extremal p.1 * mobius p.2, ?_, ?_⟩
  · intro p hp
    have hz : p.1 ∈ Metric.closedBall (0 : ℂ) 1 := by
      change dist p.1 0 ≤ 1
      rw [dist_zero_right]
      exact (show ‖p.1‖ < 1 from hp.1).le
    exact ((extremal_analytic _ hz).comp analyticAt_fst).mul
      ((mobius_analytic _ hp.2).comp analyticAt_snd)
  · intro p hp
    let a (i : ℕ) : ℂ := extCoeff i * p.1^i
    let b (j : ℕ) : ℂ := mobCoeff j * p.2^j
    have he : HasSum a (extremal p.1) := ext_series hp.1
    have hm : HasSum b (mobius p.2) := mob_series hp.2
    refine ⟨?_, ?_⟩
    · rw [norm_mul]
      exact mul_le_one₀ (norm_extremal hp.1) (norm_nonneg _) (norm_mobius hp.2)
    · have hprod : Summable (fun ij : ℕ × ℕ => a ij.1 * b ij.2) :=
        summable_mul_of_summable_norm (f := a) (g := b) he.summable.norm hm.summable.norm
      have hsum : HasSum (fun ij : ℕ × ℕ => a ij.1 * b ij.2) (extremal p.1 * mobius p.2) :=
        HasSum.mul he hm hprod
      refine hsum.congr_fun fun ij => ?_
      dsimp only [a, b, productCoeff]
      ring

noncomputable abbrev secondWeight : ℝ := 11/8

def chosenTerms : Finset (ℕ × ℕ) :=
  {(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),
   (0,1),(1,1),(2,1),(3,1),(4,1),(0,2),(1,2),(2,2),(0,3),(1,3)}

lemma truncation_terms :
    ((Finset.range (⌊cutoff⌋₊ + 1) ×ˢ Finset.range (⌊cutoff⌋₊ + 1)).filter
        (fun ij : ℕ × ℕ => 1*(ij.1 : ℝ) + secondWeight * ij.2 ≤ cutoff)) = chosenTerms := by
  classical
  ext ⟨i,j⟩
  rw [floor_cutoff]
  by_cases hi : i < 6
  · by_cases hj : j < 6
    · interval_cases i <;> interval_cases j <;> norm_num [chosenTerms, cutoff, secondWeight]
    · have hj' : ∀ k : ℕ, k < 6 → j ≠ k := fun k hk h => hj (h.symm ▸ hk)
      simp [chosenTerms, hj, hj' 0 (by decide), hj' 1 (by decide), hj' 2 (by decide), hj' 3 (by decide)]
  · have hi' : ∀ k : ℕ, k < 6 → i ≠ k := fun k hk h => hi (h.symm ▸ hk)
    simp [chosenTerms, hi, hi' 0 (by decide), hi' 1 (by decide), hi' 2 (by decide),
      hi' 3 (by decide), hi' 4 (by decide), hi' 5 (by decide)]

noncomputable abbrev testPoint : ℝ := 99999999/100000000

def shortRat (n : ℕ) : ℚ := ([63/256,77/512,297/2048,693/4096,8085/32768,43659/65536] : List ℚ)[n]?.getD 0

def mobRat : ℕ → ℚ
  | 0 => 1999/2000
  | n+1 => (1-(1999/2000 : ℚ)^2)*(-(1999/2000 : ℚ))^n

def pointRat : ℚ := 99999999/100000000

lemma extCoeff_rat {n : ℕ} (hn : n < 6) : extCoeff n = (shortRat n : ℂ) := by
  interval_cases n <;> norm_num [extCoeff, extHead, shortRat]

lemma mobCoeff_rat (n : ℕ) : mobCoeff n = (mobRat n : ℂ) := by
  cases n <;> push_cast [mobRat, mobCoeff, beta] <;> rfl

lemma point_cast : (pointRat : ℂ) = (testPoint : ℂ) := by norm_num [pointRat, testPoint]

def finiteValue : ℚ :=
    ∑ ij ∈ chosenTerms, shortRat ij.1 * mobRat ij.2 * pointRat^ij.1 * pointRat^ij.2

lemma finite_value_gt : (106405/65536 : ℚ) < finiteValue := by decide +kernel

lemma exact_improvement :
    (106405/65536 : ℝ) <
      (trunc₂ 1 secondWeight cutoff productCoeff ((testPoint : ℂ), (testPoint : ℂ))).re := by
  classical
  have hsum : trunc₂ 1 secondWeight cutoff productCoeff ((testPoint : ℂ), (testPoint : ℂ)) =
      (finiteValue : ℂ) := by
    unfold trunc₂
    dsimp only []
    rw [truncation_terms, finiteValue, Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro ij hij
    have hi : ij.1 < 6 := by
      rw [← truncation_terms] at hij
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, floor_cutoff] at hij
      exact hij.1.1
    simp only [productCoeff, extCoeff_rat hi, mobCoeff_rat, Rat.cast_mul, Rat.cast_pow, point_cast]
  rw [hsum]
  simpa only [Rat.cast_div, Rat.cast_ofNat, Complex.ratCast_re] using (Rat.cast_lt (K := ℝ)).mpr finite_value_gt

lemma trunc_nonempty :
    {r : ℝ | ∃ (c : ℕ → ℂ) (z : ℂ), Admissible c ∧ z ∈ disk ∧ r = ‖trunc cutoff c z‖}.Nonempty := by
  refine ⟨_, fun _ => 0, 0, ?_, ?_, rfl⟩
  · refine ⟨fun _ => 0, analyticOnNhd_const, fun w _ => ⟨by simp, ?_⟩⟩
    simp
  · simp [disk]

theorem improvement : type_of% @OMA.S_mo_396080.main := by
  refine ⟨1, secondWeight, cutoff, le_rfl, by norm_num [secondWeight], by norm_num [cutoff], ?_⟩
  have hl : truncNorm cutoff ≤ 106405/65536 := by
    apply csSup_le trunc_nonempty
    rintro _ ⟨c,z,hc,hz,rfl⟩
    exact admissible_upper hc hz
  have ht : (testPoint : ℂ) ∈ disk := by norm_num [disk, testPoint]
  refine hl.trans_lt (exact_improvement.trans_le (le_trans (Complex.re_le_norm _) ?_))
  exact le_csSup (bidisk_bdd 1 secondWeight cutoff)
    ⟨productCoeff, ((testPoint : ℂ), (testPoint : ℂ)), product_admissible, ⟨ht,ht⟩, rfl⟩

end OMA.X_mo_396080

theorem OMA.solution : type_of% @OMA.S_mo_396080.main :=
  OMA.X_mo_396080.improvement
