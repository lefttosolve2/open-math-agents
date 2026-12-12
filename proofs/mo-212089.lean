import OMAStatements.S_mo_212089
import Mathlib.Tactic

open OMA.S_mo_212089
open scoped Interval

namespace OMA.P_mo_212089

lemma ode (m : ℕ) (a s : ℝ) (ha : 0 < a) :
    (calabiF' m a s) ^ m * calabiF'' m a s = Real.exp s / ((m : ℝ) + 1) := by
  have hx : 0 < a + Real.exp s := by positivity
  have hn : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  unfold calabiF' calabiF''
  rw [← Real.rpow_mul_natCast hx.le]
  have he : (1 : ℝ) / ((m : ℝ) + 1) * m = m / ((m : ℝ) + 1) := by ring
  rw [he]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hx ((m : ℝ) / ((m : ℝ) + 1))), hn.ne']

lemma radial (m : ℕ) (a : ℝ) (ha : 0 < a) :
    (∀ s, 0 < calabiF' m a s ∧ 0 < calabiF'' m a s) ∧
    (∀ s, HasDerivAt (calabiF' m a) (calabiF'' m a s) s) ∧
    (∀ s, (calabiF' m a s) ^ m * calabiF'' m a s * Real.exp (-s) = 1 / ((m : ℝ) + 1)) ∧
    (∀ M : ℝ, ∃ S : ℝ, 0 < S ∧ M < ∫ s in (0 : ℝ)..S, Real.sqrt (calabiF'' m a s)) := by
  let n : ℝ := (m : ℝ) + 1
  let q : ℝ := (m : ℝ) / n
  have hn : 0 < n := by dsimp [n]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hx (s : ℝ) : 0 < a + Real.exp s := by positivity
  have hp (s : ℝ) : 0 < calabiF' m a s ∧ 0 < calabiF'' m a s := by
    unfold calabiF' calabiF''
    exact ⟨Real.rpow_pos_of_pos (hx s) _, div_pos (Real.exp_pos _) (mul_pos hn (Real.rpow_pos_of_pos (hx s) _))⟩
  refine ⟨hp, ?_, ?_, ?_⟩
  · intro s
    have hh := ((Real.hasDerivAt_exp s).const_add a).rpow_const (Or.inl (hx s).ne') (p := 1 / n)
    change HasDerivAt (fun y => (a + Real.exp y) ^ (1 / n)) (Real.exp s / (n * (a + Real.exp s) ^ q)) s
    convert hh using 1
    have he : 1 / n - 1 = -q := by dsimp [q, n] at *; field_simp; ring
    rw [he, Real.rpow_neg (hx s).le]
    ring
  · intro s
    rw [ode m a s ha, Real.exp_neg]
    field_simp [(Real.exp_pos s).ne']
  · intro M
    let c := Real.sqrt (1 / (n * (a + 1)))
    have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
    let S := (max M 0 + 1) / c
    have hS : 0 < S := div_pos (by linarith [le_max_right M 0]) hc
    have hcont : Continuous (fun s => Real.sqrt (calabiF'' m a s)) := by
      apply Real.continuous_sqrt.comp
      change Continuous (fun s => Real.exp s / (n * (a + Real.exp s) ^ q))
      exact Real.continuous_exp.div (continuous_const.mul ((Real.continuous_rpow_const hq).comp
        (continuous_const.add Real.continuous_exp))) (fun s => (mul_pos hn (Real.rpow_pos_of_pos (hx s) q)).ne')
    have hle (s : ℝ) (hs : s ∈ Set.Icc 0 S) : c ≤ Real.sqrt (calabiF'' m a s) := by
      have hes : 1 ≤ Real.exp s := by simpa using Real.exp_le_exp.mpr hs.1
      have hxs : 1 ≤ a + Real.exp s := by linarith
      have hq1 : q ≤ 1 := (div_le_one hn).2 (by dsimp [n]; linarith)
      have hpow := Real.rpow_le_rpow_of_exponent_le hxs hq1
      rw [Real.rpow_one] at hpow
      apply Real.sqrt_le_sqrt
      change 1 / (n * (a + 1)) ≤ Real.exp s / (n * (a + Real.exp s) ^ q)
      apply (div_le_div_iff₀ (by positivity) (mul_pos hn (Real.rpow_pos_of_pos (hx s) q))).2
      have hab : a + Real.exp s ≤ (a + 1) * Real.exp s := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hes)]
      simpa [mul_comm, mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_left (hpow.trans hab) hn.le
    have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hS.le (continuous_const.intervalIntegrable 0 S) (hcont.intervalIntegrable 0 S) hle
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
    have hSc : S * c = max M 0 + 1 := div_mul_cancel₀ _ hc.ne'
    exact ⟨S, hS, by linarith [le_max_left M 0]⟩

noncomputable def metric (b d k : ℝ) (c : ℂ) (u : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => (!![(b : ℂ), c, 0; star c, (d : ℂ), 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ) i j
    + (k : ℂ) * u i * star (u j)

lemma metric_spec (b d k : ℝ) (c : ℂ) (u : Fin 3 → ℂ)
    (hb : 0 < b) (hk : 0 < k) (hδ : 0 < b * d - Complex.normSq c) (hu : u 2 ≠ 0) :
    (∀ i j, star (metric b d k c u i j) = metric b d k c u j i) ∧
    (metric b d k c u).det = (((b * d - Complex.normSq c) * k * Complex.normSq (u 2) : ℝ) : ℂ) ∧
    (∀ v : Fin 3 → ℂ, v ≠ 0 → 0 < (∑ i, ∑ j, star (v i) * metric b d k c u i j * v j).re) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [metric, mul_comm, mul_left_comm, mul_assoc]
  constructor
  · rw [Matrix.det_fin_three]
    simp [metric]
    have hn (z : ℂ) : (Complex.normSq z : ℂ) = star z * z := Complex.normSq_eq_conj_mul_self
    rw [hn c, hn (u 2)]
    simp only [starRingEnd_apply]
    ring
  · intro v hv
    let x := (b : ℂ) * v 0 + c * v 1
    let y := star (u 0) * v 0 + star (u 1) * v 1 + star (u 2) * v 2
    have he : b * (∑ i, ∑ j, star (v i) * metric b d k c u i j * v j).re =
        Complex.normSq x + (b * d - Complex.normSq c) * Complex.normSq (v 1) +
        b * k * Complex.normSq y := by
      simp [x, y, metric, Fin.sum_univ_three, Complex.star_def, Complex.normSq_apply,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
      ring
    have hfirst : 0 ≤ Complex.normSq x + (b * d - Complex.normSq c) * Complex.normSq (v 1) :=
      add_nonneg (Complex.normSq_nonneg _) (mul_nonneg hδ.le (Complex.normSq_nonneg _))
    have hlast : 0 ≤ b * k * Complex.normSq y :=
      mul_nonneg (mul_pos hb hk).le (Complex.normSq_nonneg _)
    have h : 0 < Complex.normSq x + (b * d - Complex.normSq c) * Complex.normSq (v 1) +
        b * k * Complex.normSq y := by
      by_cases h₁ : v 1 = 0
      · by_cases h₀ : v 0 = 0
        · have h₂ : v 2 ≠ 0 := by
            intro hz
            apply hv
            funext i
            fin_cases i <;> assumption
          have hy : y ≠ 0 := by simpa [y, h₀, h₁] using mul_ne_zero (star_ne_zero.mpr hu) h₂
          exact add_pos_of_nonneg_of_pos hfirst (mul_pos (mul_pos hb hk) (Complex.normSq_pos.mpr hy))
        · have hx : x ≠ 0 := by simpa [x, h₁] using mul_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne') h₀
          exact add_pos_of_pos_of_nonneg
            (add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr hx)
              (mul_nonneg hδ.le (Complex.normSq_nonneg _))) hlast
      · exact add_pos_of_pos_of_nonneg
          (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (mul_pos hδ (Complex.normSq_pos.mpr h₁))) hlast
    rw [← he] at h
    exact pos_of_mul_pos_right h hb.le

end OMA.P_mo_212089

open OMA.P_mo_212089

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_212089.main := by
  refine ⟨fun m a _ ha => radial m a ha, ?_, ?_⟩
  · intro a z₁ z₂ w ha hw
    let r := 1 + Complex.normSq z₁ + Complex.normSq z₂
    let s := Real.log (r ^ 3 * Complex.normSq w)
    let p := calabiF' 2 a s
    let k := calabiF'' 2 a s
    let f := 3 * p / r ^ 2
    let b := f * (1 + Complex.normSq z₂)
    let d := f * (1 + Complex.normSq z₁)
    let c := (f : ℂ) * (-(star z₁ * z₂))
    let u : Fin 3 → ℂ := ![3 * star z₁ / (r : ℂ), 3 * star z₂ / (r : ℂ), w⁻¹]
    have hr : 0 < r := by dsimp [r]; linarith [Complex.normSq_nonneg z₁, Complex.normSq_nonneg z₂]
    have hw' : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
    have ⟨hp, hk⟩ := (radial 2 a ha).1 s
    change 0 < p at hp
    change 0 < k at hk
    have hf : 0 < f := by dsimp [f]; positivity
    have hδ : b * d - Complex.normSq c = 9 * p ^ 2 / r ^ 3 := by
      simp only [b, d, c, Complex.normSq_mul, Complex.normSq_neg, Complex.star_def, Complex.normSq_conj, Complex.normSq_ofReal]
      have h : (1 + Complex.normSq z₂) * (1 + Complex.normSq z₁) -
          Complex.normSq z₁ * Complex.normSq z₂ = r := by dsimp [r]; ring
      calc
        _ = f ^ 2 * r := by rw [← h]; ring
        _ = _ := by dsimp [f]; field_simp; ring
    have hf' : (f : ℂ) = 3 * (p : ℂ) / (r : ℂ) ^ 2 := by
      dsimp only [f]
      push_cast <;> rfl
    have hn (z : ℂ) : (Complex.normSq z : ℂ) = star z * z := Complex.normSq_eq_conj_mul_self
    have h₁ : (r : ℂ) - star z₁ * z₁ = ((1 + Complex.normSq z₂ : ℝ) : ℂ) := by
      dsimp only [r]
      push_cast
      rw [hn z₁]
      ring
    have h₂ : (r : ℂ) - star z₂ * z₂ = ((1 + Complex.normSq z₁ : ℝ) : ℂ) := by
      dsimp only [r]
      push_cast
      rw [hn z₂]
      ring
    have h₀₀ : localCP2Metric a z₁ z₂ w 0 0 = metric b d k c u 0 0 := by
      change 3 * (p : ℂ) * ((r : ℂ) - star z₁ * z₁) / (r : ℂ) ^ 2 + _ = (b : ℂ) + _
      rw [h₁]
      dsimp only [b]
      rw [Complex.ofReal_mul, hf']
      ring
    have h₁₁ : localCP2Metric a z₁ z₂ w 1 1 = metric b d k c u 1 1 := by
      change 3 * (p : ℂ) * ((r : ℂ) - star z₂ * z₂) / (r : ℂ) ^ 2 + _ = (d : ℂ) + _
      rw [h₂]
      dsimp only [d]
      rw [Complex.ofReal_mul, hf']
      ring
    have h₀₁ : localCP2Metric a z₁ z₂ w 0 1 = metric b d k c u 0 1 := by
      change 3 * (p : ℂ) * (-(star z₁ * z₂)) / (r : ℂ) ^ 2 + _ = c + _
      dsimp only [c]
      rw [hf']
      ring
    have h₁₀ : localCP2Metric a z₁ z₂ w 1 0 = metric b d k c u 1 0 := by
      change 3 * (p : ℂ) * (-(star z₂ * z₁)) / (r : ℂ) ^ 2 + (k : ℂ) * u 1 * star (u 0) =
        star c + (k : ℂ) * u 1 * star (u 0)
      have hs : star (f : ℂ) = (f : ℂ) := Complex.conj_ofReal f
      simp only [c, star_mul, star_neg, star_star, hs]
      rw [hf']
      ring
    have hg : localCP2Metric a z₁ z₂ w = metric b d k c u := by
      ext i j
      fin_cases i <;> fin_cases j <;> first | exact h₀₀ | exact h₁₁ | exact h₀₁ | exact h₁₀ | rfl
    have hpk := ode 2 a s ha
    change p ^ 2 * k = Real.exp s / ((2 : ℝ) + 1) at hpk
    rw [show Real.exp s = r ^ 3 * Complex.normSq w from Real.exp_log (by positivity)] at hpk
    obtain ⟨hh, hd, hv⟩ := metric_spec b d k c u (mul_pos hf (by linarith [Complex.normSq_nonneg z₂])) hk
      (by rw [hδ]; positivity) (by simpa [u] using inv_ne_zero hw)
    rw [hg]
    refine ⟨hh, hd.trans ?_, hv⟩
    have hd' : (b * d - Complex.normSq c) * k * Complex.normSq (u 2) = 3 := by
      rw [hδ, show u 2 = w⁻¹ from rfl, Complex.normSq_inv]
      field_simp
      linarith [hpk]
    exact_mod_cast hd'
  · intro a z₁ z₂ w ha hw
    let r₁ := 1 + Complex.normSq z₁
    let r₂ := 1 + Complex.normSq z₂
    let s := Real.log (r₁ ^ 2 * r₂ ^ 2 * Complex.normSq w)
    let p := calabiF' 2 a s
    let k := calabiF'' 2 a s
    let b := 2 * p / r₁ ^ 2
    let d := 2 * p / r₂ ^ 2
    let u : Fin 3 → ℂ := ![2 * star z₁ / (r₁ : ℂ), 2 * star z₂ / (r₂ : ℂ), w⁻¹]
    have hr₁ : 0 < r₁ := by dsimp [r₁]; linarith [Complex.normSq_nonneg z₁]
    have hr₂ : 0 < r₂ := by dsimp [r₂]; linarith [Complex.normSq_nonneg z₂]
    have hw' : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
    have ⟨hp, hk⟩ := (radial 2 a ha).1 s
    change 0 < p at hp
    change 0 < k at hk
    have hg : localCP1CP1Metric a z₁ z₂ w = metric b d k 0 u := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [localCP1CP1Metric, metric, b, d, k, p, s, u, r₁, r₂] <;> rfl
    have hpk := ode 2 a s ha
    change p ^ 2 * k = Real.exp s / ((2 : ℝ) + 1) at hpk
    rw [show Real.exp s = r₁ ^ 2 * r₂ ^ 2 * Complex.normSq w from Real.exp_log (by positivity)] at hpk
    obtain ⟨hh, hd, hv⟩ := metric_spec b d k 0 u (by dsimp [b]; positivity) hk
      (by simp; dsimp [b, d]; positivity) (by simpa [u] using inv_ne_zero hw)
    rw [hg]
    refine ⟨hh, hd.trans ?_, hv⟩
    have hd' : (b * d - Complex.normSq 0) * k * Complex.normSq (u 2) = 4 / 3 := by
      simp [b, d, show u 2 = w⁻¹ from rfl, Complex.normSq_inv]
      field_simp
      linear_combination 12 * hpk
    simpa using congrArg Complex.ofReal hd'
