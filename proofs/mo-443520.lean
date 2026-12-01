import OMAStatements.S_mo_443520

open scoped BigOperators InnerProductSpace
open Complex

namespace HarmonicKernelAux

open OMA.S_mo_443520

abbrev Samples := Fin 4 × Fin 4

def phase : Fin 4 → ℂ := ![1, -1, I, -I]

def sign : Fin 4 → ℝ := ![1, 1, -1, -1]

def weight (p : Samples) : ℝ := sign p.1 * sign p.2

noncomputable def radius : ℝ := 1 / 1000

noncomputable def scale : ℝ := 18750000000

lemma phase_norm (i : Fin 4) : ‖phase i‖ = 1 := by
  fin_cases i <;> simp [phase]

lemma phase_sq (i : Fin 4) : phase i ^ 2 = (sign i : ℂ) := by
  fin_cases i <;> norm_num [phase, sign, Complex.I_sq]

lemma abs_weight (p : Samples) : |weight p| = 1 := by
  have hs (i : Fin 4) : |sign i| = 1 := by fin_cases i <;> norm_num [sign]
  simp [weight, abs_mul, hs]

lemma sum_weight : ∑ p : Samples, weight p = 0 := by
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ, weight, sign]

noncomputable def point {d : ℕ} (i j : Fin d) (p : Samples) : Ball d :=
  ⟨EuclideanSpace.single i ((radius : ℂ) * phase p.1) +
    EuclideanSpace.single j ((radius : ℂ) * phase p.2), by
    refine (norm_add_le _ _).trans_lt ?_
    simp [PiLp.norm_single, phase_norm, radius]
    norm_num⟩

def geom4 (t : ℂ) : ℂ := 1 + t + t^2 + t^3 + t^4

noncomputable def arg (a b : ℂ) (p : Samples) : ℂ :=
  (radius : ℂ) * (star (phase p.1) * a + star (phase p.2) * b)

lemma inner_point {d : ℕ} (i j : Fin d) (z : Ball d) (p : Samples) :
    inner ℂ (point i j p).1 z.1 = arg (z.1 i) (z.1 j) p := by
  simp only [point, inner_add_left, EuclideanSpace.inner_single_left, map_mul,
    Complex.conj_ofReal, arg, Complex.star_def]
  ring

set_option maxHeartbeats 3000000 in
lemma filtered_poly (a b : ℂ) :
    (∑ p : Samples, (weight p : ℂ) * geom4 (arg a b p)) =
      ((96 * radius^4 : ℝ) : ℂ) * (a^2 * b^2) := by
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ, weight, sign, phase,
    Complex.star_def, geom4, arg]
  ring_nf
  have h₄ : I^4 = 1 := by rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Complex.I_sq]; norm_num
  simp [Complex.I_sq, h₄]
  ring

lemma geom_error (z : ℂ) {R : ℝ} (hR₀ : 0 ≤ R) (hR : R ≤ 1/2) (hz : ‖z‖ ≤ R) :
    ‖(1 - z)⁻¹ - geom4 z‖ ≤ 2 * R^5 := by
  have hnorm : 1/2 ≤ ‖(1 : ℂ) - z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) z
    simp only [norm_one] at h
    linarith
  have hp : 0 < ‖(1 : ℂ) - z‖ := by linarith
  have hn : (1 : ℂ) - z ≠ 0 := norm_pos_iff.mp hp
  have he : (1 - z)⁻¹ - geom4 z = z^5 / (1-z) := by
    unfold geom4
    field_simp
    ring
  rw [he, norm_div, norm_pow, div_le_iff₀ hp]
  have hpow := pow_le_pow_left₀ (norm_nonneg _) hz 5
  have hm := mul_le_mul_of_nonneg_right hnorm (pow_nonneg hR₀ 5)
  nlinarith

lemma bound_arg (a b : ℂ) {L : ℝ} (ha : ‖a‖ ≤ L) (hb : ‖b‖ ≤ L) (p : Samples) :
    ‖arg a b p‖ ≤ 2 * radius * L := by
  have hr : 0 ≤ radius := by norm_num [radius]
  rw [arg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  calc
    radius * ‖star (phase p.1) * a + star (phase p.2) * b‖ ≤ radius * (‖a‖ + ‖b‖) := by
      apply mul_le_mul_of_nonneg_left _ hr
      simpa [norm_mul, phase_norm] using
        norm_add_le (star (phase p.1) * a) (star (phase p.2) * b)
    _ ≤ _ := by nlinarith

lemma weighted_eval_error {d : ℕ} (i j : Fin d) (z : Ball d)
    {R : ℝ} (hR₀ : 0 ≤ R) (hR : R ≤ 1/2) (hz : ∀ p, ‖arg (z.1 i) (z.1 j) p‖ ≤ R) :
    |scale * (∑ p : Samples, weight p * harmonicKernel z (point i j p)) -
      (18/5) * ((z.1 i)^2 * (z.1 j)^2).re| ≤ scale * (64 * R^5) := by
  let a := z.1 i
  let b := z.1 j
  let f (p : Samples) := (1 - arg a b p)⁻¹
  have hsum : (∑ p : Samples, weight p * (geom4 (arg a b p)).re) =
      (96 * radius^4) * (a^2 * b^2).re := by
    have h := congrArg Complex.re (filtered_poly a b)
    simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using h
  have hk (p : Samples) : harmonicKernel z (point i j p) = 2 * (f p).re - 1 := by
    simp only [harmonicKernel, inner_point, f, a, b]
  have he : scale * (∑ p : Samples, weight p * harmonicKernel z (point i j p)) -
      (18/5) * (a^2 * b^2).re =
      (2*scale) * ∑ p : Samples, weight p * (f p - geom4 (arg a b p)).re := by
    have hfirst (p : Samples) : weight p * (2 * (f p).re - 1) =
        2 * (weight p * (f p).re) - weight p := by ring
    have hsecond (p : Samples) : weight p * (f p - geom4 (arg a b p)).re =
        weight p * (f p).re - weight p * (geom4 (arg a b p)).re := by
      rw [Complex.sub_re, mul_sub]
    simp only [hk, hfirst, hsecond, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_weight, sub_zero, hsum]
    norm_num [radius, scale]
    ring
  change |scale * (∑ p : Samples, weight p * harmonicKernel z (point i j p)) -
      (18/5) * (a^2 * b^2).re| ≤ _
  have hsc : 0 ≤ 2 * scale := by norm_num [scale]
  rw [he, abs_mul, abs_of_nonneg hsc]
  have hbound (p : Samples) : |weight p * (f p - geom4 (arg a b p)).re| ≤ 2 * R^5 := by
    rw [abs_mul, abs_weight, one_mul]
    exact (Complex.abs_re_le_norm _).trans (geom_error _ hR₀ hR (hz p))
  calc
    _ ≤ (2 * scale) * ∑ p : Samples, |weight p * (f p - geom4 (arg a b p)).re| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hsc
    _ ≤ (2 * scale) * ∑ _p : Samples, (2 * R^5) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p _ => hbound p)) hsc
    _ = _ := by simp [Samples, Fintype.card_prod]; ring

lemma monomial_bound {d : ℕ} {i j : Fin d} (hij : i ≠ j) (z : Ball d) :
    |((z.1 i)^2 * (z.1 j)^2).re| ≤ 1/4 := by
  have hsum : ‖z.1 i‖^2 + ‖z.1 j‖^2 ≤ ‖z.1‖^2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_pair (f := fun k => ‖z.1 k‖ ^ 2) hij]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    exact fun k _ _ => sq_nonneg _
  have hz := z.2
  have hp (x : Fin d) : ‖z.1 x‖ ^ 2 ≥ 0 := sq_nonneg _
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_pow, norm_pow]
  have hh : ‖z.1 i‖^2 + ‖z.1 j‖^2 ≤ 1 := by
    nlinarith [norm_nonneg z.1]
  nlinarith [sq_nonneg (‖z.1 i‖^2 - ‖z.1 j‖^2),
    mul_nonneg (show 0 ≤ 1 - (‖z.1 i‖^2 + ‖z.1 j‖^2) by linarith)
      (show 0 ≤ 1 + (‖z.1 i‖^2 + ‖z.1 j‖^2) by linarith [hp i, hp j])]

lemma point_coords {d : ℕ} {i j : Fin d} (hij : i ≠ j) (p : Samples) :
    (point i j p).1 i = (radius : ℂ) * phase p.1 ∧
    (point i j p).1 j = (radius : ℂ) * phase p.2 := by
  simp [point, hij, hij.symm]

lemma sample_monomial {d : ℕ} {i j : Fin d} (hij : i ≠ j) (p : Samples) :
    |scale * (∑ q : Samples, weight q * harmonicKernel (point i j p) (point i j q)) -
        ((18/5) * radius^4) * weight p| ≤ scale * (64 * (2 * radius^2)^5) := by
  obtain ⟨hi, hj⟩ := point_coords hij p
  have hnorm (x : Fin 4) : ‖(radius : ℂ) * phase x‖ = radius := by
    simp [phase_norm, radius]
  have he (q : Samples) : ‖arg ((point i j p).1 i) ((point i j p).1 j) q‖ ≤ 2 * radius^2 := by
    rw [hi, hj, pow_two, ← mul_assoc]
    exact bound_arg _ _ (hnorm _).le (hnorm _).le q
  have hc : (((point i j p).1 i)^2 * ((point i j p).1 j)^2).re =
      radius^4 * weight p := by
    rw [hi, hj, mul_pow, mul_pow, phase_sq, phase_sq]
    have hh : ((radius : ℂ)^2 * (sign p.1 : ℂ)) *
        ((radius : ℂ)^2 * (sign p.2 : ℂ)) = ((radius^4 * weight p : ℝ) : ℂ) := by
      push_cast
      unfold weight
      push_cast
      ring
    rw [hh, Complex.ofReal_re]
  have h := weighted_eval_error i j (point i j p) (by norm_num [radius])
    (by norm_num [radius]) he
  simpa only [hc, ← mul_assoc] using h

end HarmonicKernelAux

open OMA.S_mo_443520 HarmonicKernelAux

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_443520.main := by
  intro d hd H _ _ _ _ hk
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; contradiction
  let o : Ball d := ⟨0, by simp⟩
  let c : H := RKHS.kerFun H o 1
  let u : H := scale • ∑ p : Samples, weight p • RKHS.kerFun H (point i j p) 1
  have hc (z : Ball d) : c z = 1 := by
    rw [show c = RKHS.kerFun H o 1 from rfl, RKHS.kerFun_apply, hk]
    norm_num [harmonicKernel, o]
  have hu (z : Ball d) : u z = scale * ∑ p : Samples, weight p * harmonicKernel z (point i j p) := by
    change (RKHS.coeCLM ℝ u) z = _
    simp [u, RKHS.kerFun_apply, hk, Pi.smul_apply, Finset.sum_apply]
  have hpos (z : Ball d) : |u z| < 1 := by
    have hz (k : Fin d) : ‖z.1 k‖ ≤ 1 := (PiLp.norm_apply_le z.1 k).trans z.2.le
    have harg (p : Samples) : ‖arg (z.1 i) (z.1 j) p‖ ≤ 2 * radius := by
      simpa using bound_arg _ _ (hz i) (hz j) p
    have he := weighted_eval_error i j z (by norm_num [radius]) (by norm_num [radius]) harg
    rw [← hu z] at he
    have hm := monomial_bound hij z
    calc
      |u z| = |(u z - (18/5) * ((z.1 i)^2 * (z.1 j)^2).re) +
          (18/5) * ((z.1 i)^2 * (z.1 j)^2).re| := by rw [sub_add_cancel]
      _ ≤ |u z - (18/5) * ((z.1 i)^2 * (z.1 j)^2).re| +
          |(18/5 : ℝ) * ((z.1 i)^2 * (z.1 j)^2).re| := abs_add_le _ _
      _ ≤ scale * (64 * (2 * radius)^5) + (18/5) * (1/4) := by
        refine add_le_add he ?_
        rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 18/5)]
        exact mul_le_mul_of_nonneg_left hm (by norm_num)
      _ < 1 := by norm_num [scale, radius]
  have huinner : inner ℝ u u = scale * ∑ p : Samples, weight p * u (point i j p) := by
    change inner ℝ (scale • ∑ p : Samples, weight p • RKHS.kerFun H (point i j p) 1) u = _
    simp only [real_inner_smul_left, sum_inner, RKHS.kerFun_inner, Real.inner_apply, one_mul]
  have hnorm : 1 < inner ℝ u u := by
    let e := scale * (64 * (2 * radius^2)^5)
    let m := (18/5 : ℝ) * radius^4
    have h (p : Samples) : m - e ≤ weight p * u (point i j p) := by
      have h₁ := sample_monomial hij p
      rw [← hu (point i j p)] at h₁
      have h₂ : |weight p * (u (point i j p) - m * weight p)| ≤ e := by
        rw [abs_mul, abs_weight, one_mul]
        exact h₁
      have h₃ : weight p * weight p = 1 := by
        calc
          _ = |weight p|^2 := by rw [sq_abs, pow_two]
          _ = 1 := by rw [abs_weight]; norm_num
      have ht := (abs_le.mp h₂).1
      rw [mul_sub, mul_left_comm, h₃, mul_one] at ht
      linarith
    rw [huinner]
    calc
      1 < scale * (∑ _p : Samples, (m - e)) := by
        norm_num [Samples, Fintype.card_prod, scale, radius, m, e]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p _ => h p))
        (by norm_num [scale])
  have hcc : inner ℝ c c = 1 := by
    change inner ℝ (RKHS.kerFun H o 1) c = _
    simp [RKHS.kerFun_inner, hc]
  refine ⟨c + u, c - u, ?_, ?_, ?_⟩
  · intro z
    change 0 < (RKHS.coeCLM ℝ (c + u)) z
    simp [hc]
    linarith [(abs_lt.mp (hpos z)).1]
  · intro z
    change 0 < (RKHS.coeCLM ℝ (c - u)) z
    simp [hc]
    linarith [(abs_lt.mp (hpos z)).2]
  · rw [inner_add_left, inner_sub_right, inner_sub_right, hcc, real_inner_comm u c]
    linarith
