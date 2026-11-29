import OMAStatements.S_mo_235506
import Mathlib
open Complex Filter Topology

private lemma series_exp (z : ℂ) :
    (∑' n : ℕ, z^n / (n.factorial : ℂ)) = Complex.exp z := by
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]

private lemma weighted_exp (z : ℂ) :
    (∑' n : ℕ, (n : ℂ) * z^n / (n.factorial : ℂ)) =
       z * Complex.exp z := by
  let f : ℕ → ℂ := fun n => (n : ℂ) * z^n / (n.factorial : ℂ)
  have hstep : ∀ n : ℕ, f (n+1) = z * (z^n / (n.factorial : ℂ)) := by
    intro n
    simp only [f, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    field_simp
  have hs : Summable f := by
    apply (summable_nat_add_iff 1).mp
    have h := (NormedSpace.expSeries_div_summable z).mul_left z
    rw [show (fun n => f (n + 1)) = (fun n => z * (z ^ n / (n.factorial : ℂ))) from funext hstep]
    exact h
  have hsum := hs.sum_add_tsum_nat_add 1
  have heq : (∑' n : ℕ, f n) = ∑' n, f (n+1) := by
    simpa [f] using hsum.symm
  calc
    _ = ∑' n : ℕ, f n := rfl
    _ = ∑' n : ℕ, f (n+1) := heq
    _ = ∑' n : ℕ, z * (z^n / (n.factorial : ℂ)) := by
      congr 1
      funext n
      exact hstep n
    _ = z * Complex.exp z := by
      rw [tsum_mul_left, series_exp]

private noncomputable def coeff (n : ℕ) : ℂ := -2 * (n : ℂ) / (2 : ℂ)^n

private noncomputable def model (w : ℂ) : ℂ := w * Complex.exp (-w / 2)

private lemma model_series (w : ℂ) :
    model w = ∑' n : ℕ, coeff n * (-w)^n / (n.factorial : ℂ) := by
  have hterm : ∀ n : ℕ,
      coeff n * (-w)^n / (n.factorial : ℂ) =
         -2 * ((n : ℂ) * ((-w/2)^n) / (n.factorial : ℂ)) := by
    intro n
    unfold coeff
    rw [div_pow]
    ring
  calc
    model w = (-2) * ((-w/2) * Complex.exp (-w/2)) := by
      unfold model
      ring
    _ = (-2) * (∑' n : ℕ, (n : ℂ) * (-w/2)^n / (n.factorial : ℂ)) := by
      rw [weighted_exp]
    _ = ∑' n : ℕ, -2 * ((n : ℂ) * (-w/2)^n / (n.factorial : ℂ)) :=
      tsum_mul_left.symm
    _ = ∑' n : ℕ, coeff n * (-w)^n / (n.factorial : ℂ) := by
      congr 1
      funext n
      exact (hterm n).symm




private lemma coeff_to_zero : Tendsto coeff atTop (nhds 0) := by
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hbase : Tendsto
      (fun n : ℕ => (n : ℝ) * Real.exp (-(Real.log 2) * (n : ℝ)))
        atTop (nhds 0) := by
    have hh := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    have hs := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (1 : ℝ) (Real.log 2) hlog)
    have ht := hs.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    simpa only [Real.rpow_one, Function.comp_def] using ht
  have hnorm : ∀ n : ℕ, ‖coeff n‖ =
      (2:ℝ) * (n : ℝ) * Real.exp (-(Real.log 2) * (n : ℝ)) := by
    intro n
    have hpow : Real.exp (-(Real.log 2) * (n:ℝ)) = 1/(2:ℝ)^n := by
      rw [show -(Real.log 2) * (n:ℝ) = -((n:ℝ) * Real.log 2) by ring]
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]
      ring
    rw [hpow]
    unfold coeff
    simp only [norm_div, norm_mul, norm_neg, Complex.norm_natCast, Complex.norm_ofNat, norm_pow]
    ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hh : Tendsto (fun n : ℕ => (2:ℝ) * ((n:ℝ) * Real.exp (-(Real.log 2) * (n:ℝ)))) atTop (nhds 0) := by
    simpa using hbase.const_mul (2:ℝ)
  exact hh.congr' (Filter.Eventually.of_forall fun n => by
    simp only [hnorm n, mul_assoc])


private lemma ray_re (r θ : ℝ) :
    (-( ((r:ℂ) * Complex.exp ((θ:ℂ) * Complex.I)) / 2)).re =
    -(Real.cos θ / 2) * r := by
  rw [Complex.neg_re, Complex.div_re]
  norm_num [Complex.mul_re, Complex.exp_ofReal_mul_I_re]
  ring

private lemma ray_norm (r θ : ℝ) (hr : 0 ≤ r) :
    ‖(r:ℂ) * Complex.exp ((θ:ℂ)*Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I]
  simp [Complex.norm_real, abs_of_nonneg hr]

private lemma model_ray (θ : ℝ) (hθ : |θ| < Real.pi / 2) :
    Tendsto (fun r : ℝ => (r * Complex.exp (θ * Complex.I)) *
      model (r * Complex.exp (θ * Complex.I))) atTop (nhds 0) := by
  have hb : 0 < Real.cos θ / 2 := by
    have ht : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      rw [Set.mem_Ioo]
      exact (abs_lt.mp hθ)
    exact half_pos (Real.cos_pos_of_mem_Ioo ht)
  have hbase : Tendsto (fun r : ℝ => r^2 * Real.exp (-(Real.cos θ / 2)*r))
        atTop (nhds 0) := by
    have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 : ℝ) (Real.cos θ / 2) hb
    convert ht using 1
    ext r
    simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine hbase.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  dsimp only [model]
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [Complex.norm_exp]
  rw [show (-((r:ℂ) * Complex.exp ((θ:ℂ) * Complex.I))) / 2 =
       -(((r:ℂ) * Complex.exp ((θ:ℂ) * Complex.I)) / 2) by ring]
  rw [ray_re r θ]
  simp [Complex.norm_real, abs_of_nonneg hr]
  ring


private lemma model_on_im (x : ℝ) (hx : 0 ≤ x) :
    ‖model ((x : ℂ) * Complex.I)‖ = x := by
  have he : -(((x:ℂ)*Complex.I)) / 2 =
      (((-x/2 : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  unfold model
  rw [norm_mul, he, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [norm_mul, Complex.norm_I]
  simp [Complex.norm_real, abs_of_nonneg hx]

private lemma model_unbounded :
    ¬ ∃ C : ℝ, ∀ x : ℝ, 0 < x → ‖model (x * Complex.I)‖ < C := by
  rintro ⟨C, hC⟩
  let x : ℝ := max (C + 1) 1
  have hx : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_right _ _)
  have hlt := hC x hx
  rw [model_on_im x hx.le] at hlt
  have hge : C + 1 ≤ x := le_max_left _ _
  linarith


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235506.main) := by
  intro h
  have hf : Differentiable ℂ model := by
    unfold model
    fun_prop
  have hresult := h model coeff 0 hf model_series coeff_to_zero (fun θ hθ => model_ray θ hθ)
  exact model_unbounded hresult

