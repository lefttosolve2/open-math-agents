import OMAStatements.S_mo_336986
import Mathlib

/-!
Solution of MO 336986. Formula (2) is proved by Fourier inversion instead of residues. Let
`g(t) = 1_{t > 0} ∑ᵢ Cᵢ e^{-aᵢ t}` with `Cᵢ = ∏ⱼ aⱼ / ∏_{m ≠ i} (a_m - aᵢ)`. Its Fourier transform is
`∑ᵢ Cᵢ / (aᵢ + 2πiw)`, which equals `∏ⱼ aⱼ / ∏ⱼ (aⱼ + 2πiw)` by Lagrange interpolation (partial
fractions). For `n ≥ 2` this is integrable (it is `O(1/(1 + w²))`), so Fourier inversion at the
continuity point `x = e^I - 1 > 0` gives back `g(x)`. After the substitution `k = 2πw`, this inverse
transform is exactly `∏ᵢ (-j aᵢ) ∫ dk/(2π) e^{jkx}/∏ᵢ (k - j aᵢ)`.
-/

namespace OMA.H_mo336986

open OMA.S_mo_336986 Complex

open MeasureTheory Filter FourierTransform

/-- Partial fractions. -/
theorem lagrange {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (hinj : Function.Injective a) (s : ℂ)
    (hs : ∀ i, (a i : ℂ) + s ≠ 0) :
    ∑ i, ((∏ j, (a j : ℂ)) / ∏ m ∈ Finset.univ.erase i, ((a m : ℂ) - a i)) / ((a i : ℂ) + s) =
      (∏ j, (a j : ℂ)) / ∏ j, ((a j : ℂ) + s) := by
  have hinj' : Set.InjOn (fun i => -(a i : ℂ)) (Finset.univ : Finset (Fin n)) := by
    intro i _ j _ h
    exact hinj (by simpa using h)
  have h := congrArg (Polynomial.eval s)
    (Lagrange.sum_basis hinj' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩))
  simp only [Polynomial.eval_finsetSum, Lagrange.basis, Polynomial.eval_prod,
    Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one] at h
  have hQ : (∏ j, ((a j : ℂ) + s)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hs j)
  rw [← mul_one ((∏ j, (a j : ℂ)) / ∏ j, ((a j : ℂ) + s)), ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hD : (∏ m ∈ Finset.univ.erase i, ((a m : ℂ) - a i)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr (fun m hm => ?_)
    have : m ≠ i := Finset.ne_of_mem_erase hm
    exact sub_ne_zero.mpr (fun e => this (hinj (by exact_mod_cast e)))
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (a j : ℂ) + s) (Finset.mem_univ i)]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  have e1 : ∏ x ∈ Finset.univ.erase i, (-(a i : ℂ) - -(a x : ℂ)) =
      ∏ m ∈ Finset.univ.erase i, ((a m : ℂ) - a i) := by
    refine Finset.prod_congr rfl (fun m _ => by ring)
  have e2 : ∏ x ∈ Finset.univ.erase i, (s - -(a x : ℂ)) =
      ∏ m ∈ Finset.univ.erase i, ((a m : ℂ) + s) := by
    refine Finset.prod_congr rfl (fun m _ => by ring)
  rw [e1, e2]
  have hE : (∏ m ∈ Finset.univ.erase i, ((a m : ℂ) + s)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => hs j)
  field_simp [hs i, hD, hE]

/-- The function whose Fourier transform is the integrand. -/
noncomputable def g {n : ℕ} (a : Fin n → ℝ) : ℝ → ℂ :=
  Set.indicator (Set.Ioi 0) (fun t : ℝ => ∑ i, ((∏ j, (a j : ℂ)) /
    ∏ m ∈ Finset.univ.erase i, ((a m : ℂ) - a i)) * Complex.exp (-(a i : ℂ) * t))

theorem g_integrableOn {n : ℕ} (a : Fin n → ℝ) (hpos : ∀ i, 0 < a i) :
    IntegrableOn (fun t : ℝ => ∑ i, ((∏ j, (a j : ℂ)) /
      ∏ m ∈ Finset.univ.erase i, ((a m : ℂ) - a i)) * Complex.exp (-(a i : ℂ) * t)) (Set.Ioi 0) := by
  refine integrable_finsetSum _ (fun i _ => ?_)
  exact (integrableOn_exp_mul_complex_Ioi (a := -(a i : ℂ)) (by simpa using hpos i) 0).const_mul _

theorem fourier_g {n : ℕ} (a : Fin n → ℝ) (hpos : ∀ i, 0 < a i) (w : ℝ) :
    𝓕 (g a) w = ∑ i, ((∏ j, (a j : ℂ)) / ∏ m ∈ Finset.univ.erase i, ((a m : ℂ) - a i)) /
      ((a i : ℂ) + (2 * Real.pi * w : ℝ) * Complex.I) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have : (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) • g a v) =
      Set.indicator (Set.Ioi 0) (fun v : ℝ => ∑ i, ((∏ j, (a j : ℂ)) /
        ∏ m ∈ Finset.univ.erase i, ((a m : ℂ) - a i)) *
          Complex.exp ((-(a i : ℂ) - (2 * Real.pi * w : ℝ) * Complex.I) * v)) := by
    funext v
    simp only [g, Set.indicator, smul_eq_mul]
    split_ifs
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast; ring
    · simp
  rw [this, integral_indicator measurableSet_Ioi, integral_finsetSum]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    have hre : (-(a i : ℂ) - (2 * Real.pi * w : ℝ) * Complex.I).re < 0 := by
      simpa using hpos i
    rw [integral_const_mul, integral_exp_mul_complex_Ioi hre 0]
    have hne : (a i : ℂ) + (2 * Real.pi * w : ℝ) * Complex.I ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [hpos i]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have h1 : -(1:ℂ) / (-(a i : ℂ) - (2 * Real.pi * w : ℝ) * Complex.I) =
        1 / ((a i : ℂ) + (2 * Real.pi * w : ℝ) * Complex.I) := by
      rw [show -(a i : ℂ) - (2 * Real.pi * w : ℝ) * Complex.I =
        -((a i : ℂ) + (2 * Real.pi * w : ℝ) * Complex.I) by ring, neg_div_neg_eq]
    rw [h1, mul_one_div]
  · intro i _
    exact (integrableOn_exp_mul_complex_Ioi (by simpa using hpos i) 0).const_mul _


/-- The integrand, as a function of the Fourier variable. -/
noncomputable def Phi {n : ℕ} (a : Fin n → ℝ) (w : ℝ) : ℂ :=
  (∏ j, (a j : ℂ)) / ∏ j, ((a j : ℂ) + (2 * Real.pi * w : ℝ) * Complex.I)

theorem z_ne {n : ℕ} (a : Fin n → ℝ) (hpos : ∀ i, 0 < a i) (w : ℝ) (i : Fin n) :
    (a i : ℂ) + (2 * Real.pi * w : ℝ) * Complex.I ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this; linarith [hpos i]

theorem Phi_integrable {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) (hpos : ∀ i, 0 < a i) :
    Integrable (Phi a) := by
  have cont : Continuous (Phi a) := by
    refine continuous_const.div (continuous_finsetProd _ (fun i _ => by fun_prop))
      (fun w => Finset.prod_ne_zero_iff.mpr (fun i _ => z_ne a hpos w i))
  set m : Fin n → ℝ := fun i => min (a i) 1 with hm
  have mpos : ∀ i, 0 < m i := fun i => lt_min (hpos i) one_pos
  have Mpos : 0 < ∏ i, m i := Finset.prod_pos (fun i _ => mpos i)
  set K : ℝ := ‖∏ j, (a j : ℂ)‖ / ∏ i, m i
  refine (integrable_inv_one_add_sq.const_mul K).mono' cont.aestronglyMeasurable
    (Eventually.of_forall fun w => ?_)
  have hs1 : 1 ≤ Real.sqrt (1 + w ^ 2) := by
    rw [Real.one_le_sqrt]; nlinarith [sq_nonneg w]
  have each : ∀ i, m i * Real.sqrt (1 + w ^ 2) ≤ ‖(a i : ℂ) + (2 * Real.pi * w : ℝ) * Complex.I‖ := by
    intro i
    rw [Complex.norm_add_mul_I]
    have hmi : m i ≤ a i := min_le_left _ _
    have hm1 : m i ≤ 1 := min_le_right _ _
    rw [← Real.sqrt_sq (mpos i).le, ← Real.sqrt_mul (sq_nonneg _)]
    apply Real.sqrt_le_sqrt
    have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    have h0 := mpos i
    have h1 : m i ^ 2 ≤ a i ^ 2 := pow_le_pow_left₀ h0.le hmi 2
    have h2 : m i ^ 2 ≤ (2 * Real.pi) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg w)]
  have key : (∏ i, m i) * (1 + w ^ 2) ≤ ∏ i, ‖(a i : ℂ) + (2 * Real.pi * w : ℝ) * Complex.I‖ := by
    calc (∏ i, m i) * (1 + w ^ 2) ≤ (∏ i, m i) * Real.sqrt (1 + w ^ 2) ^ n := by
          gcongr
          calc 1 + w ^ 2 = Real.sqrt (1 + w ^ 2) ^ 2 := by
                rw [Real.sq_sqrt (by positivity)]
            _ ≤ Real.sqrt (1 + w ^ 2) ^ n := pow_le_pow_right₀ hs1 hn
      _ = ∏ i, (m i * Real.sqrt (1 + w ^ 2)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.prod_le_prod (fun i _ => mul_nonneg (mpos i).le (by positivity))
          (fun i _ => each i)
  have hpos2 : 0 < (∏ i, m i) * (1 + w ^ 2) := by positivity
  have hn' : ‖∏ j, ((a j : ℂ) + (2 * Real.pi * w : ℝ) * Complex.I)‖ =
      ∏ j, ‖(a j : ℂ) + (2 * Real.pi * w : ℝ) * Complex.I‖ := norm_prod _ _
  rw [Phi, norm_div, hn']
  calc ‖∏ j, (a j : ℂ)‖ / ∏ i, ‖(a i : ℂ) + (2 * Real.pi * w : ℝ) * Complex.I‖
      ≤ ‖∏ j, (a j : ℂ)‖ / ((∏ i, m i) * (1 + w ^ 2)) :=
        div_le_div_of_nonneg_left (norm_nonneg _) hpos2 key
    _ = K * (1 + w ^ 2)⁻¹ := by
        simp only [K]; field_simp

theorem g_integrable {n : ℕ} (a : Fin n → ℝ) (hpos : ∀ i, 0 < a i) : Integrable (g a) :=
  (integrable_indicator_iff measurableSet_Ioi).mpr (g_integrableOn a hpos)

theorem g_contAt {n : ℕ} (a : Fin n → ℝ) {x : ℝ} (hx : 0 < x) : ContinuousAt (g a) x := by
  have hc : Continuous (fun t : ℝ => ∑ i, ((∏ j, (a j : ℂ)) /
      ∏ m ∈ Finset.univ.erase i, ((a m : ℂ) - a i)) * Complex.exp (-(a i : ℂ) * t)) := by
    fun_prop
  refine hc.continuousAt.congr ?_
  filter_upwards [Ioi_mem_nhds hx] with t ht
  simp [g, Set.indicator_of_mem ht]

theorem fourier_g_eq {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) (hinj : Function.Injective a)
    (hpos : ∀ i, 0 < a i) : 𝓕 (g a) = Phi a := by
  funext w
  rw [fourier_g a hpos w, Phi]
  exact lagrange (by omega) a hinj _ (z_ne a hpos w)

theorem inversion {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ) (hinj : Function.Injective a)
    (hpos : ∀ i, 0 < a i) {x : ℝ} (hx : 0 < x) :
    ∫ w : ℝ, Complex.exp (↑(2 * Real.pi * (x * w)) * Complex.I) * Phi a w = g a x := by
  have h := (g_integrable a hpos).fourierInv_fourier_eq
    (by rw [fourier_g_eq hn a hinj hpos]; exact Phi_integrable hn a hpos) (g_contAt a hx)
  rw [fourier_g_eq hn a hinj hpos, Real.fourierInv_eq'] at h
  simpa [RCLike.inner_apply, conj_trivial] using h


theorem main_proof : ∀ n : ℕ, 2 ≤ n → ∀ a : Fin n → ℝ, Function.Injective a → (∀ i, 0 < a i) →
    ∀ I : ℝ, 0 < I →
      pdf a I = (((∏ i, a i) *
        ∑ i, f (a i) I / (a i * ∏ m ∈ Finset.univ.erase i, (a m - a i)) : ℝ) : ℂ) := by
  intro n hn a hinj hpos t ht
  set x : ℝ := Real.exp t - 1 with hxdef
  have hx : 0 < x := by simp only [hxdef]; linarith [Real.add_one_lt_exp ht.ne']
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  set h : ℝ → ℂ := fun k => (1 / (2 * Real.pi) : ℂ) * Complex.exp (Complex.I * k * (Real.exp t - 1)) /
      ∏ i, ((k : ℂ) - Complex.I * (a i : ℂ)) with hh
  have hsub : ∫ k : ℝ, h k = ((2 * Real.pi : ℝ) : ℂ) * ∫ w : ℝ, h (2 * Real.pi * w) := by
    rw [Measure.integral_comp_mul_left h (2 * Real.pi), abs_of_pos (inv_pos.mpr hpi),
      Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hpi.ne',
      Complex.ofReal_one, one_mul]
  have hpoint : ∀ w : ℝ, (∏ i, (-Complex.I * (a i : ℂ))) * (((2 * Real.pi : ℝ) : ℂ) * h (2 * Real.pi * w)) =
      Complex.exp (↑(2 * Real.pi * (x * w)) * Complex.I) * Phi a w := by
    intro w
    have hd : ∀ i, ((2 * Real.pi * w : ℝ) : ℂ) - Complex.I * (a i : ℂ) ≠ 0 := by
      intro i e; have := congrArg Complex.im e; simp at this; linarith [hpos i]
    have hD : (∏ i, (((2 * Real.pi * w : ℝ) : ℂ) - Complex.I * (a i : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => hd i)
    have hZ : (∏ j, ((a j : ℂ) + (2 * Real.pi * w : ℝ) * Complex.I)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => z_ne a hpos w i)
    have hprod : (∏ i, (-Complex.I * (a i : ℂ))) * ∏ j, ((a j : ℂ) + (2 * Real.pi * w : ℝ) * Complex.I) =
        (∏ j, (a j : ℂ)) * ∏ i, (((2 * Real.pi * w : ℝ) : ℂ) - Complex.I * (a i : ℂ)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      ring_nf; rw [Complex.I_sq]; ring
    have hE : Complex.exp (Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) * ((Real.exp t : ℝ) - 1)) =
        Complex.exp (↑(2 * Real.pi * (x * w)) * Complex.I) := by
      congr 1; rw [hxdef]; push_cast; ring
    simp only [hh, Phi]
    rw [hE]
    have h2 : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; ring
    have hpiC : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast hpi.ne'
    rw [h2]
    generalize Complex.exp (↑(2 * Real.pi * (x * w)) * Complex.I) = E
    generalize (∏ i, (-Complex.I * (a i : ℂ))) = A at hprod ⊢
    generalize (∏ i, (((2 * Real.pi * w : ℝ) : ℂ) - Complex.I * (a i : ℂ))) = D at hprod hD ⊢
    generalize (∏ j, ((a j : ℂ) + (2 * Real.pi * w : ℝ) * Complex.I)) = Z at hprod hZ ⊢
    generalize (∏ j, (a j : ℂ)) = P at hprod ⊢
    field_simp
    linear_combination E * hprod
  have hmain : (∏ i, (-Complex.I * (a i : ℂ))) * ∫ k : ℝ, h k = g a x := by
    rw [hsub, ← integral_const_mul, ← integral_const_mul]
    simp_rw [hpoint]
    exact inversion hn a hinj hpos hx
  unfold OMA.S_mo_336986.pdf
  rw [mul_assoc, show (∫ k : ℝ, (1 / (2 * Real.pi) : ℂ) * Complex.exp (Complex.I * k * (Real.exp t - 1)) /
      ∏ i, ((k : ℂ) - Complex.I * (a i : ℂ))) = ∫ k : ℝ, h k from rfl, hmain]
  simp only [g, Set.indicator_of_mem (show x ∈ Set.Ioi (0:ℝ) from hx), f]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hai : (a i : ℂ) ≠ 0 := by exact_mod_cast (hpos i).ne'
  have hDi : (∏ m ∈ Finset.univ.erase i, ((a m : ℂ) - a i)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr (fun m hm => ?_)
    have : m ≠ i := Finset.ne_of_mem_erase hm
    exact sub_ne_zero.mpr (fun e => this (hinj (by exact_mod_cast e)))
  rw [Complex.exp_sub]
  field_simp
  rw [mul_assoc, ← Complex.exp_add]
  ring_nf
  rw [show (x : ℂ) = Complex.exp t - 1 by rw [hxdef]; push_cast; ring]
  ring_nf
  simp

end OMA.H_mo336986

theorem OMA.solution : type_of% @OMA.S_mo_336986.main := OMA.H_mo336986.main_proof
