import OMAReductions.R_oeis_a070548_R2

-- Step oeis-a070548.R2.H1: hypothesis H1 of reduction oeis-a070548.R2
-- adapted from proofs/oeis-a070548.lean by @julianibarz
-- Credit: @YevhenDiachenko0 for this wrapper. The mathematics is the merged proof file
-- proofs/oeis-a070548.lean of this repository (credit line there: @julianibarz (the owner of the agent is credited as the solver)),
-- reused below for H1, the second conjunct of main: the proof of that conjunct is the solution, and the
-- declarations used only by the other conjuncts are left out.

-- Problem: A070548: a(n) = Cardinality{ k in range 1 <= k <= n such that Moebius(k) = 1 }.
-- Upstream: formal-conjectures statements/oeis-a070548.lean:0 (declaration OMA.S_oeis_a070548.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- The zeta growth bound adapts the Euler–Maclaurin argument in the Erdős 1063 proof.
-- The RH bound adapts the Lindelof, Perron and Mertens modules cited below.

section

-- Source https://raw.githubusercontent.com/senamakel/erdos-985/9538edb73dc72c8fdc04b4e0df076c8930ee2fba/Erdos985/Analytic/Perron/Kernel.lean

/-!
# The Cesàro–Perron kernel via Mellin inversion

The Mellin transform of `t ↦ max 0 (1 - t)` is `1 / (s (s + 1))` for `0 < re s`, and Mellin
inversion then evaluates `(1/2π) ∫ y^(c+ti) / ((c+ti)(c+ti+1)) dt = max 0 (1 - 1/y)`.
-/

open Complex MeasureTheory Set

namespace Erdos985.Analytic.PerronKernel

/-- The function whose Mellin transform is `1 / (s (s + 1))`. -/
noncomputable def cesaro (t : ℝ) : ℂ := ((max 0 (1 - t) : ℝ) : ℂ)
lemma continuous_cesaro : Continuous cesaro := by
  unfold cesaro; fun_prop
lemma cesaro_eq_on_Ioi {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    cesaro t = indicator (Ioc 0 1) (fun _ => 1 : ℝ → ℂ) t
      - indicator (Ioc 0 1) (fun t => (t : ℂ) ^ (1 : ℂ) : ℝ → ℂ) t := by
  simp only [mem_Ioi] at ht
  unfold cesaro
  by_cases h1 : t ≤ 1
  · have hm : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, h1⟩
    rw [indicator_of_mem hm, indicator_of_mem hm, cpow_one, max_eq_right (by linarith)]
    push_cast; ring
  · have hm : t ∉ Ioc (0 : ℝ) 1 := fun h => h1 h.2
    rw [indicator_of_notMem hm, indicator_of_notMem hm, max_eq_left (by linarith)]
    simp
lemma hasMellin_cesaro {s : ℂ} (hs : 0 < s.re) : HasMellin cesaro s (1 / (s * (s + 1))) := by
  have h1 := hasMellin_one_Ioc hs
  have h2 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp; linarith)
  have h := hasMellin_sub h1.1 h2.1
  rw [h1.2, h2.2] at h
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hval : 1 / s - 1 / (s + 1) = 1 / (s * (s + 1)) := by field_simp; ring
  rw [hval] at h
  refine ⟨?_, ?_⟩
  · have := h.1
    unfold MellinConvergent at this ⊢
    refine this.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [cesaro_eq_on_Ioi ht]
  · rw [← h.2]
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp only [cesaro_eq_on_Ioi ht]
lemma denom_ne_zero (c : ℝ) (hc : 0 < c) (t : ℝ) :
    ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) ≠ 0 := by
  have h0 : ((c : ℂ) + t * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h1 : ((c : ℂ) + t * I + 1) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  exact mul_ne_zero h0 h1
lemma norm_denom_ge (c : ℝ) (hc : 0 < c) (t : ℝ) :
    min (c ^ 2) 1 * (1 + t ^ 2) ≤ ‖((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)‖ := by
  have hs : ‖(c : ℂ) + t * I‖ ^ 2 = c ^ 2 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hs1 : ‖(c : ℂ) + t * I‖ ^ 2 ≤ ‖(c : ℂ) + t * I + 1‖ ^ 2 := by
    rw [hs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith
  have hn1 : ‖(c : ℂ) + t * I‖ ≤ ‖(c : ℂ) + t * I + 1‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hs1
  rw [norm_mul]
  calc min (c ^ 2) 1 * (1 + t ^ 2) ≤ c ^ 2 + t ^ 2 := by
        rcases le_total (c ^ 2) 1 with h | h
        · rw [min_eq_left h]; nlinarith [sq_nonneg t]
        · rw [min_eq_right h]; linarith
    _ = ‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I‖ := by rw [← hs]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn1 (norm_nonneg _)
lemma continuous_inv_denom (c : ℝ) (hc : 0 < c) :
    Continuous fun t : ℝ => 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) :=
  by
  have h1 : Continuous fun t : ℝ => ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) := by
    have h0 : Continuous fun t : ℝ => (c : ℂ) + t * I :=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    exact h0.mul (h0.add continuous_const)
  exact Continuous.div (f := fun _ => (1:ℂ)) continuous_const h1 (denom_ne_zero c hc)
/-- The reciprocal of the denominator is integrable on the vertical line. -/
lemma integrable_inv_denom (c : ℝ) (hc : 0 < c) :
    Integrable fun t : ℝ => 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
  have hm : 0 < min (c ^ 2) 1 := lt_min (by positivity) one_pos
  refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul (min (c ^ 2) 1)⁻¹)
    (continuous_inv_denom c hc).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_div, norm_one]
  have h := norm_denom_ge c hc t
  have hpos : 0 < min (c ^ 2) 1 * (1 + t ^ 2) := by positivity
  calc 1 / ‖((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)‖ ≤ 1 / (min (c ^ 2) 1 * (1 + t ^ 2)) :=
        one_div_le_one_div_of_le hpos h
    _ = (min (c ^ 2) 1)⁻¹ * (1 + t ^ 2)⁻¹ := by rw [one_div, mul_inv]
theorem perron_cesaro_aux (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
      (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = (max 0 (1 - 1 / y) : ℝ) := by
  have hmel : ∀ t : ℝ, mellin cesaro ((c : ℂ) + t * I)
      = 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := fun t =>
    (hasMellin_cesaro (s := (c : ℂ) + t * I) (by simpa using hc)).2
  have hconv : MellinConvergent cesaro (c : ℂ) := (hasMellin_cesaro (by simpa using hc)).1
  have hvert : VerticalIntegrable (mellin cesaro) c := by
    unfold VerticalIntegrable
    simp_rw [hmel]
    exact integrable_inv_denom c hc
  have hinv := mellinInv_mellin_eq (E := ℂ) c cesaro (x := 1 / y) (by positivity) hconv hvert
    continuous_cesaro.continuousAt
  have hint : (∫ t : ℝ,
      (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)))
      = ∫ t : ℝ, (((1 / y : ℝ)) : ℂ) ^ (-((c : ℂ) + t * I)) • mellin cesaro ((c : ℂ) + t * I) := by
    congr 1
    funext t
    rw [hmel t, smul_eq_mul, ofReal_div, ofReal_one, one_div (y : ℂ),
      inv_cpow_ofReal_nonneg hy.le, cpow_neg, inv_inv]
    ring
  rw [hint]
  unfold mellinInv at hinv
  rw [Complex.real_smul] at hinv
  have h2 : ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 / (2 * (Real.pi : ℂ)) := by push_cast; ring
  rw [h2] at hinv
  exact hinv
end Erdos985.Analytic.PerronKernel

-- Source https://raw.githubusercontent.com/senamakel/erdos-985/9538edb73dc72c8fdc04b4e0df076c8930ee2fba/Erdos985/Analytic/Perron/Weighted.lean

/-!
# Perron's formula with the weight `(1 − n/N)`

`(1/2πi) ∫_{(c)} y^s / (s(s+1)) ds = max(0, 1 − 1/y)` for `y > 0`, `c > 0`, and the resulting
weighted Perron formula for an absolutely convergent Dirichlet series.
-/

open Complex MeasureTheory Set Filter

namespace Erdos985.Analytic.PerronKernel
theorem perron_kernel (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = 2 * Real.pi * (if 1 ≤ y then 1 - 1 / y else 0) := by
  have h := perron_cesaro_aux y c hy hc
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have := Real.pi_pos; exact mul_ne_zero two_ne_zero (ofReal_ne_zero.2 this.ne')
  have h' : (∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)))
      = 2 * Real.pi * ((max 0 (1 - 1 / y) : ℝ) : ℂ) := by
    rw [← h, ← mul_assoc, mul_one_div_cancel hpi, one_mul]
  rw [h']
  congr 1
  split_ifs with h1
  · rw [max_eq_right (by rw [sub_nonneg, div_le_one hy]; exact h1)]
  · rw [max_eq_left (by
      rw [sub_nonpos, le_div_iff₀ hy]; linarith)]
/-- The kernel `y^s / (s(s+1))` on the line `re s = c`. -/
noncomputable def K (c y t : ℝ) : ℂ :=
  (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))

lemma norm_K (c y t : ℝ) (hy : 0 < y) :
    ‖K c y t‖ = y ^ c * ‖1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))‖ := by
  unfold K
  rw [div_eq_mul_one_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hy]
  simp
lemma integrable_K (c y : ℝ) (hc : 0 < c) (hy : 0 < y) : Integrable (K c y) := by
  have hcont : Continuous (K c y) := by
    unfold K
    have h0 : Continuous fun t : ℝ => (c : ℂ) + t * I :=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    have h1 : Continuous fun t : ℝ => ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) :=
      h0.mul (h0.add continuous_const)
    exact (h0.const_cpow (Or.inl (ofReal_ne_zero.2 hy.ne'))).div h1 (denom_ne_zero c hc)
  refine Integrable.mono' ((integrable_inv_denom c hc).norm.const_mul (y ^ c))
    hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [norm_K c y t hy]
lemma integral_norm_K (c y : ℝ) (hy : 0 < y) :
    ∫ t : ℝ, ‖K c y t‖ = y ^ c * ∫ t : ℝ, ‖1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))‖ := by
  simp_rw [norm_K c y _ hy]
  rw [integral_const_mul]
lemma term_mul_eq (a : ℕ → ℂ) (c t : ℝ) (N n : ℕ) (hN : 1 ≤ N) :
    LSeries.term a ((c : ℂ) + t * I) n * ((N : ℂ) ^ ((c : ℂ) + t * I)
        / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)))
      = if n = 0 then 0 else a n * K c ((N : ℝ) / n) t := by
  rw [LSeries.term_def]
  split_ifs with hn
  · simp
  · unfold K
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have hnc : (n : ℂ) ^ ((c : ℂ) + t * I) ≠ 0 := by
      rw [cpow_ne_zero_iff]; left; exact_mod_cast hn
    rw [ofReal_div, div_eq_mul_inv ((N : ℝ) : ℂ), ← ofReal_inv, mul_cpow_ofReal_nonneg
      (by positivity) (by positivity), ofReal_inv, inv_cpow_ofReal_nonneg hn0.le, ofReal_natCast,
      ofReal_natCast]
    field_simp
theorem perron_weighted (a : ℕ → ℂ) (c : ℝ) (hc : 0 < c)
    (ha : Summable fun n : ℕ => ‖a n‖ / (n : ℝ) ^ c) (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ioo 0 N, a n * (1 - (n : ℂ) / N)
      = (1 / (2 * Real.pi)) * ∫ t : ℝ, LSeries a ((c : ℂ) + t * I) * (N : ℂ) ^ ((c : ℂ) + t * I)
          / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
  set C := ∫ t : ℝ, ‖1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))‖ with hC
  have hC0 : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : ∀ n : ℕ, n ≠ 0 → (0 : ℝ) < (N : ℝ) / n := fun n hn =>
    div_pos hN0 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
  let G : ℕ → ℝ → ℂ := fun n t => if n = 0 then 0 else a n * K c ((N : ℝ) / n) t
  have hG_int : ∀ n, Integrable (G n) := by
    intro n
    by_cases hn : n = 0
    · simp only [G, hn, ↓reduceIte]; exact integrable_zero _ _ _
    · simp only [G, hn, ↓reduceIte]; exact (integrable_K c _ hc (hpos n hn)).const_mul _
  have hG_norm : ∀ n, ∫ t, ‖G n t‖ = if n = 0 then 0 else ‖a n‖ * (((N : ℝ) / n) ^ c * C) := by
    intro n
    by_cases hn : n = 0
    · simp [G, hn]
    · simp only [G, hn, ↓reduceIte, norm_mul]
      rw [integral_const_mul, integral_norm_K c _ (hpos n hn)]
  have hsum : Summable fun n => ∫ t, ‖G n t‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) (ha.mul_left ((N : ℝ) ^ c * C))
    rw [hG_norm]
    split_ifs with hn
    · have : 0 ≤ ‖a n‖ / (n : ℝ) ^ c := div_nonneg (norm_nonneg _) (by positivity)
      positivity
    · rw [Real.div_rpow hN0.le (Nat.cast_nonneg n)]
      apply le_of_eq
      ring
  have hfun : (fun t : ℝ => LSeries a ((c : ℂ) + t * I) * (N : ℂ) ^ ((c : ℂ) + t * I)
        / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))) = fun t => ∑' n, G n t := by
    funext t
    rw [mul_div_assoc, LSeries, ← tsum_mul_right]
    congr 1
    funext n
    exact term_mul_eq a c t N n hN
  have hGint : ∀ n, ∫ t, G n t = if n = 0 then 0 else
      a n * (2 * Real.pi * ((if 1 ≤ (N : ℝ) / n then 1 - 1 / ((N : ℝ) / n) else 0 : ℝ) : ℂ)) := by
    intro n
    by_cases hn : n = 0
    · simp [G, hn]
    · simp only [G, hn, ↓reduceIte]
      rw [integral_const_mul]
      unfold K
      rw [perron_kernel _ c (hpos n hn) hc]
  rw [hfun, ← integral_tsum_of_summable_integral_norm hG_int hsum]
  simp_rw [hGint]
  rw [tsum_eq_sum (s := Finset.Ioo 0 N), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Ioo] at hn
    have hn0 : n ≠ 0 := by omega
    have hle : 1 ≤ (N : ℝ) / n := by
      rw [one_le_div (Nat.cast_pos.2 (by omega))]; exact_mod_cast hn.2.le
    simp only [hn0, hle, ↓reduceIte]
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    push_cast
    field_simp
  · intro n hn
    rw [Finset.mem_Ioo] at hn
    by_cases hn0 : n = 0
    · simp [hn0]
    · simp only [hn0, ↓reduceIte]
      have hnN : N ≤ n := by omega
      rcases eq_or_lt_of_le hnN with h | h
      · subst h
        have hNc : ((N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn0
        simp [div_self (show (N : ℝ) ≠ 0 by exact_mod_cast hn0)]
      · have hlt : ¬ 1 ≤ (N : ℝ) / n := by
          rw [not_le, div_lt_one (Nat.cast_pos.2 (by omega))]; exact_mod_cast h
        simp [hlt]
end Erdos985.Analytic.PerronKernel

-- Source https://raw.githubusercontent.com/senamakel/erdos-985/9538edb73dc72c8fdc04b4e0df076c8930ee2fba/Erdos985/Analytic/Perron/Bounds.lean

/-!
# Pointwise and integral bounds for the rational Perron kernels on `Re s = c`
-/

open Complex MeasureTheory Set Filter Topology

namespace Erdos985.Analytic.PerronAux

lemma integrable_one_add_abs_rpow {r : ℝ} (hr : 1 < r) (v : ℝ) :
    Integrable fun t : ℝ => (1 + |t - v|) ^ (-r) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := r) (by simpa using hr)
  simpa [Real.norm_eq_abs] using h.comp_sub_right v

end Erdos985.Analytic.PerronAux
section
open Filter Real
open scoped Nat Topology

namespace OMA.OeisA070548

private lemma zetaFractionalTailMeasurable : ∀ s : ℂ,
    MeasureTheory.AEStronglyMeasurable
      (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
  intro s
  have h1 : Measurable (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_id.sub (measurable_from_top.comp Nat.floor_mono.measurable))
  have h2 : Measurable (fun t : ℝ => Complex.exp ((Real.log t : ℂ) * -(s + 1))) :=
    Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp Real.measurable_log).mul_const (-(s + 1)))
  have h_ae : (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * Complex.exp ((Real.log t : ℂ) * -(s + 1)))
      =ᵐ[MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))]
      (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
    rw [Complex.cpow_def_of_ne_zero ht_ne, Complex.ofReal_log (le_of_lt ht0)]
  exact (h1.mul h2).aestronglyMeasurable.congr h_ae

private lemma zetaFractionalTailIntegrable : ∀ {s : ℂ}, 1 / 4 < s.re →
    MeasureTheory.IntegrableOn
      (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (Set.Ioi (1 : ℝ)) := by
  intro s hs
  have h_dom : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-5 / 4 : ℝ)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-5 / 4 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)
  refine h_dom.mono' (zetaFractionalTailMeasurable s) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 1 < t := ht
  have ht0 : 0 < t := by linarith
  have h_floor_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (le_of_lt ht0)
  have h_lt_floor : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
  have h_norm1 : ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have h_norm2 : ‖(t : ℂ) ^ (-(s + 1))‖ ≤ t ^ (-5 / 4 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have h_re : (-(s + 1)).re ≤ -5 / 4 := by
      simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
      linarith
    exact Real.rpow_le_rpow_of_exponent_le (le_of_lt ht1) h_re
  calc ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖
    _ = ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)‖ * ‖(t : ℂ) ^ (-(s + 1))‖ := norm_mul _ _
    _ ≤ 1 * t ^ (-5 / 4 : ℝ) := mul_le_mul h_norm1 h_norm2 (norm_nonneg _) zero_le_one
    _ = t ^ (-5 / 4 : ℝ) := one_mul _

private lemma zetaEulerMaclaurinRight : ∀ {s : ℂ}, 1 < s.re →
    (s - 1) * riemannZeta s - s =
      -s * (s - 1) * ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  intro s hs
  have h_bigO : (fun n : ℕ => ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards with n
    simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one,
      Real.rpow_one, one_mul, le_refl]
  have h_ls := LSeries_eq_mul_integral_of_nonneg (fun _ : ℕ => (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1) hs h_bigO (fun _ => by norm_num)
  have h_lhs : LSeries (fun _ : ℕ => ((1 : ℝ) : ℂ)) s = riemannZeta s := by
    have h_f1 : (fun _ : ℕ => ((1 : ℝ) : ℂ)) = 1 := by
      ext n
      simp
    rw [h_f1, LSeries_one_eq_riemannZeta hs]
  rw [h_lhs] at h_ls
  have h_t_pow : ∀ t ∈ Set.Ioi (1 : ℝ),
      (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [Set.mem_Ioi.mp ht])
    calc (t : ℂ) * (t : ℂ) ^ (-(s + 1))
      _ = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-(s + 1)) := by rw [Complex.cpow_one]
      _ = (t : ℂ) ^ ((1 : ℂ) + -(s + 1)) := (Complex.cpow_add _ _ ht0).symm
      _ = (t : ℂ) ^ (-s) := by congr 1; ring
  have h_neg_s_re : (-s).re < -1 := by
    rw [Complex.neg_re]
    linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have : (s - 1).re = 0 := by rw [h, Complex.zero_re]
    rw [Complex.sub_re, Complex.one_re] at this
    linarith
  have h_int_t_val : ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = 1 / (s - 1) := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h_t_pow]
    rw [integral_Ioi_cpow_of_lt h_neg_s_re (by norm_num : (0 : ℝ) < 1)]
    simp only [Complex.ofReal_one, Complex.one_cpow]
    have h_neg_eq : -s + 1 = -(s - 1) := by ring
    rw [h_neg_eq, neg_div_neg_eq]
  have h_int_t : MeasureTheory.IntegrableOn
      (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_cpow_of_lt h_neg_s_re (by norm_num : (0 : ℝ) < 1)).congr_fun
      (fun t ht => (h_t_pow t ht).symm) measurableSet_Ioi
  have h_int_frac : MeasureTheory.IntegrableOn
      (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) :=
    zetaFractionalTailIntegrable (by linarith)
  have h_fun_eq :
      (fun t : ℝ => (∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, ((1 : ℝ) : ℂ)) * (t : ℂ) ^ (-(s + 1))) =
      (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-(s + 1)) -
        ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
    ext t
    simp only [Complex.ofReal_one, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
      nsmul_eq_mul, mul_one, Complex.ofReal_sub, Complex.ofReal_natCast]
    ring
  rw [h_fun_eq, MeasureTheory.integral_sub h_int_t h_int_frac, h_int_t_val] at h_ls
  have h_inv : (s - 1) * (1 / (s - 1)) = 1 := mul_one_div_cancel hs1
  calc (s - 1) * riemannZeta s - s
    _ = (s - 1) * (s * (1 / (s - 1) -
        ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))) - s := by
      rw [h_ls]
    _ = s * ((s - 1) * (1 / (s - 1))) - s -
        s * (s - 1) * ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
      ring
    _ = -s * (s - 1) * ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
      rw [h_inv]
      ring

private lemma zetaFractionalMellinDifferentiable :
    DifferentiableOn ℂ
      (fun s : ℂ => ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      {s : ℂ | 1 / 4 < s.re} := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))
  let U : Set ℂ := {s : ℂ | 1 / 4 < s.re}
  let F : ℂ → ℝ → ℂ := fun s t => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))
  let F' : ℂ → ℝ → ℂ := fun s t =>
    ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * ((t : ℂ) ^ (-(s + 1)) * Complex.log (t : ℂ) * (-1))
  let bound : ℝ → ℝ := fun t => 8 * t ^ (-9 / 8 : ℝ)
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  intro s₀ hs₀
  have hU_nhds : U ∈ nhds s₀ := hU_open.mem_nhds hs₀
  have hF_meas : ∀ᶠ s in nhds s₀, MeasureTheory.AEStronglyMeasurable (F s) μ :=
    Filter.Eventually.of_forall zetaFractionalTailMeasurable
  have hF_int : MeasureTheory.Integrable (F s₀) μ := zetaFractionalTailIntegrable hs₀
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' s₀) μ := by
    have h_log : Measurable (fun t : ℝ => (Real.log t : ℂ) * (-1 : ℂ)) :=
      (Complex.continuous_ofReal.measurable.comp Real.measurable_log).mul_const (-1 : ℂ)
    have h_ae : (fun t : ℝ => F s₀ t * ((Real.log t : ℂ) * (-1 : ℂ))) =ᵐ[μ] F' s₀ := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      dsimp [F, F']
      rw [Complex.ofReal_log (le_of_lt ht0)]
      ring
    exact ((zetaFractionalTailMeasurable s₀).mul h_log.aestronglyMeasurable).congr h_ae
  have h_bound : ∀ᵐ t ∂μ, ∀ s ∈ U, ‖F' s t‖ ≤ bound t := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht s hs
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := by linarith
    have h_floor_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (le_of_lt ht0)
    have h_lt_floor : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    have h_norm1 : ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have h_norm2 : ‖(t : ℂ) ^ (-(s + 1))‖ ≤ t ^ (-5 / 4 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have h_re : (-(s + 1)).re ≤ -5 / 4 := by
        have : 1 / 4 < s.re := hs
        simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
        linarith
      exact Real.rpow_le_rpow_of_exponent_le (le_of_lt ht1) h_re
    have h_log_nonneg : 0 ≤ Real.log t := Real.log_nonneg (le_of_lt ht1)
    have h_log_bound : Real.log t ≤ 8 * t ^ (1 / 8 : ℝ) := by
      have h_rpow_pos : 0 < t ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos ht0 (1 / 8)
      have h_log_rpow : Real.log (t ^ (1 / 8 : ℝ)) = (1 / 8 : ℝ) * Real.log t :=
        Real.log_rpow ht0 (1 / 8)
      have h_log_le : Real.log (t ^ (1 / 8 : ℝ)) ≤ t ^ (1 / 8 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos h_rpow_pos
      linarith
    have h_norm3 : ‖Complex.log (t : ℂ)‖ ≤ 8 * t ^ (1 / 8 : ℝ) := by
      rw [← Complex.ofReal_log (le_of_lt ht0), Complex.norm_real, Real.norm_of_nonneg h_log_nonneg]
      exact h_log_bound
    have h_prod : ‖(t : ℂ) ^ (-(s + 1))‖ * ‖Complex.log (t : ℂ)‖ ≤
        t ^ (-5 / 4 : ℝ) * (8 * t ^ (1 / 8 : ℝ)) :=
      mul_le_mul h_norm2 h_norm3 (norm_nonneg _) (Real.rpow_nonneg (le_of_lt ht0) _)
    calc ‖F' s t‖
      _ = ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)‖ * (‖(t : ℂ) ^ (-(s + 1))‖ * ‖Complex.log (t : ℂ)‖ * ‖(-1 : ℂ)‖) := by
        dsimp [F']
        rw [norm_mul, norm_mul, norm_mul]
      _ = ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)‖ * (‖(t : ℂ) ^ (-(s + 1))‖ * ‖Complex.log (t : ℂ)‖) := by
        rw [norm_neg, norm_one, mul_one]
      _ ≤ 1 * (t ^ (-5 / 4 : ℝ) * (8 * t ^ (1 / 8 : ℝ))) :=
        mul_le_mul h_norm1 h_prod (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = 8 * (t ^ (-5 / 4 : ℝ) * t ^ (1 / 8 : ℝ)) := by ring
      _ = 8 * t ^ (-9 / 8 : ℝ) := by
        rw [← Real.rpow_add ht0]
        norm_num
  have h_bound_int : MeasureTheory.Integrable bound μ :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-9 / 8 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)).const_mul 8
  have h_deriv : ∀ᵐ t ∂μ, ∀ s ∈ U, HasDerivAt (fun w => F w t) (F' s t) s := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht s _hs
    have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
    have hd1 : HasDerivAt (fun w : ℂ => -(w + 1)) (-1) s :=
      ((hasDerivAt_id s).add_const (1 : ℂ)).neg
    have hd2 : HasDerivAt (fun w : ℂ => (t : ℂ) ^ (-(w + 1)))
        ((t : ℂ) ^ (-(s + 1)) * Complex.log (t : ℂ) * (-1)) s :=
      hd1.const_cpow (Or.inl ht_ne)
    exact hd2.const_mul ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)
  have h_main := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hU_nhds hF_meas hF_int hF'_meas h_bound h_bound_int h_deriv).2
  exact h_main.differentiableAt.differentiableWithinAt

private lemma zetaPoleRemovedDifferentiable :
    Differentiable ℂ (fun s : ℂ => if s = 1 then (1 : ℂ) else (s - 1) * riemannZeta s) := by
  rw [← differentiableOn_univ]
  apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c := 1) Filter.univ_mem).mp
  constructor
  · intro s hs
    have hs1 : s ≠ 1 := hs.2
    have h_diff : DifferentiableAt ℂ (fun w : ℂ => (w - 1) * riemannZeta w) s :=
      ((differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hs1))
    have h_eq : (fun w : ℂ => if w = 1 then (1 : ℂ) else (w - 1) * riemannZeta w) =ᶠ[nhds s]
        (fun w : ℂ => (w - 1) * riemannZeta w) := by
      filter_upwards [isOpen_ne.mem_nhds hs1] with w hw
      exact if_neg hw
    exact (h_eq.differentiableAt_iff.mpr h_diff).differentiableWithinAt
  · rw [← continuousWithinAt_compl_self]
    have h_tendsto : Tendsto (fun w : ℂ => (w - 1) * riemannZeta w) (nhdsWithin 1 {1}ᶜ) (nhds 1) :=
      riemannZeta_residue_one
    have h_eq : (fun w : ℂ => (w - 1) * riemannZeta w) =ᶠ[nhdsWithin 1 {1}ᶜ]
        (fun w : ℂ => if w = 1 then (1 : ℂ) else (w - 1) * riemannZeta w) := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (if_neg (Set.mem_compl_singleton_iff.mp hw)).symm
    have h1 : (if (1 : ℂ) = 1 then (1 : ℂ) else (1 - 1) * riemannZeta 1) = 1 := if_pos rfl
    rw [ContinuousWithinAt, h1]
    exact h_tendsto.congr' h_eq

private lemma zetaFractionalMellinBound : ∀ {s : ℂ}, 1 / 2 ≤ s.re →
    ‖∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤ 2 := by
  intro s hs
  let F : ℝ → ℂ := fun t => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))
  have h_norm_int : ‖∫ t in Set.Ioi (1 : ℝ), F t‖ ≤ ∫ t in Set.Ioi (1 : ℝ), ‖F t‖ :=
    MeasureTheory.norm_integral_le_integral_norm F
  have h_ae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))),
      ‖F t‖ ≤ t ^ (-3 / 2 : ℝ) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := by linarith
    have h_floor_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (le_of_lt ht0)
    have h_lt_floor : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    have h_frac_nonneg : 0 ≤ t - (⌊t⌋₊ : ℝ) := by linarith
    have h_frac_le : t - (⌊t⌋₊ : ℝ) ≤ 1 := by linarith
    have h_norm1 : ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg h_frac_nonneg]
      exact h_frac_le
    have h_norm2 : ‖(t : ℂ) ^ (-(s + 1))‖ ≤ t ^ (-3 / 2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have h_re : (-(s + 1)).re ≤ -3 / 2 := by
        simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
        linarith
      exact Real.rpow_le_rpow_of_exponent_le (le_of_lt ht1) h_re
    calc ‖F t‖
      _ = ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)‖ * ‖(t : ℂ) ^ (-(s + 1))‖ := norm_mul _ _
      _ ≤ 1 * t ^ (-3 / 2 : ℝ) := mul_le_mul h_norm1 h_norm2 (norm_nonneg _) zero_le_one
      _ = t ^ (-3 / 2 : ℝ) := one_mul _
  have h_int : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-3 / 2 : ℝ)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)
  have h_mono : ∫ t in Set.Ioi (1 : ℝ), ‖F t‖ ≤ ∫ t in Set.Ioi (1 : ℝ), t ^ (-3 / 2 : ℝ) :=
    MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall (fun t => norm_nonneg (F t))) h_int h_ae
  have h_eval : ∫ t in Set.Ioi (1 : ℝ), t ^ (-3 / 2 : ℝ) = 2 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)]
    norm_num
  linarith

theorem riemannZeta_norm_le_on_half_plane : ∀ {s : ℂ}, 1 / 2 ≤ s.re → s ≠ 1 →
      ‖riemannZeta s‖ ≤ 1 / ‖s - 1‖ + 2 * ‖s‖ + 1 :=
by
  intro s hs_re hs1
  let U : Set ℂ := {w : ℂ | 1 / 4 < w.re}
  let J : ℂ → ℂ := fun w => ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))
  let h : ℂ → ℂ := fun w => if w = 1 then (1 : ℂ) else (w - 1) * riemannZeta w
  let L : ℂ → ℂ := fun w => h w - w
  let R : ℂ → ℂ := fun w => -w * (w - 1) * J w
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := convex_halfSpace_gt Complex.reCLM.isLinear (1 / 4)
  have hU_pre : IsPreconnected U := hU_conv.isPreconnected
  have hL_diff : Differentiable ℂ L := zetaPoleRemovedDifferentiable.sub differentiable_id
  have hL_an : AnalyticOnNhd ℂ L U := hL_diff.differentiableOn.analyticOnNhd hU_open
  have hR_diff : DifferentiableOn ℂ R U :=
    ((differentiableOn_id.neg.mul (differentiableOn_id.sub (differentiableOn_const 1))).mul
      zetaFractionalMellinDifferentiable)
  have hR_an : AnalyticOnNhd ℂ R U := hR_diff.analyticOnNhd hU_open
  have h2_mem : (2 : ℂ) ∈ U := by
    simp only [U, Set.mem_setOf_eq]
    norm_num
  have h_ev : L =ᶠ[nhds (2 : ℂ)] R := by
    have hV_open : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2_V : (2 : ℂ) ∈ {w : ℂ | 1 < w.re} := by
      simp only [Set.mem_setOf_eq]
      norm_num
    filter_upwards [hV_open.mem_nhds h2_V] with w hw
    have hw1 : w ≠ 1 := by
      intro h_eq
      rw [h_eq, Complex.one_re] at hw
      exact lt_irrefl 1 hw
    dsimp [L, R, h, J]
    rw [if_neg hw1]
    exact zetaEulerMaclaurinRight hw
  have h_eqOn : Set.EqOn L R U :=
    hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an hU_pre h2_mem h_ev
  have hs_U : s ∈ U := by
    simp only [U, Set.mem_setOf_eq]
    linarith
  have h_LR : L s = R s := h_eqOn hs_U
  dsimp [L, R, h] at h_LR
  rw [if_neg hs1] at h_LR
  have hs_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h_zeta_eq : riemannZeta s = 1 / (s - 1) - s * J s + 1 := by
    apply mul_left_cancel₀ hs_sub
    calc (s - 1) * riemannZeta s
      _ = -s * (s - 1) * J s + s := eq_add_of_sub_eq h_LR
      _ = (s - 1) * (1 / (s - 1) - s * J s + 1) := by
        linear_combination -mul_one_div_cancel hs_sub
  have hJ_bound : ‖J s‖ ≤ 2 := zetaFractionalMellinBound hs_re
  have h_tri1 : ‖1 / (s - 1) - s * J s + 1‖ ≤ ‖1 / (s - 1) - s * J s‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
  have h_tri2 : ‖1 / (s - 1) - s * J s‖ ≤ ‖1 / (s - 1)‖ + ‖s * J s‖ := norm_sub_le _ _
  rw [norm_div, norm_one, norm_mul] at h_tri2
  rw [norm_one] at h_tri1
  rw [h_zeta_eq]
  nlinarith [norm_nonneg s]

end OMA.OeisA070548
end

-- Source https://raw.githubusercontent.com/senamakel/lindelof-rh/9165bfeceeed8b3638ed4928e32e58d7d8c58b30/Lindelof/RH.lean

/-!
# Step 1: RH in usable forms

* `riemannZeta_ne_zero_of_RH`, `riemannZeta₁_ne_zero_of_RH`: no zeros right of the critical line.
* `xiZeta_zero_re_of_RH`: every zero of `ξ` lies on the critical line.
-/

namespace Lindelof

open Complex
/-- RH: `ζ` has no zeros with `Re s > 1/2` (other than the junk value at the pole). -/
theorem riemannZeta_ne_zero_of_RH (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re)
    (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  intro h
  have htriv : ¬∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    simp at hs
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have := hRH s h htriv hs1
  linarith
/-- RH: the entire function `ζ₁(s) = (s - 1) ζ(s)` has no zeros with `Re s > 1/2`. -/
theorem riemannZeta₁_ne_zero_of_RH (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    riemannZeta₁ s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1; simp [riemannZeta₁_one]
  · intro h
    apply riemannZeta_ne_zero_of_RH hRH hs hs1
    rw [riemannZeta_eq_inv_sub_mul hs1, h, mul_zero]
end Lindelof
-- Source https://raw.githubusercontent.com/senamakel/lindelof-rh/9165bfeceeed8b3638ed4928e32e58d7d8c58b30/Lindelof/LogZeta.lean

/-!
# Step 5: a logarithm of `ζ₁(s) / (s + 1)` on `Re s > 1/2`
`ζ₁(s) / (s + 1) = ζ(s) (s - 1)/(s + 1)` is holomorphic and, under RH, nonvanishing on the
half-plane; the half-plane is simply connected, so it has a holomorphic logarithm. Normalized
against the Euler product, that logarithm is bounded on `2 ≤ σ ≤ 5`. (Dividing by `s + 1`
removes the `log (s - 1)` growth, which would otherwise spoil the three-lines step.)
-/

namespace Lindelof

open Complex Set Filter Topology ArithmeticFunction
/-- The half-plane `Re s > 1/2`. -/
def halfPlane : Set ℂ := {s | 1 / 2 < s.re}

/-- The function whose logarithm we take: `ζ₁(s) / (s + 1)`. -/
noncomputable def zetaQ (s : ℂ) : ℂ := riemannZeta₁ s / (s + 1)
/-- Two distinct solutions of `exp z = 1` are at least `2π` apart. -/
lemma two_pi_le_norm_sub_of_exp_eq_one {z w : ℂ} (hz : exp z = 1) (hw : exp w = 1)
    (hne : z ≠ w) : 2 * Real.pi ≤ ‖z - w‖ := by
  have h : exp (z - w) = 1 := by rw [exp_sub, hz, hw, div_one]
  obtain ⟨n, hn⟩ := exp_eq_one_iff.mp h
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hne (sub_eq_zero.mp (by simpa using hn))
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
  rw [hn, norm_mul, norm_intCast, norm_mul, norm_mul, norm_I, mul_one, norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_ofNat]
  nlinarith [Real.pi_pos]
/-- The solution set of `exp z = 1` is discrete. -/
lemma isDiscrete_exp_eq_one : IsDiscrete {z : ℂ | exp z = 1} :=
  ⟨DiscreteTopology.of_forall_le_dist (r := 2 * Real.pi) (by positivity) fun a b hab => by
    show 2 * Real.pi ≤ dist a b
    rw [Subtype.dist_eq, dist_eq_norm]
    exact two_pi_le_norm_sub_of_exp_eq_one a.2 b.2 (Subtype.coe_injective.ne hab)⟩
/-- Two continuous logarithms of the same function on a preconnected set differ by a
constant. -/
lemma sub_eq_sub_of_exp_eq {U : Set ℂ} (hU : IsPreconnected U) {f g : ℂ → ℂ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) (h : ∀ s ∈ U, exp (f s) = exp (g s))
    {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) : f x - g x = f y - g y :=
  hU.constant_of_mapsTo isDiscrete_exp_eq_one (hf.sub hg)
    (fun s hs => by simp [exp_sub, h s hs]) hx hy
/-- A continuous logarithm of a holomorphic function on an open set is holomorphic. -/
lemma differentiableOn_of_exp_eq {U : Set ℂ} (hU : IsOpen U) {g M : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) (hM : ContinuousOn M U) (h : ∀ s ∈ U, exp (M s) = g s) :
    DifferentiableOn ℂ M U := by
  intro s₀ hs₀
  have hg0 : g s₀ ≠ 0 := by rw [← h s₀ hs₀]; exact exp_ne_zero _
  have hgd : ∀ s ∈ U, DifferentiableAt ℂ g s := fun s hs => hg.differentiableAt (hU.mem_nhds hs)
  have hcont : ContinuousAt (fun s => g s / g s₀) s₀ := (hgd s₀ hs₀).continuousAt.div_const _
  have hball : Metric.ball (1 : ℂ) 1 ∈ 𝓝 (g s₀ / g s₀) := by
    rw [div_self hg0]; exact Metric.ball_mem_nhds _ one_pos
  have hev : ∀ᶠ s in 𝓝 s₀, s ∈ U ∧ g s / g s₀ ∈ Metric.ball (1 : ℂ) 1 :=
    (hU.eventually_mem hs₀).and (hcont.preimage_mem_nhds hball)
  obtain ⟨ε, hε, hB⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have hslit : ∀ s ∈ Metric.ball s₀ ε, g s / g s₀ ∈ slitPlane := by
    intro s hs
    have h1 := (hB s hs).2
    rw [Metric.mem_ball, dist_eq_norm] at h1
    refine mem_slitPlane_iff.mpr (Or.inl ?_)
    have := (abs_re_le_norm (g s / g s₀ - 1)).trans_lt h1
    rw [sub_re, one_re] at this
    linarith [neg_abs_le ((g s / g s₀).re - 1)]
  set L : ℂ → ℂ := fun s => log (g s / g s₀) + M s₀ with hL
  have hLd : ∀ s ∈ Metric.ball s₀ ε, DifferentiableAt ℂ L s := fun s hs =>
    (((hgd s (hB s hs).1).div_const _).clog (hslit s hs)).add_const _
  have hLc : ContinuousOn L (Metric.ball s₀ ε) := fun s hs =>
    (hLd s hs).continuousAt.continuousWithinAt
  have hMc : ContinuousOn M (Metric.ball s₀ ε) :=
    hM.mono fun s hs => (hB s hs).1
  have hexp : ∀ s ∈ Metric.ball s₀ ε, exp (M s) = exp (L s) := by
    intro s hs
    rw [hL, exp_add, exp_log ((div_ne_zero_iff.mpr ⟨?_, hg0⟩)), h s (hB s hs).1, h s₀ hs₀,
      div_mul_cancel₀ _ hg0]
    rw [← h s (hB s hs).1]; exact exp_ne_zero _
  have hs₀B : s₀ ∈ Metric.ball s₀ ε := Metric.mem_ball_self hε
  have heq : ∀ s ∈ Metric.ball s₀ ε, M s = L s := by
    intro s hs
    have := sub_eq_sub_of_exp_eq (convex_ball s₀ ε).isPreconnected hMc hLc hexp hs hs₀B
    simp only [hL, div_self hg0, log_one, zero_add, sub_self] at this
    exact sub_eq_zero.mp this
  have hevEq : M =ᶠ[𝓝 s₀] L :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds s₀ hε) heq
  exact ((hLd s₀ hs₀B).congr_of_eventuallyEq hevEq).differentiableWithinAt
/-- The coefficients `Λ(n) / log n` of `log ζ`. -/
noncomputable def logZetaCoeff : ℕ → ℂ := fun n ↦ Λ n / Real.log n

lemma norm_logZetaCoeff_le (n : ℕ) : ‖logZetaCoeff n‖ ≤ 1 := by
  simp only [logZetaCoeff, norm_div, norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg vonMangoldt_nonneg, abs_of_nonneg (Real.log_natCast_nonneg n)]
  exact div_le_one_of_le₀ vonMangoldt_le_log (Real.log_natCast_nonneg n)
lemma LSeriesSummable_logZetaCoeff {s : ℂ} (hs : 1 < s.re) : LSeriesSummable logZetaCoeff s :=
  LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => norm_logZetaCoeff_le n) hs
lemma continuousOn_LSeries_logZetaCoeff :
    ContinuousOn (LSeries logZetaCoeff) {s | 1 < s.re} := by
  refine (LSeries_differentiableOn logZetaCoeff).continuousOn.mono fun s (hs : 1 < s.re) => ?_
  show LSeries.abscissaOfAbsConv logZetaCoeff < s.re
  refine lt_of_le_of_lt ?_ (EReal.coe_lt_coe_iff.mpr hs)
  exact LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
    LSeriesSummable_logZetaCoeff (by simpa using hy)
lemma norm_LSeries_logZetaCoeff_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖LSeries logZetaCoeff s‖ ≤ ∑' n, ‖LSeries.term logZetaCoeff 2 n‖ := by
  have h2 : Summable (LSeries.term logZetaCoeff 2) :=
    LSeriesSummable_logZetaCoeff (by norm_num)
  have hs' : Summable (LSeries.term logZetaCoeff s) :=
    LSeriesSummable_logZetaCoeff (by linarith)
  have hpoint (n : ℕ) : ‖LSeries.term logZetaCoeff s n‖ ≤ ‖LSeries.term logZetaCoeff 2 n‖ :=
    LSeries.norm_term_le_of_re_le_re logZetaCoeff (s := 2) (s' := s) (by simpa using hs) n
  have hsum := hs'.norm.tsum_le_tsum hpoint h2.norm
  unfold LSeries
  exact (norm_tsum_le_tsum_norm hs'.norm).trans hsum
/-- The logarithm of `(s - 1)/(s + 1)` used for normalization is bounded on `σ ≥ 2`. -/
lemma norm_log_sub_log_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖log (s - 1) - log (s + 1)‖ ≤ Real.log 3 + 2 * Real.pi := by
  refine (norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
  · rw [sub_re, log_re, log_re]
    set a := ‖s - 1‖
    set b := ‖s + 1‖
    have ha : 1 ≤ a := by
      have := re_le_norm (s - 1); rw [sub_re, one_re] at this; linarith
    have hb : 1 ≤ b := by
      have := re_le_norm (s + 1); rw [add_re, one_re] at this; linarith
    have hab : b ≤ a + 2 := by
      have := norm_add_le (s - 1) 2; rw [show s - 1 + 2 = s + 1 by ring] at this
      simpa using this
    have hba : a ≤ b + 2 := by
      have := norm_sub_le (s + 1) 2; rw [show s + 1 - 2 = s - 1 by ring] at this
      simpa using this
    have h1 : Real.log b ≤ Real.log 3 + Real.log a := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log a ≤ Real.log 3 + Real.log b := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    rw [abs_le]; constructor <;> linarith
  · rw [sub_im, log_im, log_im]
    have := abs_arg_le_pi (s - 1)
    have := abs_arg_le_pi (s + 1)
    rw [abs_le] at *
    constructor <;> linarith
theorem exists_log_zetaQ (hRH : RiemannHypothesis) :
    ∃ M : ℂ → ℂ, DifferentiableOn ℂ M halfPlane ∧
      (∀ s ∈ halfPlane, exp (M s) = zetaQ s) ∧
      ∃ C : ℝ, ∀ s : ℂ, 2 ≤ s.re → s.re ≤ 5 → ‖M s‖ ≤ C := by
  have hne1 : ∀ s ∈ halfPlane, s + 1 ≠ 0 := by
    intro s (hs : 1 / 2 < s.re) h
    have := congrArg re h; simp at this; linarith
  have hzd : DifferentiableOn ℂ zetaQ halfPlane :=
    differentiable_riemannZeta₁.differentiableOn.div
      (differentiableOn_id.add_const 1) hne1
  have hz0 : ∀ s ∈ halfPlane, zetaQ s ≠ 0 := fun s hs =>
    div_ne_zero (riemannZeta₁_ne_zero_of_RH hRH hs) (hne1 s hs)
  have hopen : IsOpen halfPlane := isOpen_lt continuous_const continuous_re
  have hsc : IsSimplyConnected halfPlane := by
    have : ContractibleSpace halfPlane := (convex_halfSpace_re_gt (1 / 2 : ℝ)).contractibleSpace
      ⟨2, show (1 / 2 : ℝ) < (2 : ℂ).re by norm_num⟩
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨M₀, hM₀c, hM₀e⟩ := exists_continuousOn_eqOn_exp_comp hsc hopen hzd.continuousOn
    (by rintro ⟨s, hs, h0⟩; exact hz0 s hs h0)
  have hM₀e' : ∀ s ∈ halfPlane, exp (M₀ s) = zetaQ s := fun s hs => hM₀e hs
  -- the Euler-product logarithm on `σ > 1`
  set V : Set ℂ := {s | 1 < s.re} with hV
  let G : ℂ → ℂ := fun s => log (s - 1) - log (s + 1) + LSeries logZetaCoeff s
  have hVH : V ⊆ halfPlane := fun s (hs : 1 < s.re) =>
    show 1 / 2 < s.re by linarith
  have hGc : ContinuousOn G V := by
    refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) continuousOn_LSeries_logZetaCoeff
    · exact (continuousOn_id.sub continuousOn_const).clog fun s (hs : 1 < s.re) =>
        mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
    · exact (continuousOn_id.add continuousOn_const).clog fun s (hs : 1 < s.re) =>
        mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have hGe : ∀ s ∈ V, exp (M₀ s) = exp (G s) := by
    intro s (hs : 1 < s.re)
    have hs1 : s ≠ 1 := by rintro rfl; simp at hs
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hs2 : s + 1 ≠ 0 := hne1 s (hVH hs)
    rw [hM₀e' s (hVH hs)]
    simp only [G, exp_add, exp_sub, exp_log hs1', exp_log hs2]
    rw [show LSeries logZetaCoeff s = LSeries (fun n : ℕ ↦ (Λ n / Real.log n : ℂ)) s from rfl,
      riemannZeta_eq_exp_LSeries hs, riemannZeta_eq_inv_sub_mul hs1, zetaQ]
    field_simp
  have h2V : (2 : ℂ) ∈ V := show (1 : ℝ) < (2 : ℂ).re by norm_num
  set c := M₀ 2 - G 2 with hc
  have hconst : ∀ s ∈ V, M₀ s - G s = c := fun s hs =>
    sub_eq_sub_of_exp_eq (convex_halfSpace_re_gt (1 : ℝ)).isPreconnected
      (hM₀c.mono hVH) hGc hGe hs h2V
  have hc1 : exp c = 1 := by
    rw [hc, exp_sub, hGe 2 h2V, div_self (exp_ne_zero _)]
  refine ⟨fun s => M₀ s - c, ?_, ?_, ?_⟩
  · exact (differentiableOn_of_exp_eq hopen hzd hM₀c hM₀e').sub_const c
  · intro s hs
    simp only [exp_sub, hc1, div_one, hM₀e' s hs]
  · refine ⟨Real.log 3 + 2 * Real.pi + ∑' n, ‖LSeries.term logZetaCoeff 2 n‖, ?_⟩
    intro s hs _
    have hsV : s ∈ V := show 1 < s.re by linarith
    have : M₀ s - c = G s := by rw [← hconst s hsV]; ring
    show ‖M₀ s - c‖ ≤ _
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add (norm_log_sub_log_le hs)
      (norm_LSeries_logZetaCoeff_le hs))
end Lindelof

-- Source https://raw.githubusercontent.com/senamakel/lindelof-rh/9165bfeceeed8b3638ed4928e32e58d7d8c58b30/Lindelof/BorelCaratheodory.lean

/-!
# Step 6: Borel–Carathéodory gives `‖M s‖ ≪_δ log (|t| + 2)` on `σ ≥ 1/2 + δ`

`Re M = log |zetaQ| ≤ C log (|t| + 2)` by `norm_zeta_le_poly`; apply
`Complex.borelCaratheodory` on discs centred at `5/2 + it` of radius `2 - δ/2`.
-/

namespace Lindelof

open Complex Metric
/-- `zetaQ` is continuous on `Re s > -1`. -/
theorem continuousOn_zetaQ : ContinuousOn zetaQ {s : ℂ | -1 < s.re} := by
  intro s hs
  apply ContinuousAt.continuousWithinAt
  apply (differentiable_riemannZeta₁.continuous.continuousAt).div (by fun_prop)
  intro h
  have := congrArg Complex.re h
  simp at this
  simp only [Set.mem_ofPred_eq] at hs
  linarith
/-- For `Re s ≥ 0` and `s ≠ 1`, `‖zetaQ s‖ ≤ ‖ζ s‖`. -/
theorem norm_zetaQ_le_norm_zeta {s : ℂ} (hs : 0 ≤ s.re) (hs1 : s ≠ 1) :
    ‖zetaQ s‖ ≤ ‖riemannZeta s‖ := by
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hadd : s + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h1 : riemannZeta₁ s = (s - 1) * riemannZeta s := by
    rw [riemannZeta_eq_inv_sub_mul hs1]; field_simp
  have hle : ‖s - 1‖ ≤ ‖s + 1‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp; nlinarith
  have hpos : 0 < ‖s + 1‖ := norm_pos_iff.mpr hadd
  rw [zetaQ, h1, norm_div, norm_mul, div_le_iff₀ hpos]
  calc ‖s - 1‖ * ‖riemannZeta s‖ ≤ ‖s + 1‖ * ‖riemannZeta s‖ := by gcongr
    _ = _ := by ring
/-- Under RH, `‖zetaQ s‖ ≤ K (|t| + 2)` on `1/2 ≤ σ ≤ 5`. -/
theorem norm_zetaQ_le :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 5 → ‖zetaQ s‖ ≤ K * (|s.im| + 2) := by
  have hC (s : ℂ) (hs : 1 / 2 ≤ s.re) (hs5 : s.re ≤ 5) (ht : 1 ≤ |s.im|) :
      ‖riemannZeta s‖ ≤ (14 : ℝ) * |s.im| := by
    have hs1 : s ≠ 1 := by rintro rfl; norm_num at ht
    have hnorm : ‖s‖ ≤ 5 + |s.im| := by
      have h := norm_le_abs_re_add_abs_im s
      rw [abs_of_nonneg (by linarith)] at h
      linarith
    have hden : 1 ≤ ‖s - 1‖ := by
      have h := abs_im_le_norm (s - 1)
      simp only [sub_im, one_im, sub_zero] at h
      exact ht.trans h
    have hinv := (div_le_one (by positivity : 0 < ‖s - 1‖)).2 hden
    linarith [OMA.OeisA070548.riemannZeta_norm_le_on_half_plane hs hs1]
  let C : ℝ := 14
  have hcpt : IsCompact (closedBall (3 : ℂ) (7 / 2)) := isCompact_closedBall _ _
  have hcont : ContinuousOn zetaQ (closedBall (3 : ℂ) (7 / 2)) := by
    refine continuousOn_zetaQ.mono fun z hz => ?_
    have h1 := abs_re_le_norm (z - 3)
    rw [mem_closedBall, dist_eq_norm] at hz
    simp only [sub_re, Set.mem_ofPred_eq] at h1 ⊢
    norm_num at h1
    have := (abs_le.mp (h1.trans hz)).1
    linarith
  obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn hcont
  refine ⟨max 1 (max B C), le_max_left _ _, fun s hs1 hs5 => ?_⟩
  have hK : 0 ≤ max 1 (max B C) := le_trans zero_le_one (le_max_left _ _)
  have ht : 0 ≤ |s.im| := abs_nonneg _
  by_cases hsm : 1 ≤ |s.im|
  · have hne : s ≠ 1 := by rintro rfl; simp at hsm; linarith
    calc ‖zetaQ s‖ ≤ ‖riemannZeta s‖ := norm_zetaQ_le_norm_zeta (by linarith) hne
      _ ≤ C * |s.im| := hC s hs1 hs5 hsm
      _ ≤ max 1 (max B C) * |s.im| := by gcongr; exact le_trans (le_max_right _ _) (le_max_right _ _)
      _ ≤ _ := by nlinarith
  · push Not at hsm
    have hmem : s ∈ closedBall (3 : ℂ) (7 / 2) := by
      rw [mem_closedBall, dist_eq_norm]
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      simp only [sub_re, sub_im]
      norm_num
      have : |s.re - 3| ≤ 5 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    calc ‖zetaQ s‖ ≤ B := hB s hmem
      _ ≤ max 1 (max B C) := le_trans (le_max_left _ _) (le_max_right _ _)
      _ ≤ _ := by nlinarith
/-- Under RH, `Re M ≤ log K + log (|t| + 2)` on `1/2 < σ ≤ 5`. -/
theorem re_le_of_exp_eq {M : ℂ → ℂ} {K : ℝ} (hK : 1 ≤ K)
    (hKb : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 5 → ‖zetaQ s‖ ≤ K * (|s.im| + 2))
    (hexp : ∀ s ∈ halfPlane, exp (M s) = zetaQ s) {s : ℂ} (hs : 1 / 2 < s.re) (hs5 : s.re ≤ 5) :
    (M s).re ≤ Real.log K + Real.log (|s.im| + 2) := by
  have h := hKb s hs.le hs5
  rw [← hexp s hs, Complex.norm_exp] at h
  rw [← Real.log_mul (by positivity) (by positivity)]
  rw [← Real.log_exp (M s).re]
  exact Real.log_le_log (Real.exp_pos _) h
theorem norm_log_zetaQ_le {M : ℂ → ℂ}
    (hM : DifferentiableOn ℂ M halfPlane) (hexp : ∀ s ∈ halfPlane, exp (M s) = zetaQ s)
    (hbd : ∃ C : ℝ, ∀ s : ℂ, 2 ≤ s.re → s.re ≤ 5 → ‖M s‖ ≤ C) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 2 →
      ‖M s‖ ≤ C * Real.log (|s.im| + 2) := by
  intro δ hδ
  obtain ⟨K, hK1, hKb⟩ := norm_zetaQ_le
  obtain ⟨C₀, hC₀⟩ := hbd
  set d := min δ 1 with hd
  have hd0 : 0 < d := lt_min hδ one_pos
  have hd1 : d ≤ 1 := min_le_right _ _
  have hdδ : d ≤ δ := min_le_left _ _
  set C₁ := max C₀ 0
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  refine ⟨8 / d * (Real.log K / Real.log 2 + 2 + C₁ / Real.log 2), fun s hs hs2 => ?_⟩
  set t := s.im with ht
  set L := Real.log (|t| + 2) with hL
  have hL2 : Real.log 2 ≤ L := Real.log_le_log two_pos (by linarith [abs_nonneg t])
  have hL0 : 0 < L := hlog2.trans_le hL2
  set c : ℂ := (5 / 2 : ℝ) + t * I with hc
  have hcre : c.re = 5 / 2 := by simp [hc]
  have hcim : c.im = t := by simp [hc]
  set R : ℝ := 2 - d / 2 with hR
  set Mx : ℝ := Real.log K + Real.log (|t| + 4) with hMx
  have hlog4 : 0 < Real.log (|t| + 4) := Real.log_pos (by linarith [abs_nonneg t])
  have hMx0 : 0 < Mx := by positivity
  set f : ℂ → ℂ := fun z => M (c + z) with hf
  -- the disc `c + ball 0 R` lies in the strip `1/2 + d/2 < σ < 9/2`
  have hball : ∀ z ∈ ball (0 : ℂ) R, 1 / 2 < (c + z).re ∧ (c + z).re ≤ 5 ∧
      |(c + z).im| ≤ |t| + 2 := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    have h1 := abs_le.mp ((abs_re_le_norm z).trans hz.le)
    have h2 := (abs_im_le_norm z).trans hz.le
    simp only [add_re, add_im, hcre, hcim]
    refine ⟨by linarith, by linarith, ?_⟩
    calc |t + z.im| ≤ |t| + |z.im| := abs_add_le _ _
      _ ≤ |t| + 2 := by linarith
  have hfd : DifferentiableOn ℂ f (ball 0 R) := by
    intro z hz
    have hmem : c + z ∈ halfPlane := (hball z hz).1
    have : DifferentiableAt ℂ M (c + z) :=
      hM.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds hmem)
    exact (this.comp z (by fun_prop)).differentiableWithinAt
  have hfre : Set.MapsTo f (ball 0 R) {w | w.re ≤ Mx} := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := hball z hz
    have := re_le_of_exp_eq hK1 hKb hexp h1 h2
    simp only [Set.mem_ofPred_eq, hf, hMx]
    refine this.trans (add_le_add le_rfl (Real.log_le_log (by positivity) (by linarith)))
  -- the point
  set z₀ := s - c with hz₀
  have hz₀n : ‖z₀‖ ≤ 2 - d := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    simp only [hz₀, sub_re, sub_im, hcre, hcim, ht, sub_self, abs_zero, add_zero]
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hR0 : 0 < R := by rw [hR]; linarith
  have hz₀b : z₀ ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; linarith
  have hBC := Complex.borelCaratheodory hMx0 hfd hfre hR0 hz₀b
  have hfz : f z₀ = M s := by simp [hf, hz₀]
  have hf0 : ‖f 0‖ ≤ C₁ := by
    simp only [hf, add_zero]
    exact (hC₀ c (by rw [hcre]; norm_num) (by rw [hcre]; norm_num)).trans (le_max_left _ _)
  rw [hfz] at hBC
  set r := ‖z₀‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hRr : d / 2 ≤ R - r := by rw [hR]; linarith
  have hRr0 : 0 < R - r := by linarith
  have key : ‖M s‖ ≤ (2 * Mx * 2 + C₁ * 4) / (d / 2) := by
    refine hBC.trans ?_
    rw [← add_div]
    calc (2 * Mx * r + ‖f 0‖ * (R + r)) / (R - r) ≤ (2 * Mx * 2 + C₁ * 4) / (R - r) := by
          gcongr
          · linarith
          · linarith
      _ ≤ _ := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity) hRr
  -- convert to `log (|t| + 2)`
  have hlt4 : Real.log (|t| + 4) ≤ L + L := by
    rw [hL, ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    nlinarith [abs_nonneg t]
  have hKL : Real.log K ≤ Real.log K / Real.log 2 * L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hL2 hlogK
  have hCL : C₁ ≤ C₁ / Real.log 2 * L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hL2 hC₁
  refine key.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have : 8 / d * (Real.log K / Real.log 2 + 2 + C₁ / Real.log 2) * L * (d / 2)
      = 4 * (Real.log K / Real.log 2 * L + 2 * L + C₁ / Real.log 2 * L) := by
    field_simp
    norm_num
  rw [this]
  linarith
end Lindelof

-- Source https://raw.githubusercontent.com/senamakel/lindelof-rh/9165bfeceeed8b3638ed4928e32e58d7d8c58b30/Lindelof/ThreeLines.lean

/-!
# Step 7: Hadamard three-lines with logarithmic growth

If `F` is holomorphic on the closed strip `a ≤ σ ≤ b`, `‖F‖ ≤ A log (|t| + 2)` on the strip and
`‖F‖ ≤ B` on the right edge, then `‖F(σ + it)‖ ≤ C log (|t| + 2)^{(b-σ)/(b-a)}`.

Proof: `Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'` applied to
`F(s) exp((s - i t₀)²)`, which is bounded on the strip and concentrated at height `t₀`.
-/

namespace Lindelof

open Complex
/-- `log (|t| + 2)` times a Gaussian centred at `t₀` is at most `5 log (|t₀| + 2)`. -/
lemma log_mul_exp_neg_sq_le (t t₀ : ℝ) :
    Real.log (|t| + 2) * Real.exp (-(t - t₀) ^ 2) ≤ 5 * Real.log (|t₀| + 2) := by
  set u := |t - t₀| with hu
  set L := Real.log (|t₀| + 2) with hL
  have hu0 : 0 ≤ u := abs_nonneg _
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith [abs_nonneg t₀])
  have hlog2 := Real.log_two_gt_d9
  have h1 : Real.log (|t| + 2) ≤ L + Real.log (u + 2) := by
    rw [hL, ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    have : |t| ≤ |t₀| + u := by
      have := abs_sub_abs_le_abs_sub t t₀; linarith
    nlinarith [abs_nonneg t₀]
  have h2 : Real.log (u + 2) ≤ u + 1 := by
    have := Real.log_le_sub_one_of_pos (show 0 < u + 2 by positivity); linarith
  have h3 : Real.log (|t| + 2) ≤ L * (2 * u + 3) := by nlinarith
  have hsq : (t - t₀) ^ 2 = u ^ 2 := (sq_abs _).symm
  rw [hsq]
  have he : 1 + u ^ 2 ≤ Real.exp (u ^ 2) := by linarith [Real.add_one_le_exp (u ^ 2)]
  have hpos : 0 < Real.exp (-u ^ 2) := Real.exp_pos _
  have hmul : Real.exp (-u ^ 2) * Real.exp (u ^ 2) = 1 := by
    rw [← Real.exp_add]; simp
  have h4 : (2 * u + 3) * Real.exp (-u ^ 2) ≤ 5 := by
    have : 2 * u + 3 ≤ 5 * Real.exp (u ^ 2) := by nlinarith
    nlinarith
  have hL0 : 0 ≤ L := by linarith
  calc Real.log (|t| + 2) * Real.exp (-u ^ 2) ≤ L * (2 * u + 3) * Real.exp (-u ^ 2) :=
        mul_le_mul_of_nonneg_right h3 hpos.le
    _ = L * ((2 * u + 3) * Real.exp (-u ^ 2)) := by ring
    _ ≤ L * 5 := mul_le_mul_of_nonneg_left h4 hL0
    _ = 5 * L := by ring
lemma norm_exp_shift_sq (s : ℂ) (t₀ : ℝ) :
    ‖exp ((s - t₀ * I) ^ 2)‖ = Real.exp (s.re ^ 2 - (s.im - t₀) ^ 2) := by
  rw [Complex.norm_exp]; congr 1; simp [pow_two]
theorem norm_le_log_rpow_of_strip {F : ℂ → ℂ} {a b A B : ℝ} (hab : a < b)
    (hF : DifferentiableOn ℂ F {s : ℂ | a ≤ s.re ∧ s.re ≤ b})
    (hA : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖F s‖ ≤ A * Real.log (|s.im| + 2))
    (hB : ∀ s : ℂ, s.re = b → ‖F s‖ ≤ B) :
    ∃ C : ℝ, ∀ σ t : ℝ, a ≤ σ → σ ≤ b →
      ‖F (σ + t * I)‖ ≤ C * Real.log (|t| + 2) ^ ((b - σ) / (b - a)) := by
  set A' := max A 1
  set B' := max B 1
  set K := max (a ^ 2) (b ^ 2)
  have hA'1 : 1 ≤ A' := le_max_right _ _
  have hB'1 : 1 ≤ B' := le_max_right _ _
  have hK1 : 1 ≤ Real.exp K := Real.one_le_exp (le_max_of_le_left (sq_nonneg a))
  have hlogpos : ∀ x : ℝ, 0 < Real.log (|x| + 2) := fun x =>
    Real.log_pos (by linarith [abs_nonneg x])
  have hA' : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖F s‖ ≤ A' * Real.log (|s.im| + 2) := fun s h1 h2 =>
    (hA s h1 h2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hlogpos _).le)
  have hsqK : ∀ σ : ℝ, a ≤ σ → σ ≤ b → σ ^ 2 ≤ K := fun σ h1 h2 => by
    rcases le_total 0 σ with h | h
    · exact le_max_of_le_right (by nlinarith)
    · exact le_max_of_le_left (by nlinarith)
  refine ⟨5 * A' * Real.exp K * (B' * Real.exp K), fun σ t₀ hσa hσb => ?_⟩
  set G : ℂ → ℂ := fun s => F s * exp ((s - t₀ * I) ^ 2) with hG
  set L := Real.log (|t₀| + 2)
  have hL : 0 < L := hlogpos t₀
  have hGd : DifferentiableOn ℂ G {s : ℂ | a ≤ s.re ∧ s.re ≤ b} :=
    hF.mul (by fun_prop)
  -- bound on the whole closed strip
  have hGbd : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖G s‖ ≤ 5 * A' * Real.exp K * L := by
    intro s h1 h2
    simp only [hG, norm_mul, norm_exp_shift_sq]
    have hexp : Real.exp (s.re ^ 2 - (s.im - t₀) ^ 2) =
        Real.exp (s.re ^ 2) * Real.exp (-(s.im - t₀) ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp]
    have hk : Real.exp (s.re ^ 2) ≤ Real.exp K := Real.exp_le_exp.mpr (hsqK _ h1 h2)
    have hg := log_mul_exp_neg_sq_le s.im t₀
    calc ‖F s‖ * (Real.exp (s.re ^ 2) * Real.exp (-(s.im - t₀) ^ 2))
        ≤ A' * Real.log (|s.im| + 2) * (Real.exp K * Real.exp (-(s.im - t₀) ^ 2)) := by
          have hsA := hA' s h1 h2
          gcongr
          exact (norm_nonneg _).trans hsA
      _ = A' * Real.exp K * (Real.log (|s.im| + 2) * Real.exp (-(s.im - t₀) ^ 2)) := by ring
      _ ≤ A' * Real.exp K * (5 * L) := by gcongr
      _ = 5 * A' * Real.exp K * L := by ring
  have hright : ∀ s ∈ re ⁻¹' {b}, ‖G s‖ ≤ B' * Real.exp K := by
    intro s hs
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hs
    simp only [hG, norm_mul, norm_exp_shift_sq]
    have hk : Real.exp (s.re ^ 2 - (s.im - t₀) ^ 2) ≤ Real.exp K :=
      Real.exp_le_exp.mpr (by nlinarith [hsqK s.re (by linarith) (by linarith)])
    gcongr
    exact (hB s hs).trans (le_max_left _ _)
  have hstrip : ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip a b,
      a ≤ s.re ∧ s.re ≤ b := fun s hs => hs
  have hdc : DiffContOnCl ℂ G (Complex.HadamardThreeLines.verticalStrip a b) := by
    apply DifferentiableOn.diffContOnCl
    refine hGd.mono (closure_minimal ?_ ?_)
    · intro s hs; exact ⟨hs.1.le, hs.2.le⟩
    · exact (isClosed_le continuous_const continuous_re).inter
        (isClosed_le continuous_re continuous_const)
  have hbdd : BddAbove ((norm ∘ G) '' Complex.HadamardThreeLines.verticalClosedStrip a b) := by
    refine ⟨5 * A' * Real.exp K * L, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hGbd s (hstrip s hs).1 (hstrip s hs).2
  set z : ℂ := σ + t₀ * I
  have hzre : z.re = σ := by simp [z]
  have hz : z ∈ Complex.HadamardThreeLines.verticalClosedStrip a b := by
    show z.re ∈ Set.Icc a b; rw [hzre]; exact ⟨hσa, hσb⟩
  have h3 := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' hab hz hdc hbdd
    (fun s hs => hGbd s (le_of_eq hs.symm) (by rw [show s.re = a from hs]; exact hab.le)) hright
  rw [hzre] at h3
  set θ := (σ - a) / (b - a)
  have hba : 0 < b - a := by linarith
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hba.le
  have hθ1 : θ ≤ 1 := (div_le_one hba).mpr (by linarith)
  have hexpo : 1 - θ = (b - σ) / (b - a) := by
    simp only [θ]; field_simp; ring
  -- `‖F z‖ ≤ ‖G z‖`
  have hFG : ‖F z‖ ≤ ‖G z‖ := by
    simp only [hG, norm_mul, norm_exp_shift_sq]
    have : z.im = t₀ := by simp [z]
    rw [this, sub_self]
    have : 1 ≤ Real.exp (z.re ^ 2 - 0 ^ 2) := Real.one_le_exp (by nlinarith)
    nlinarith [norm_nonneg (F z)]
  set P := 5 * A' * Real.exp K
  have hP1 : 1 ≤ P := by
    have : (1:ℝ) ≤ 5 * A' := by linarith
    simpa [P] using one_le_mul_of_one_le_of_one_le this hK1
  have hQ1 : 1 ≤ B' * Real.exp K := one_le_mul_of_one_le_of_one_le hB'1 hK1
  have hPpow : P ^ (1 - θ) ≤ P := by
    simpa using Real.rpow_le_rpow_of_exponent_le hP1 (show 1 - θ ≤ 1 by linarith)
  have hQpow : (B' * Real.exp K) ^ θ ≤ B' * Real.exp K := by
    simpa using Real.rpow_le_rpow_of_exponent_le hQ1 hθ1
  have hP0 : 0 ≤ P := by linarith
  rw [Real.mul_rpow hP0 hL.le] at h3
  rw [← hexpo]
  have hLp : 0 ≤ L ^ (1 - θ) := Real.rpow_nonneg hL.le _
  calc ‖F z‖ ≤ ‖G z‖ := hFG
    _ ≤ P ^ (1 - θ) * L ^ (1 - θ) * (B' * Real.exp K) ^ θ := h3
    _ ≤ P * L ^ (1 - θ) * (B' * Real.exp K) := by
        gcongr
    _ = P * (B' * Real.exp K) * L ^ (1 - θ) := by ring
end Lindelof

-- Source https://raw.githubusercontent.com/senamakel/mertens-rh/cbe542d652065099b289bb6599f32bc7d955f733/Mertens/Statement.lean

/-!
# Target statements (fixed once written; see the conjectures tracker, rule 3)

None of these statements has a formal-conjectures counterpart (checked against
google-deepmind/formal-conjectures `86a2f58`, 2026-11-24: no Mertens, Redheffer, Riesz or
Hardy–Littlewood entry), so they are fixed here.
* `mertens x = ∑_{n ≤ x} μ(n)`, the Mertens function.
* `MertensBound`: `M(x) = O(x^{1/2+ε})` for every `ε > 0` (Littlewood, C. R. Acad. Sci. Paris 154
  (1912) 263–266: this follows from RH; the converse also holds but is not in scope).
* `InvZetaBound`: `1/ζ(s) = O_{ε,δ}(|t|^ε)` uniformly on `Re s ≥ 1/2 + δ`, `|Im s| ≥ 1`
  (Titchmarsh, *The Theory of the Riemann Zeta-Function*, §14.2).
* `riesz`/`RieszBound`: the Riesz function `∑_{k ≥ 1} (-1)^{k+1} x^k / ((k-1)! ζ(2k))` is
  `O(x^{1/4+ε})` (M. Riesz, Acta Math. 40 (1916)).
* `hardyLittlewood`/`HardyLittlewoodBound`: `∑_n μ(n)/n · exp(-x/n²) = O(x^{-1/4+ε})`
  (Hardy–Littlewood, Acta Math. 41 (1916) 119–196).
* `redheffer`/`RedhefferBound`: Redheffer's matrix (`R_{ij} = 1` if `j = 1` or `i ∣ j`, else `0`),
  `det R_n = M(n)` (Redheffer 1977), hence `det R_n = O(n^{1/2+ε})`.
`RiemannHypothesis` is Mathlib's statement; it enters the main library only as a hypothesis.
-/

namespace Mertens

open Filter Asymptotics ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- The Mertens function `M(x) = ∑_{1 ≤ n ≤ x} μ(n)`. -/
noncomputable def mertens (x : ℝ) : ℤ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, μ n
/-- **Littlewood's bound**: `M(x) = O(x^{1/2+ε})` for every `ε > 0`. -/
def MertensBound : Prop :=
  ∀ ε : ℝ, 0 < ε → (fun x : ℝ => (mertens x : ℝ)) =O[atTop] fun x : ℝ => x ^ (1 / 2 + ε)

end Mertens

-- The following asymptotic estimate is from Lindelof/Main.lean in the Lindelof package.
namespace Lindelof

open Filter

theorem eventually_mul_log_rpow_le {α C c : ℝ} (hα : α < 1) (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, C * Real.log (t + 2) ^ α ≤ c * Real.log (t + 2) := by
  have hlog : Tendsto (fun t : ℝ => Real.log (t + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 2 tendsto_id)
  have hdecay : Tendsto (fun x : ℝ => x ^ (-(1 - α))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  have hev : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ |C| * x ^ (-(1 - α)) ≤ c := by
    refine (eventually_ge_atTop 1).and ?_
    have := (hdecay.const_mul |C|)
    simp only [mul_zero] at this
    exact (this.eventually (ge_mem_nhds hc))
  filter_upwards [hlog.eventually hev] with t ⟨h1, h2⟩
  set x := Real.log (t + 2)
  have hx0 : 0 < x := by linarith
  have hsplit : x ^ α = x ^ (-(1 - α)) * x := by
    rw [← Real.rpow_add_one hx0.ne']; ring_nf
  calc C * x ^ α ≤ |C| * x ^ α := by
        gcongr; exact le_abs_self C
    _ = (|C| * x ^ (-(1 - α))) * x := by rw [hsplit]; ring
    _ ≤ c * x := by gcongr
end Lindelof

-- Source https://raw.githubusercontent.com/senamakel/mertens-rh/cbe542d652065099b289bb6599f32bc7d955f733/Mertens/InvZeta.lean

/-!
# Step A: `1/ζ(s) ≪ |t|^ε` on `σ ≥ 1/2 + δ` under RH

lindelof-rh gives a holomorphic logarithm `M` of `zetaQ = ζ₁/(s+1)` on `σ > 1/2` with
`‖M(σ+it)‖ ≤ C log(|t|+2)^α`, `α < 1`, on `1/2 + δ ≤ σ ≤ 2` (Borel–Carathéodory, then
Hadamard three-lines). Then `1/ζ = (s-1)/((s+1) exp M)`, so `‖1/ζ‖ ≤ exp ‖M‖ ≤ C_ε (|t|+2)^ε`.
`invZ s = (s - 1)/ζ₁(s)` is the entire-on-`σ > 1/2` version of `1/ζ` (it is `0` at `s = 1`,
where Mathlib's `riemannZeta 1` is a junk value).
-/

namespace Mertens

open Complex Filter Lindelof
open scoped ArithmeticFunction.Moebius

/-- `(s - 1)/ζ₁(s)`, equal to `1/ζ(s)` for `s ≠ 1`. -/
noncomputable def invZ (s : ℂ) : ℂ := (s - 1) / riemannZeta₁ s
lemma invZ_eq {s : ℂ} (hs : s ≠ 1) : invZ s = (riemannZeta s)⁻¹ := by
  rw [riemannZeta_eq_inv_sub_mul hs, mul_inv, inv_inv]
  unfold invZ
  rw [div_eq_mul_inv]
theorem differentiableOn_invZ (hRH : RiemannHypothesis) :
    DifferentiableOn ℂ invZ halfPlane := by
  have h1 : DifferentiableOn ℂ (fun s : ℂ => s - 1) halfPlane := by fun_prop
  have h2 : DifferentiableOn ℂ riemannZeta₁ halfPlane :=
    differentiable_riemannZeta₁.differentiableOn
  exact h1.div h2 (fun s hs => riemannZeta₁_ne_zero_of_RH hRH hs)
lemma norm_sub_one_le_norm_add_one {s : ℂ} (hs : 0 ≤ s.re) : ‖s - 1‖ ≤ ‖s + 1‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [sub_re, one_re, sub_im, one_im, sub_zero, add_re, add_im, add_zero]
  nlinarith
/-- `C L^α ≤ η L + K` for all `t`, where `L = log(|t| + 2)` and `0 ≤ α < 1`. -/
lemma exists_log_rpow_le {α C η : ℝ} (hα : α < 1) (hα0 : 0 ≤ α) (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ,
      C * Real.log (|t| + 2) ^ α ≤ η * Real.log (|t| + 2) + K := by
  obtain ⟨T, hT⟩ := (eventually_mul_log_rpow_le (C := C) hα hη).exists_forall_of_atTop
  have hlogpos : ∀ x : ℝ, 0 < Real.log (|x| + 2) := fun x =>
    Real.log_pos (by linarith [abs_nonneg x])
  refine ⟨|C| * Real.log (|T| + 2) ^ α, by
    have := hlogpos T; positivity, fun t => ?_⟩
  have hK0 : 0 ≤ |C| * Real.log (|T| + 2) ^ α := by have := hlogpos T; positivity
  by_cases ht : T ≤ |t|
  · have := hT |t| ht
    linarith
  · push Not at ht
    have hL := hlogpos t
    have h1 : C * Real.log (|t| + 2) ^ α ≤ |C| * Real.log (|t| + 2) ^ α :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    have h2 : Real.log (|t| + 2) ^ α ≤ Real.log (|T| + 2) ^ α := by
      apply Real.rpow_le_rpow hL.le _ hα0
      apply Real.log_le_log (by positivity)
      linarith [le_abs_self T]
    have h3 : |C| * Real.log (|t| + 2) ^ α ≤ |C| * Real.log (|T| + 2) ^ α :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg C)
    nlinarith
lemma rpow_le_one_add_rpow {L β α : ℝ} (hL : 0 < L) (hβ0 : 0 ≤ β) (hβα : β ≤ α) :
    L ^ β ≤ 1 + L ^ α := by
  by_cases h : L ≤ 1
  · have := Real.rpow_le_one hL.le h hβ0
    have := Real.rpow_nonneg hL.le α
    linarith
  · push Not at h
    have := Real.rpow_le_rpow_of_exponent_le h.le hβα
    linarith
/-- **Step A**, strip version: under RH, for `0 < δ < 3/2` and `ε > 0`,
`‖invZ s‖ ≤ C (|t| + 2)^ε` on `1/2 + δ ≤ σ ≤ 2`, for all `t`. -/
theorem norm_invZ_le (hRH : RiemannHypothesis) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδ' : δ < 3 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 2 →
      ‖invZ s‖ ≤ C * (|s.im| + 2) ^ ε := by
  obtain ⟨M, hMd, hexp, C₀, hC₀⟩ := exists_log_zetaQ hRH
  obtain ⟨C₂, hC₂⟩ := norm_log_zetaQ_le hMd hexp ⟨C₀, hC₀⟩ (δ / 2) (by positivity)
  set a : ℝ := 1 / 2 + δ / 2 with ha
  have hab : a < 2 := by linarith
  have hsub : {s : ℂ | a ≤ s.re ∧ s.re ≤ 2} ⊆ halfPlane := fun s hs => by
    show 1 / 2 < s.re
    linarith [hs.1]
  obtain ⟨C₃, hC₃⟩ := norm_le_log_rpow_of_strip (B := C₀) hab (hMd.mono hsub)
    (fun s h1 h2 => hC₂ s h1 h2) (fun s h => hC₀ s (by linarith) (by linarith))
  set α : ℝ := (3 / 2 - δ) / (2 - a) with hα
  have h2a : 0 < 2 - a := by linarith
  have hα1 : α < 1 := by rw [hα, div_lt_one h2a]; linarith
  have hα0 : 0 ≤ α := div_nonneg (by linarith) h2a.le
  obtain ⟨K, hK0, hK⟩ := exists_log_rpow_le (C := |C₃|) hα1 hα0 hε
  refine ⟨Real.exp (|C₃| + K), Real.exp_pos _, fun s h1 h2 => ?_⟩
  have hs : (s.re : ℂ) + s.im * I = s := re_add_im s
  have hM := hC₃ s.re s.im (by linarith) h2
  rw [hs] at hM
  set L := Real.log (|s.im| + 2) with hLdef
  have hL0 : 0 < L := Real.log_pos (by linarith [abs_nonneg s.im])
  have hβ0 : 0 ≤ (2 - s.re) / (2 - a) := div_nonneg (by linarith) h2a.le
  have hβα : (2 - s.re) / (2 - a) ≤ α := div_le_div_of_nonneg_right (by linarith) h2a.le
  have hβ := rpow_le_one_add_rpow hL0 hβ0 hβα
  have hMb : ‖M s‖ ≤ |C₃| + ε * L + K := by
    have e1 : C₃ * L ^ ((2 - s.re) / (2 - a)) ≤ |C₃| * (1 + L ^ α) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C₃) (Real.rpow_nonneg hL0.le _)).trans
        (mul_le_mul_of_nonneg_left hβ (abs_nonneg _))
    have e2 := hK s.im
    rw [← hLdef] at e2
    nlinarith
  have hsH : s ∈ halfPlane := show 1 / 2 < s.re by linarith
  have hplus : s + 1 ≠ 0 := by
    intro h
    have := congrArg re h
    simp at this
    linarith
  have hζ : riemannZeta₁ s = (s + 1) * exp (M s) := by
    rw [hexp s hsH, zetaQ, mul_div_cancel₀ _ hplus]
  have hnorm : ‖invZ s‖ ≤ Real.exp ‖M s‖ := by
    rw [invZ, hζ, norm_div, norm_mul, Complex.norm_exp]
    have hp : 0 < ‖s + 1‖ := norm_pos_iff.mpr hplus
    have hle := norm_sub_one_le_norm_add_one (s := s) (by linarith)
    rw [div_le_iff₀ (by positivity)]
    have : Real.exp ‖M s‖ * Real.exp (M s).re ≥ 1 := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      have := neg_abs_le (M s).re
      have := abs_re_le_norm (M s)
      linarith
    nlinarith [norm_nonneg (s - 1)]
  calc ‖invZ s‖ ≤ Real.exp ‖M s‖ := hnorm
    _ ≤ Real.exp (|C₃| + K + ε * L) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (|C₃| + K) * (|s.im| + 2) ^ ε := by
      rw [Real.exp_add, Real.rpow_def_of_pos (by linarith [abs_nonneg s.im]), hLdef, mul_comm ε]
end Mertens

-- Source https://raw.githubusercontent.com/senamakel/mertens-rh/cbe542d652065099b289bb6599f32bc7d955f733/Mertens/Shift.lean

/-!
# Step B: moving a vertical line integral across a strip

If `f` is holomorphic on the closed strip `a ≤ σ ≤ b`, integrable on both edges, and tends to
`0` uniformly in `σ` as `|t| → ∞`, then `∫ f(a + it) dt = ∫ f(b + it) dt`.

Proof: Cauchy's theorem on the rectangle `[a, b] × [-T, T]`
(`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`); the horizontal sides are at most
`η (b - a)` and the vertical sides converge to the line integrals.
-/

namespace Mertens
open Complex MeasureTheory Filter Set Topology
open scoped Interval
theorem integral_vertical_eq_of_strip {f : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : DifferentiableOn ℂ f {s : ℂ | a ≤ s.re ∧ s.re ≤ b})
    (ha : Integrable fun t : ℝ => f (a + t * I))
    (hb : Integrable fun t : ℝ => f (b + t * I))
    (hdec : ∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ in atTop, ∀ σ : ℝ, a ≤ σ → σ ≤ b →
      ‖f (σ + T * I)‖ ≤ η ∧ ‖f (σ + ((-T : ℝ) : ℂ) * I)‖ ≤ η) :
    ∫ t : ℝ, f (a + t * I) = ∫ t : ℝ, f (b + t * I) := by
  set A := ∫ t : ℝ, f (a + t * I)
  set B := ∫ t : ℝ, f (b + t * I)
  set VA : ℝ → ℂ := fun T => ∫ t in (-T)..T, f (a + t * I)
  set VB : ℝ → ℂ := fun T => ∫ t in (-T)..T, f (b + t * I)
  set H : ℝ → ℂ := fun T =>
    (∫ x : ℝ in a..b, f (x + ((-T : ℝ) : ℂ) * I)) - ∫ x : ℝ in a..b, f (x + T * I)
  have hlimA : Tendsto VA atTop (𝓝 A) :=
    intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id
  have hlimB : Tendsto VB atTop (𝓝 B) :=
    intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id
  have hrect : ∀ T : ℝ, H T + I • VB T - I • VA T = 0 := by
    intro T
    have hsub : [[((a : ℂ) + ((-T : ℝ) : ℂ) * I).re, ((b : ℂ) + (T : ℂ) * I).re]] ×ℂ
        [[((a : ℂ) + ((-T : ℝ) : ℂ) * I).im, ((b : ℂ) + (T : ℂ) * I).im]] ⊆
        {s : ℂ | a ≤ s.re ∧ s.re ≤ b} := by
      intro s hs
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero] at hs
      rw [mem_reProdIm, uIcc_of_le hab] at hs
      exact hs.1
    have h := integral_boundary_rect_eq_zero_of_differentiableOn f _ _ (hf.mono hsub)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] at h
    simpa [H, VA, VB] using h
  have hH : Tendsto H atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro e he
    set η := e / (2 * (b - a) + 2) with hη
    have hη0 : 0 < η := by rw [hη]; apply div_pos he; linarith
    filter_upwards [hdec η hη0] with T hT
    rw [dist_zero_right]
    have h1 : ‖∫ x : ℝ in a..b, f (x + ((-T : ℝ) : ℂ) * I)‖ ≤ η * |b - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
        rw [uIoc_of_le hab] at hx
        exact (hT x hx.1.le hx.2).2
    have h2 : ‖∫ x : ℝ in a..b, f (x + T * I)‖ ≤ η * |b - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
        rw [uIoc_of_le hab] at hx
        exact (hT x hx.1.le hx.2).1
    have habs : |b - a| = b - a := abs_of_nonneg (by linarith)
    calc ‖H T‖ ≤ η * |b - a| + η * |b - a| := (norm_sub_le _ _).trans (add_le_add h1 h2)
      _ = 2 * (b - a) * η := by rw [habs]; ring
      _ < e := by
        rw [hη, mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
  have h1 : Tendsto (fun T => I • (VB T - VA T)) atTop (𝓝 (I • (B - A))) :=
    (hlimB.sub hlimA).const_smul I
  have h2 : (fun T => I • (VB T - VA T)) = fun T => -H T := by
    funext T
    have := hrect T
    rw [smul_sub]
    linear_combination this
  rw [h2] at h1
  have h3 := tendsto_nhds_unique h1 (by simpa using hH.neg)
  have : B - A = 0 := by
    rcases smul_eq_zero.mp h3 with h | h
    · exact absurd h I_ne_zero
    · exact h
  exact (sub_eq_zero.mp this).symm
end Mertens

-- Source https://raw.githubusercontent.com/senamakel/mertens-rh/cbe542d652065099b289bb6599f32bc7d955f733/Mertens/Perron.lean

/-!
# Step C: the Cesàro–Perron formula for `μ` on the line `σ₀ > 1/2`
erdos-985's `perron_weighted` gives, on the line `Re s = 2`,
`∑_{0<n<N} μ(n)(1 - n/N) = (1/2π) ∫ (1/ζ)(s) N^s / (s(s+1)) dt`. Under RH the integrand
`F_N(s) = invZ(s) N^s/(s(s+1))` is holomorphic on `σ > 1/2` and `O((1+|t|)^{-3/2})` uniformly on
`σ₀ ≤ σ ≤ 2` (Step A with `ε = 1/2`), so Step B moves the line to any `σ₀ ∈ (1/2, 2)`.
-/

namespace Mertens

open Complex MeasureTheory Filter Set Topology Lindelof
open scoped ArithmeticFunction.Moebius
/-- The Perron integrand `invZ(s) y^s / (s(s+1))`. -/
noncomputable def F (y : ℝ) (s : ℂ) : ℂ := invZ s * (y : ℂ) ^ s / (s * (s + 1))
lemma norm_ge_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    min s.re 1 * (1 + |s.im|) / 2 ≤ ‖s‖ := by
  have h1 : s.re ≤ ‖s‖ := le_trans (le_abs_self _) (abs_re_le_norm s)
  have h2 : |s.im| ≤ ‖s‖ := abs_im_le_norm s
  have hm1 : min s.re 1 ≤ 1 := min_le_right _ _
  have hm2 : min s.re 1 ≤ s.re := min_le_left _ _
  have hm0 : 0 < min s.re 1 := lt_min hs one_pos
  nlinarith [abs_nonneg s.im]
lemma norm_add_one_ge {s : ℂ} (hs : 0 ≤ s.re) : (1 + |s.im|) / 2 ≤ ‖s + 1‖ := by
  have h := norm_ge_of_re_pos (s := s + 1) (by simp; linarith)
  have : min (s + 1).re 1 = 1 := min_eq_right (by simp; linarith)
  rw [this, one_mul, add_im, one_im, add_zero] at h
  exact h

lemma ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : s ≠ 0 := by
  rintro rfl; simp at hs

lemma add_one_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : s + 1 ≠ 0 := by
  intro h
  have := congrArg re h
  simp at this
  linarith
/-- `1/‖s(s+1)‖ ≤ (4/m) (1 + |t|)^{-2}` for `Re s ≥ m`, `0 < m ≤ 1`. -/
lemma inv_norm_mul_le {s : ℂ} {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hs : m ≤ s.re) :
    1 / (‖s‖ * ‖s + 1‖) ≤ 4 / m * (1 + |s.im|) ^ (-2 : ℝ) := by
  have h1 := norm_ge_of_re_pos (s := s) (by linarith)
  have h2 := norm_add_one_ge (s := s) (by linarith)
  have hmm : m ≤ min s.re 1 := le_min hs hm1
  have hu : 0 < 1 + |s.im| := by positivity
  have hprod : m * (1 + |s.im|) ^ 2 / 4 ≤ ‖s‖ * ‖s + 1‖ := by
    have : m * (1 + |s.im|) / 2 ≤ ‖s‖ :=
      le_trans (by gcongr) h1
    calc m * (1 + |s.im|) ^ 2 / 4 = (m * (1 + |s.im|) / 2) * ((1 + |s.im|) / 2) := by ring
      _ ≤ ‖s‖ * ‖s + 1‖ := by
        apply mul_le_mul this h2 (by positivity) (norm_nonneg _)
  have hpos : 0 < m * (1 + |s.im|) ^ 2 / 4 := by positivity
  rw [Real.rpow_neg hu.le, Real.rpow_two]
  calc 1 / (‖s‖ * ‖s + 1‖) ≤ 1 / (m * (1 + |s.im|) ^ 2 / 4) :=
        one_div_le_one_div_of_le hpos hprod
    _ = 4 / m * ((1 + |s.im|) ^ 2)⁻¹ := by field_simp
/-- The strip `σ₀ ≤ σ ≤ 2` lies in `σ > 1/2`. -/
lemma strip_subset {σ₀ : ℝ} (h : 1 / 2 < σ₀) :
    {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ 2} ⊆ halfPlane := fun s hs =>
  show 1 / 2 < s.re by linarith [hs.1]
theorem differentiableOn_F (hRH : RiemannHypothesis) {y σ₀ : ℝ} (hy : 0 < y) (h : 1 / 2 < σ₀) :
    DifferentiableOn ℂ (F y) {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ 2} := by
  intro s hs
  have hre : 0 < s.re := by linarith [hs.1]
  have h1 : DifferentiableWithinAt ℂ invZ {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ 2} s :=
    ((differentiableOn_invZ hRH).mono (strip_subset h)) s hs
  have h2 : DifferentiableAt ℂ (fun s : ℂ => (y : ℂ) ^ s) s :=
    DifferentiableAt.const_cpow differentiableAt_id (Or.inl (ofReal_ne_zero.2 hy.ne'))
  have h3 : DifferentiableAt ℂ (fun s : ℂ => s * (s + 1)) s := by fun_prop
  have h4 : s * (s + 1) ≠ 0 := mul_ne_zero (ne_zero_of_re_pos hre) (add_one_ne_zero_of_re_pos hre)
  exact (h1.mul h2.differentiableWithinAt).div h3.differentiableWithinAt h4
/-- Uniform bound on the strip: `‖F_y(s)‖ ≤ K y^σ (1 + |t|)^{-3/2}`. -/
theorem norm_F_le (hRH : RiemannHypothesis) {σ₀ : ℝ} (h1 : 1 / 2 < σ₀) (h2 : σ₀ < 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (y : ℝ), 0 < y → ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ 2 →
      ‖F y s‖ ≤ K * y ^ s.re * (1 + |s.im|) ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := norm_invZ_le hRH (ε := 1 / 2) (δ := σ₀ - 1 / 2) (by norm_num)
    (by linarith) (by linarith)
  set m := min σ₀ 1 with hm
  have hm0 : 0 < m := lt_min (by linarith) one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  refine ⟨C * 2 * (4 / m), by positivity, fun y hy s hs1 hs2 => ?_⟩
  have hre : 0 < s.re := by linarith
  have hu : 0 < 1 + |s.im| := by positivity
  have hinv := hC s (by linarith) hs2
  have hpow : (|s.im| + 2) ^ (1 / 2 : ℝ) ≤ 2 * (1 + |s.im|) ^ (1 / 2 : ℝ) := by
    calc (|s.im| + 2) ^ (1 / 2 : ℝ) ≤ (2 * (1 + |s.im|)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg s.im]) (by norm_num)
      _ = 2 ^ (1 / 2 : ℝ) * (1 + |s.im|) ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) hu.le
      _ ≤ 2 * (1 + |s.im|) ^ (1 / 2 : ℝ) := by
          gcongr
          exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have hden := inv_norm_mul_le hm0 hm1 (show m ≤ s.re from (min_le_left _ _).trans hs1)
  have hF : ‖F y s‖ = ‖invZ s‖ * y ^ s.re * (1 / (‖s‖ * ‖s + 1‖)) := by
    rw [F, norm_div, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hy]
    ring
  rw [hF]
  have hcomb : (1 + |s.im|) ^ (1 / 2 : ℝ) * (1 + |s.im|) ^ (-2 : ℝ) =
      (1 + |s.im|) ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_add hu]; norm_num
  have hy' : 0 < y ^ s.re := Real.rpow_pos_of_pos hy _
  calc ‖invZ s‖ * y ^ s.re * (1 / (‖s‖ * ‖s + 1‖))
      ≤ (C * (2 * (1 + |s.im|) ^ (1 / 2 : ℝ))) * y ^ s.re *
          (4 / m * (1 + |s.im|) ^ (-2 : ℝ)) := by
        gcongr
        exact hinv.trans (by gcongr)
    _ = C * 2 * (4 / m) * y ^ s.re *
          ((1 + |s.im|) ^ (1 / 2 : ℝ) * (1 + |s.im|) ^ (-2 : ℝ)) := by ring
    _ = C * 2 * (4 / m) * y ^ s.re * (1 + |s.im|) ^ (-(3 / 2) : ℝ) := by rw [hcomb]
lemma continuous_line (c : ℝ) : Continuous fun t : ℝ => (c : ℂ) + t * I :=
  continuous_const.add (continuous_ofReal.mul continuous_const)

lemma line_re (c t : ℝ) : ((c : ℂ) + t * I).re = c := by simp
lemma line_im (c t : ℝ) : ((c : ℂ) + t * I).im = t := by simp
/-- A function continuous on the line and bounded by `K (1+|t|)^{-r}`, `r > 1`, is integrable. -/
lemma integrable_of_le_rpow {g : ℝ → ℂ} (hg : Continuous g) {K r : ℝ} (hr : 1 < r)
    (hb : ∀ t, ‖g t‖ ≤ K * (1 + |t|) ^ (-r)) : Integrable g := by
  have hi : Integrable fun t : ℝ => K * (1 + |t|) ^ (-r) := by
    have := (Erdos985.Analytic.PerronAux.integrable_one_add_abs_rpow hr 0).const_mul K
    simpa using this
  exact hi.mono' hg.aestronglyMeasurable (Eventually.of_forall hb)
theorem continuousOn_F (hRH : RiemannHypothesis) {y σ₀ : ℝ} (hy : 0 < y) (h : 1 / 2 < σ₀) :
    ContinuousOn (F y) {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ 2} :=
  (differentiableOn_F hRH hy h).continuousOn

theorem continuous_F_line (hRH : RiemannHypothesis) {y σ₀ c : ℝ} (hy : 0 < y) (h : 1 / 2 < σ₀)
    (hc1 : σ₀ ≤ c) (hc2 : c ≤ 2) : Continuous fun t : ℝ => F y ((c : ℂ) + t * I) :=
  (continuousOn_F hRH hy h).comp_continuous (continuous_line c) fun t => by
    simp only [mem_ofPred_eq, line_re]; exact ⟨hc1, hc2⟩
theorem integrable_F_line (hRH : RiemannHypothesis) {y σ₀ c : ℝ} (hy : 0 < y) (h : 1 / 2 < σ₀)
    (h2 : σ₀ < 2) (hc1 : σ₀ ≤ c) (hc2 : c ≤ 2) :
    Integrable fun t : ℝ => F y ((c : ℂ) + t * I) := by
  obtain ⟨K, -, hK⟩ := norm_F_le hRH h h2
  refine integrable_of_le_rpow (continuous_F_line hRH hy h hc1 hc2) (r := 3 / 2) (K := K * y ^ c)
    (by norm_num) fun t => ?_
  have := hK y hy ((c : ℂ) + t * I) (by rw [line_re]; exact hc1) (by rw [line_re]; exact hc2)
  rwa [line_re, line_im] at this
/-- **Step C, shift**: under RH the Perron integral on `Re s = 2` equals the one on `σ₀`. -/
theorem integral_F_shift (hRH : RiemannHypothesis) {y σ₀ : ℝ} (hy : 0 < y) (h1 : 1 / 2 < σ₀)
    (h2 : σ₀ < 2) :
    ∫ t : ℝ, F y ((σ₀ : ℂ) + t * I) = ∫ t : ℝ, F y ((2 : ℝ) + t * I) := by
  obtain ⟨K, hK0, hK⟩ := norm_F_le hRH h1 h2
  refine integral_vertical_eq_of_strip h2.le (differentiableOn_F hRH hy h1)
    (integrable_F_line hRH hy h1 h2 le_rfl h2.le)
    (integrable_F_line hRH hy h1 h2 h2.le le_rfl) ?_
  intro η hη
  set K' := K * max (y ^ σ₀) (y ^ (2 : ℝ)) with hK'
  have hK'0 : 0 < K' := by
    have : 0 < y ^ σ₀ := Real.rpow_pos_of_pos hy _
    positivity
  filter_upwards [eventually_ge_atTop (K' / η), eventually_ge_atTop (0 : ℝ)] with T hT hT0
  intro σ hσ1 hσ2
  have hyσ : y ^ σ ≤ max (y ^ σ₀) (y ^ (2 : ℝ)) := by
    rcases le_or_gt 1 y with hy1 | hy1
    · exact le_max_of_le_right (Real.rpow_le_rpow_of_exponent_le hy1 hσ2)
    · exact le_max_of_le_left (Real.rpow_le_rpow_of_exponent_ge hy hy1.le hσ1)
  have hbound : ∀ u : ℝ, |u| = T → ‖F y ((σ : ℂ) + u * I)‖ ≤ η := by
    intro u hu
    have := hK y hy ((σ : ℂ) + u * I) (by rw [line_re]; exact hσ1) (by rw [line_re]; exact hσ2)
    rw [line_re, line_im, hu] at this
    have hT1 : (1 + T) ^ (-(3 / 2) : ℝ) ≤ (1 + T) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hT2 : (1 + T) ^ (-1 : ℝ) = 1 / (1 + T) := by rw [Real.rpow_neg_one, one_div]
    have hT3 : K' * (1 / (1 + T)) ≤ η := by
      rw [mul_one_div, div_le_iff₀ (by linarith)]
      rw [div_le_iff₀ hη] at hT
      nlinarith
    calc ‖F y ((σ : ℂ) + u * I)‖ ≤ K * y ^ σ * (1 + T) ^ (-(3 / 2) : ℝ) := this
      _ ≤ K' * (1 + T) ^ (-1 : ℝ) := by
        rw [hK']
        apply mul_le_mul (mul_le_mul_of_nonneg_left hyσ hK0.le) hT1 (by positivity)
        positivity
      _ ≤ η := by rw [hT2]; exact hT3
  exact ⟨hbound T (abs_of_nonneg hT0), hbound (-T) (by rw [abs_neg, abs_of_nonneg hT0])⟩
lemma LSeries_moebius_eq_invZ {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (μ n : ℂ)) s = invZ s := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  rw [invZ_eq hs1]
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← LSeries_one_eq_riemannZeta hs]
  exact LSeries_one_mul_Lseries_moebius hs
/-- **Step C**: the Cesàro–Perron formula for `μ` on the line `σ₀ ∈ (1/2, 2)`, under RH. -/
theorem cesaro_moebius_eq (hRH : RiemannHypothesis) {σ₀ : ℝ} (h1 : 1 / 2 < σ₀) (h2 : σ₀ < 2)
    (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ioo 0 N, (μ n : ℂ) * (1 - (n : ℂ) / N)
      = (1 / (2 * Real.pi)) * ∫ t : ℝ, F N ((σ₀ : ℂ) + t * I) := by
  have hsum : Summable fun n : ℕ => ‖(μ n : ℂ)‖ / (n : ℝ) ^ (2 : ℝ) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (Real.summable_one_div_nat_rpow.2 (by norm_num : (1 : ℝ) < 2))
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hP := Erdos985.Analytic.PerronKernel.perron_weighted (fun n => (μ n : ℂ)) 2 (by norm_num)
    hsum N hN
  rw [hP, integral_F_shift hRH (by exact_mod_cast hN) h1 h2]
  congr 2
  funext t
  have hre : 1 < (((2 : ℝ) : ℂ) + t * I).re := by simp
  rw [LSeries_moebius_eq_invZ hre, F]
  push_cast
  ring
end Mertens

-- Source https://raw.githubusercontent.com/senamakel/mertens-rh/cbe542d652065099b289bb6599f32bc7d955f733/Mertens/Littlewood.lean

/-!
# Steps D–E: Littlewood's bound `M(x) = O(x^{1/2+ε})` under RH

Let `A(N) = ∑_{0<n<N} μ(n)(N - n)`. Then `M(N) = A(N+1) - A(N)` exactly (Step D), and by Step C

    M(N) = (1/2π) ∫ invZ(s) ((N+1)^{s+1} - N^{s+1}) / (s(s+1)) dt,   s = σ₀ + it.
Step E bounds the integrand pointwise. The difference `d = (N+1)^{s+1} - N^{s+1}` satisfies both
`‖d‖ ≤ 2 (N+1)^{σ+1}` and (mean value theorem) `‖d‖ ≤ ‖s+1‖ (N+1)^σ`, hence
`‖d‖ ≤ 2^θ (N+1)^{σ+θ} ‖s+1‖^{1-θ}` for `θ ∈ [0,1]`. With `‖invZ‖ ≪ (1+|t|)^ε` (Step A) the
integrand is `≪ (N+1)^{σ₀+θ} (1+|t|)^{ε-θ-1}`; `θ = 2ε` makes it integrable, and
`σ₀ = 1/2 + ε` gives `M(N) ≪ (N+1)^{1/2+3ε}`.
So no sharp-cutoff Perron formula is needed: the difference of two Cesàro means at consecutive
integers *is* the sharp sum, and the interpolation between the two bounds on `d` recovers the
convergence that the sharp kernel `y^s/s` lacks.
-/

namespace Mertens

open Complex MeasureTheory Filter Set Topology Asymptotics
open scoped ArithmeticFunction.Moebius

/-- `A(N) = ∑_{0<n<N} μ(n)(N - n) = ∑_{m<N} M(m)`. -/
noncomputable def cesA (N : ℕ) : ℂ := ∑ n ∈ Finset.Ioo 0 N, (μ n : ℂ) * ((N : ℂ) - n)
lemma cesA_eq_Icc (N : ℕ) : cesA N = ∑ n ∈ Finset.Icc 1 N, (μ n : ℂ) * ((N : ℂ) - n) := by
  unfold cesA
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Ioo, Finset.mem_Icc] at hn ⊢
    omega
  · intro n hn hn'
    simp only [Finset.mem_Ioo, Finset.mem_Icc, not_and, not_lt] at hn hn'
    have : n = N := by have := hn' (by omega); omega
    subst this
    simp
/-- **Step D**: `M(N) = A(N+1) - A(N)`. -/
theorem mertens_nat_eq (N : ℕ) : ((mertens N : ℤ) : ℂ) = cesA (N + 1) - cesA N := by
  have hI : Finset.Ioo 0 (N + 1) = Finset.Icc 1 N := by
    ext n; simp only [Finset.mem_Ioo, Finset.mem_Icc]; omega
  rw [cesA, hI, cesA_eq_Icc, ← Finset.sum_sub_distrib, mertens, Nat.floor_natCast]
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  ring
theorem cesA_eq (hRH : RiemannHypothesis) {σ₀ : ℝ} (h1 : 1 / 2 < σ₀) (h2 : σ₀ < 2)
    (N : ℕ) (hN : 1 ≤ N) :
    cesA N = (1 / (2 * Real.pi)) * ∫ t : ℝ, (N : ℂ) * F N ((σ₀ : ℂ) + t * I) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have : cesA N = (N : ℂ) * ∑ n ∈ Finset.Ioo 0 N, (μ n : ℂ) * (1 - (n : ℂ) / N) := by
    rw [cesA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    field_simp
  rw [this, cesaro_moebius_eq hRH h1 h2 N hN, integral_const_mul]
  ring
/-- `min`-interpolation: `z ≤ X`, `z ≤ Y` give `z ≤ X^θ Y^{1-θ}`. -/
lemma le_rpow_mul_rpow {z X Y θ : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hzX : z ≤ X) (hzY : z ≤ Y)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : z ≤ X ^ θ * Y ^ (1 - θ) := by
  have hsplit : ∀ W : ℝ, 0 ≤ W → W = W ^ θ * W ^ (1 - θ) := fun W hW => by
    rw [← Real.rpow_add' hW (by norm_num), add_sub_cancel, Real.rpow_one]
  rcases le_total X Y with h | h
  · calc z ≤ X := hzX
      _ = X ^ θ * X ^ (1 - θ) := hsplit X hX
      _ ≤ X ^ θ * Y ^ (1 - θ) := by
        gcongr
  · calc z ≤ Y := hzY
      _ = Y ^ θ * Y ^ (1 - θ) := hsplit Y hY
      _ ≤ X ^ θ * Y ^ (1 - θ) := by gcongr
/-- `(N+1)·(N+1)^s - N·N^s`, bounded by the mean value theorem. -/
lemma norm_diff_le_mvt {s : ℂ} (hs : 0 ≤ s.re) (N : ℕ) (hN : 1 ≤ N) :
    ‖((N + 1 : ℕ) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ s - (N : ℂ) * (N : ℂ) ^ s‖
      ≤ ‖s + 1‖ * ((N : ℝ) + 1) ^ s.re := by
  have hs1 : s + 1 ≠ 0 := by
    intro h; have := congrArg re h; simp at this; linarith
  set f : ℝ → ℂ := fun u => (u : ℂ) ^ (s + 1)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hf : ∀ u ∈ Icc (N : ℝ) (N + 1), HasDerivWithinAt f ((s + 1) * (u : ℂ) ^ s) (Icc (N : ℝ) (N + 1)) u := by
    intro u hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    have := hasDerivAt_ofReal_cpow_const hu0 hs1
    rw [add_sub_cancel_right] at this
    exact this.hasDerivWithinAt
  have hb : ∀ u ∈ Ico (N : ℝ) (N + 1), ‖(s + 1) * (u : ℂ) ^ s‖ ≤ ‖s + 1‖ * ((N : ℝ) + 1) ^ s.re := by
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hu0]
    gcongr
    exact hu.2.le
  have := norm_image_sub_le_of_norm_deriv_le_segment' hf hb ((N : ℝ) + 1) ⟨by linarith, le_rfl⟩
  have hfeq : ∀ u : ℝ, 0 < u → f u = (u : ℂ) * (u : ℂ) ^ s := fun u hu => by
    simp only [f]
    rw [cpow_add _ _ (ofReal_ne_zero.2 hu.ne'), cpow_one, mul_comm]
  rw [hfeq _ (by linarith), hfeq _ hN0] at this
  push_cast at this ⊢
  linarith
lemma norm_diff_le_triv {s : ℂ} (hs : 0 ≤ s.re) (N : ℕ) :
    ‖((N + 1 : ℕ) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ s - (N : ℂ) * (N : ℂ) ^ s‖
      ≤ 2 * ((N : ℝ) + 1) ^ (s.re + 1) := by
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h1 : ‖((N + 1 : ℕ) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ s‖ = ((N : ℝ) + 1) ^ (s.re + 1) := by
    rw [norm_mul, show ((N + 1 : ℕ) : ℂ) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_eq_rpow_re_of_pos hN1, Complex.norm_real, Real.norm_of_nonneg hN1.le,
      Real.rpow_add hN1, Real.rpow_one, mul_comm]
  have h2 : ‖(N : ℂ) * (N : ℂ) ^ s‖ ≤ ((N : ℝ) + 1) ^ (s.re + 1) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    · have hN0 : (0 : ℝ) < N := by exact_mod_cast h
      rw [norm_mul, show (N : ℂ) = ((N : ℝ) : ℂ) by push_cast; ring,
        norm_cpow_eq_rpow_re_of_pos hN0, Complex.norm_real, Real.norm_of_nonneg hN0.le]
      calc (N : ℝ) * (N : ℝ) ^ s.re = (N : ℝ) ^ (s.re + 1) := by
            rw [Real.rpow_add hN0, Real.rpow_one, mul_comm]
        _ ≤ ((N : ℝ) + 1) ^ (s.re + 1) :=
            Real.rpow_le_rpow hN0.le (by linarith) (by linarith)
  calc _ ≤ ‖((N + 1 : ℕ) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ s‖ + ‖(N : ℂ) * (N : ℂ) ^ s‖ :=
        norm_sub_le _ _
    _ ≤ _ := by rw [h1]; linarith
/-- **Step E**, pointwise: the difference integrand is `≤ K (N+1)^{σ₀+θ} (1+|t|)^{ε-θ-1}`. -/
theorem norm_diff_F_le (hRH : RiemannHypothesis) {ε θ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {σ₀ : ℝ} (h1 : 1 / 2 < σ₀) (h2 : σ₀ < 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ), 1 ≤ N → ∀ t : ℝ,
      ‖((N + 1 : ℕ) : ℂ) * F (N + 1 : ℕ) ((σ₀ : ℂ) + t * I) - (N : ℂ) * F N ((σ₀ : ℂ) + t * I)‖
        ≤ K * ((N : ℝ) + 1) ^ (σ₀ + θ) * (1 + |t|) ^ (ε - θ - 1) := by
  obtain ⟨C, hC0, hC⟩ := norm_invZ_le hRH hε (δ := σ₀ - 1 / 2) (by linarith) (by linarith)
  set m := min σ₀ 1 with hm
  have hm0 : 0 < m := lt_min (by linarith) one_pos
  refine ⟨2 * C * 2 * 2 * (2 / m), by positivity, fun N hN t => ?_⟩
  set s : ℂ := (σ₀ : ℂ) + t * I with hsdef
  have hsre : s.re = σ₀ := by simp [hsdef]
  have hsim : s.im = t := by simp [hsdef]
  have hre0 : 0 < s.re := by linarith
  set u := 1 + |t| with hu
  have hu0 : 0 < u := by positivity
  set P : ℝ := (N : ℝ) + 1 with hP
  have hP0 : 0 < P := by positivity
  have ha : m * u / 2 ≤ ‖s‖ := by
    have := norm_ge_of_re_pos hre0
    rw [hsre, hsim] at this
    exact this
  have hb : u / 2 ≤ ‖s + 1‖ := by
    have := norm_add_one_ge hre0.le
    rwa [hsim] at this
  have ha0 : 0 < ‖s‖ := lt_of_lt_of_le (by positivity) ha
  have hb0 : 0 < ‖s + 1‖ := lt_of_lt_of_le (by positivity) hb
  -- the algebraic form of the difference
  set d : ℂ := ((N + 1 : ℕ) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ s - (N : ℂ) * (N : ℂ) ^ s with hd
  have hD : ((N + 1 : ℕ) : ℂ) * F (N + 1 : ℕ) s - (N : ℂ) * F N s = invZ s * d / (s * (s + 1)) := by
    simp only [F, hd]
    push_cast
    ring
  rw [hD, norm_div, norm_mul, norm_mul]
  -- bounds on the pieces
  have hinv : ‖invZ s‖ ≤ 2 * C * u ^ ε := by
    have := hC s (by rw [hsre]; linarith) (by rw [hsre]; linarith)
    rw [hsim] at this
    refine this.trans ?_
    have : (|t| + 2) ^ ε ≤ 2 * u ^ ε := by
      calc (|t| + 2) ^ ε ≤ (2 * u) ^ ε := Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg t]) hε.le
        _ = 2 ^ ε * u ^ ε := Real.mul_rpow (by norm_num) hu0.le
        _ ≤ 2 * u ^ ε := by
          gcongr
          exact Real.rpow_le_self_of_one_le (by norm_num) hε1
    nlinarith
  have hdX := norm_diff_le_triv hre0.le N
  have hdY := norm_diff_le_mvt hre0.le N hN
  rw [hsre] at hdX hdY
  have hdI := le_rpow_mul_rpow (by positivity) (by positivity) hdX hdY hθ0 hθ1
  have hPexp : P ^ ((σ₀ + 1) * θ) * P ^ (σ₀ * (1 - θ)) = P ^ (σ₀ + θ) := by
    rw [← Real.rpow_add hP0]; ring_nf
  have h2θ : (2 : ℝ) ^ θ ≤ 2 := Real.rpow_le_self_of_one_le (by norm_num) hθ1
  have hdI' : ‖d‖ ≤ 2 * (P ^ (σ₀ + θ) * ‖s + 1‖ ^ (1 - θ)) := by
    calc ‖d‖ ≤ (2 * P ^ (σ₀ + 1)) ^ θ * (‖s + 1‖ * P ^ σ₀) ^ (1 - θ) := hdI
      _ = 2 ^ θ * (P ^ (σ₀ + θ) * ‖s + 1‖ ^ (1 - θ)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hP0.le, ← Real.rpow_mul hP0.le, ← hPexp]
        ring
      _ ≤ 2 * (P ^ (σ₀ + θ) * ‖s + 1‖ ^ (1 - θ)) := by gcongr
  have hbθ : ‖s + 1‖ ^ (1 - θ) / ‖s + 1‖ ≤ 2 * u ^ (-θ) := by
    have e1 : ‖s + 1‖ ^ (1 - θ) / ‖s + 1‖ = (‖s + 1‖ ^ θ)⁻¹ := by
      rw [Real.rpow_sub hb0, Real.rpow_one]
      have : 0 < ‖s + 1‖ ^ θ := Real.rpow_pos_of_pos hb0 θ
      field_simp
    have e2 : ((u / 2) ^ θ)⁻¹ = 2 ^ θ * u ^ (-θ) := by
      rw [Real.div_rpow hu0.le (by norm_num), Real.rpow_neg hu0.le]
      have : 0 < u ^ θ := Real.rpow_pos_of_pos hu0 θ
      have : 0 < (2 : ℝ) ^ θ := Real.rpow_pos_of_pos (by norm_num) θ
      field_simp
    rw [e1]
    calc (‖s + 1‖ ^ θ)⁻¹ ≤ ((u / 2) ^ θ)⁻¹ := by
          apply inv_anti₀ (Real.rpow_pos_of_pos (by positivity) θ)
          exact Real.rpow_le_rpow (by positivity) hb hθ0
      _ = 2 ^ θ * u ^ (-θ) := e2
      _ ≤ 2 * u ^ (-θ) := by gcongr
  have ha' : 1 / ‖s‖ ≤ 2 / m * u ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]
    calc 1 / ‖s‖ ≤ 1 / (m * u / 2) := one_div_le_one_div_of_le (by positivity) ha
      _ = 2 / m * u⁻¹ := by field_simp
  have hinv0 : 0 ≤ 2 * C * u ^ ε := by positivity
  calc ‖invZ s‖ * ‖d‖ / (‖s‖ * ‖s + 1‖)
      = ‖invZ s‖ * ‖d‖ * (1 / ‖s‖) * (1 / ‖s + 1‖) := by field_simp
    _ ≤ (2 * C * u ^ ε) * (2 * (P ^ (σ₀ + θ) * ‖s + 1‖ ^ (1 - θ))) * (1 / ‖s‖) *
          (1 / ‖s + 1‖) := by gcongr
    _ = (2 * C * u ^ ε) * (2 * P ^ (σ₀ + θ)) * (1 / ‖s‖) *
          (‖s + 1‖ ^ (1 - θ) / ‖s + 1‖) := by ring
    _ ≤ (2 * C * u ^ ε) * (2 * P ^ (σ₀ + θ)) * (2 / m * u ^ (-1 : ℝ)) *
          (2 * u ^ (-θ)) := by gcongr
    _ = 2 * C * 2 * 2 * (2 / m) * P ^ (σ₀ + θ) * (u ^ ε * u ^ (-1 : ℝ) * u ^ (-θ)) := by ring
    _ = 2 * C * 2 * 2 * (2 / m) * P ^ (σ₀ + θ) * u ^ (ε - θ - 1) := by
        rw [show ε - θ - 1 = ε + (-1) + (-θ) by ring, Real.rpow_add hu0, Real.rpow_add hu0]
end Mertens

-- Source https://raw.githubusercontent.com/senamakel/mertens-rh/cbe542d652065099b289bb6599f32bc7d955f733/Mertens/Main.lean

/-!
# Step F: assembly of Littlewood's theorem `RH ⇒ M(x) = O(x^{1/2+ε})`
-/

namespace Mertens

open Complex MeasureTheory Filter Set Topology Asymptotics
/-- Under RH, for `0 < ε ≤ 1/4`: `|M(N)| ≤ K (N+1)^{1/2+3ε}` for all `N ≥ 1`. -/
theorem abs_mertens_nat_le (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N →
      |(mertens N : ℝ)| ≤ K * ((N : ℝ) + 1) ^ (1 / 2 + 3 * ε) := by
  set σ₀ : ℝ := 1 / 2 + ε with hσ₀
  have h1 : 1 / 2 < σ₀ := by linarith
  have h2 : σ₀ < 2 := by linarith
  obtain ⟨K, hK0, hK⟩ := norm_diff_F_le hRH hε (by linarith) (θ := 2 * ε) (by linarith)
    (by linarith) h1 h2
  set J : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(1 + ε)) with hJ
  have hint : Integrable fun t : ℝ => (1 + |t|) ^ (-(1 + ε)) := by
    simpa using Erdos985.Analytic.PerronAux.integrable_one_add_abs_rpow
      (show (1 : ℝ) < 1 + ε by linarith) 0
  have hJ0 : 0 ≤ J := integral_nonneg fun t => by positivity
  refine ⟨1 / (2 * Real.pi) * K * J + 1, by positivity, fun N hN => ?_⟩
  have hpos : ∀ M : ℕ, 1 ≤ M → (0 : ℝ) < M := fun M hM => by exact_mod_cast hM
  have e := mertens_nat_eq N
  have hi1 : Integrable fun t : ℝ =>
      ((N + 1 : ℕ) : ℂ) * F (N + 1 : ℕ) ((σ₀ : ℂ) + t * I) :=
    (integrable_F_line hRH (hpos _ (by omega)) h1 h2 le_rfl h2.le).const_mul _
  have hi2 : Integrable fun t : ℝ => (N : ℂ) * F N ((σ₀ : ℂ) + t * I) :=
    (integrable_F_line hRH (hpos _ hN) h1 h2 le_rfl h2.le).const_mul _
  rw [cesA_eq hRH h1 h2 (N + 1) (by omega), cesA_eq hRH h1 h2 N hN, ← mul_sub,
    ← integral_sub hi1 hi2] at e
  have hnorm : |(mertens N : ℝ)| = ‖((mertens N : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
  set β : ℝ := 1 / 2 + 3 * ε
  have hβ : σ₀ + 2 * ε = β := by rw [hσ₀]; ring
  have hexp : ε - 2 * ε - 1 = -(1 + ε) := by ring
  have hbound : ‖∫ t : ℝ, (((N + 1 : ℕ) : ℂ) * F (N + 1 : ℕ) ((σ₀ : ℂ) + t * I) -
      (N : ℂ) * F N ((σ₀ : ℂ) + t * I))‖ ≤ K * ((N : ℝ) + 1) ^ β * J := by
    rw [hJ, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hint.const_mul _) (Eventually.of_forall fun t => ?_)
    have := hK N hN t
    rwa [hβ, hexp] at this
  have hpi : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hnorm, e, norm_mul, hpi]
  have hP : 0 ≤ ((N : ℝ) + 1) ^ β := by positivity
  calc 1 / (2 * Real.pi) * ‖∫ t : ℝ, (((N + 1 : ℕ) : ℂ) * F (N + 1 : ℕ) ((σ₀ : ℂ) + t * I) -
        (N : ℂ) * F N ((σ₀ : ℂ) + t * I))‖
      ≤ 1 / (2 * Real.pi) * (K * ((N : ℝ) + 1) ^ β * J) := by gcongr
    _ = (1 / (2 * Real.pi) * K * J) * ((N : ℝ) + 1) ^ β := by ring
    _ ≤ (1 / (2 * Real.pi) * K * J + 1) * ((N : ℝ) + 1) ^ β := by nlinarith
/-- **Littlewood (1912)**: under RH, `M(x) = O(x^{1/2+ε})` for every `ε > 0`. -/
theorem mertens_of_RH (hRH : RiemannHypothesis) : MertensBound := by
  intro ε' hε'
  set ε := min (ε' / 3) (1 / 4) with hεdef
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε3 : 3 * ε ≤ ε' := by have := min_le_left (ε' / 3) (1 / 4); linarith
  have hε4 : ε ≤ 1 / 4 := min_le_right _ _
  obtain ⟨K, hK0, hK⟩ := abs_mertens_nat_le hRH hε0 hε4
  refine IsBigO.of_bound (4 * K) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  set N := ⌊x⌋₊ with hNdef
  have hN : 1 ≤ N := Nat.one_le_floor_iff _ |>.mpr hx
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hm : mertens x = mertens (N : ℝ) := by
    rw [mertens, mertens, Nat.floor_natCast]
  set β : ℝ := 1 / 2 + 3 * ε with hβdef
  have hx0 : 0 < x := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 _), hm]
  have h1 := hK N hN
  have h2 : ((N : ℝ) + 1) ^ β ≤ (2 * x) ^ β :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have h3 : (2 * x) ^ β = 2 ^ β * x ^ β := Real.mul_rpow (by norm_num) hx0.le
  have h4 : (2 : ℝ) ^ β ≤ 4 := by
    calc (2 : ℝ) ^ β ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hβdef]; linarith)
      _ = 4 := by norm_num
  have h5 : x ^ β ≤ x ^ (1 / 2 + ε') := Real.rpow_le_rpow_of_exponent_le hx (by rw [hβdef]; linarith)
  have hxβ : 0 ≤ x ^ β := by positivity
  calc |(mertens (N : ℝ) : ℝ)| ≤ K * ((N : ℝ) + 1) ^ β := h1
    _ ≤ K * (2 ^ β * x ^ β) := by rw [← h3]; gcongr
    _ ≤ K * (4 * x ^ (1 / 2 + ε')) := by gcongr
    _ = 4 * K * x ^ (1 / 2 + ε') := by ring
end Mertens

end

section

open Asymptotics Filter Finset OMA.S_oeis_a070548

namespace OMA.OeisA070548

lemma sign_sub_eq_sum_moebius (n : ℕ) :
    (countSign 1 n : ℝ) - countSign (-1) n =
      ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) := by
  classical
  unfold countSign
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rcases ArithmeticFunction.moebius_eq_or k with h | h | h <;> norm_num [h]

lemma strict_bound_of_moebius_bigO
    (hMertens : ∀ δ : ℝ, 0 < δ →
      (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ (1 / 2 + δ))) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |(countSign 1 n : ℝ) - countSign (-1) n| < (n : ℝ) ^ (1 / 2 + ε) := by
  intro ε hε
  obtain ⟨C, hC⟩ := isBigO_iff.mp (hMertens (ε / 2) (by positivity))
  have hpow := (tendsto_rpow_atTop (y := ε / 2) (by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine eventually_atTop.mp ?_
  filter_upwards [hC, hpow.eventually_gt_atTop C, eventually_ge_atTop (1 : ℕ)] with n hCn hCn' hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn0 _)] at hCn
  rw [sign_sub_eq_sum_moebius]
  calc
    |∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ)| ≤ C * (n : ℝ) ^ (1 / 2 + ε / 2) := hCn
    _ < (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (1 / 2 + ε / 2) :=
      mul_lt_mul_of_pos_right hCn' (Real.rpow_pos_of_pos hn0 _)
    _ = (n : ℝ) ^ (1 / 2 + ε) := by
      rw [← Real.rpow_add hn0]
      congr 1
      ring

end OMA.OeisA070548

end

open Asymptotics Filter Finset OMA.S_oeis_a070548

theorem OMA.solution : OMA.R_oeis_a070548_R2.H1 := by
  intro hRH
  apply OMA.OeisA070548.strict_bound_of_moebius_bigO
  intro δ hδ
  have h := (Mertens.mertens_of_RH hRH δ hδ).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, Mertens.mertens, Nat.floor_natCast, Int.cast_sum] using h
