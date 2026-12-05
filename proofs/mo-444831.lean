import OMAStatements.S_mo_444831
import Mathlib

-- Tail of the real exponential series is monotone in the argument on nonnegative reals.
theorem OMA.aux_tail_mono (n : ℕ) {t B : ℝ} (ht : 0 ≤ t) (htB : t ≤ B) :
    Real.exp t - ∑ m ∈ Finset.range n, t ^ m / (m.factorial : ℝ) ≤
      Real.exp B - ∑ m ∈ Finset.range n, B ^ m / (m.factorial : ℝ) := by
  have key : ∀ u : ℝ, HasSum (fun k => u ^ (k + n) / ((k + n).factorial : ℝ))
      (Real.exp u - ∑ m ∈ Finset.range n, u ^ m / (m.factorial : ℝ)) := by
    intro u
    have h := NormedSpace.expSeries_div_hasSum_exp u
    rw [← Real.exp_eq_exp_ℝ] at h
    exact (hasSum_nat_add_iff' n).mpr h
  exact hasSum_le (fun k => by gcongr) (key t) (key B)

-- The tail of the real exponential series tends to zero.
theorem OMA.aux_tail_tendsto (B : ℝ) :
    Filter.Tendsto
      (fun n : ℕ => Real.exp B - ∑ m ∈ Finset.range n, B ^ m / (m.factorial : ℝ))
      Filter.atTop (nhds 0) := by
  have h := NormedSpace.expSeries_div_hasSum_exp B
  rw [← Real.exp_eq_exp_ℝ] at h
  have h2 := h.tendsto_sum_nat
  have h3 := (tendsto_const_nhds (x := Real.exp B)).sub h2
  simpa using h3

-- Evaluation of the approximating polynomial.
theorem OMA.aux_eval {ι : Type} (s : Finset ι) (a r : ι → ℝ) (N : ℕ) (x : ℂ) :
    (OMA.S_mo_444831.approx s a r N).eval x =
      ∑ i ∈ s.filter (fun i => r i ≠ 0), (a i : ℂ) *
        ∑ k ∈ Finset.range N, (Complex.log (r i : ℂ) * x) ^ k / (k.factorial : ℂ) := by
  unfold OMA.S_mo_444831.approx OMA.S_mo_444831.term
  rw [Polynomial.eval_finset_sum]
  simp only [Polynomial.eval_monomial, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_one, mul_pow]
  ring

-- The error is a sum of exponential tails over the nonzero bases.
theorem OMA.aux_identity {ι : Type} (s : Finset ι) (a r : ι → ℝ) (N : ℕ) (x : ℝ) :
    (∑ i ∈ s, a i * r i ^ x) -
        (((OMA.S_mo_444831.approx s a r N).eval (x : ℂ)).re +
          if x = 0 then ∑ i ∈ s.filter (fun i => r i = 0), a i else 0) =
      ∑ i ∈ s.filter (fun i => r i ≠ 0),
        a i * (Complex.exp (Complex.log (r i : ℂ) * x) -
          ∑ k ∈ Finset.range N, (Complex.log (r i : ℂ) * x) ^ k / (k.factorial : ℂ)).re := by
  have hsplit : ∑ i ∈ s, a i * r i ^ x =
      ∑ i ∈ s.filter (fun i => r i ≠ 0), a i * r i ^ x +
        ∑ i ∈ s.filter (fun i => r i = 0), a i * r i ^ x := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i => r i ≠ 0)]
    congr 2
    ext i
    simp
  have h0 : ∑ i ∈ s.filter (fun i => r i = 0), a i * r i ^ x =
      if x = 0 then ∑ i ∈ s.filter (fun i => r i = 0), a i else 0 := by
    split_ifs with hx
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [hx, Real.rpow_zero, mul_one]
    · refine Finset.sum_eq_zero fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2, Real.zero_rpow hx, mul_zero]
  have h1 : ∑ i ∈ s.filter (fun i => r i ≠ 0), a i * r i ^ x =
      ∑ i ∈ s.filter (fun i => r i ≠ 0),
        a i * (Complex.exp (Complex.log (r i : ℂ) * x)).re := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hri : (r i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Finset.mem_filter.mp hi).2
    rw [Real.rpow_def, Complex.cpow_def_of_ne_zero hri]
  rw [hsplit, h0, h1, OMA.aux_eval, Complex.re_sum]
  simp only [Complex.re_ofReal_mul, Complex.sub_re, mul_sub, Finset.sum_sub_distrib]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_444831.main := by
  intro ι s a r R ε hR hε
  have hA0 : 0 ≤ ∑ i ∈ s.filter (fun i => r i ≠ 0), |a i| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hL0 : 0 ≤ ∑ i ∈ s.filter (fun i => r i ≠ 0), ‖Complex.log (r i : ℂ)‖ :=
    Finset.sum_nonneg fun i _ => norm_nonneg _
  have hB0 : 0 ≤ R * ∑ i ∈ s.filter (fun i => r i ≠ 0), ‖Complex.log (r i : ℂ)‖ :=
    mul_nonneg hR hL0
  have hpos : 0 < ε / ((∑ i ∈ s.filter (fun i => r i ≠ 0), |a i|) + 1) := by positivity
  obtain ⟨N, hN⟩ := ((OMA.aux_tail_tendsto
    (R * ∑ i ∈ s.filter (fun i => r i ≠ 0), ‖Complex.log (r i : ℂ)‖)).eventually
      (gt_mem_nhds hpos)).exists
  have hδ0 : 0 ≤ Real.exp (R * ∑ i ∈ s.filter (fun i => r i ≠ 0), ‖Complex.log (r i : ℂ)‖) -
      ∑ m ∈ Finset.range N,
        (R * ∑ i ∈ s.filter (fun i => r i ≠ 0), ‖Complex.log (r i : ℂ)‖) ^ m /
          (m.factorial : ℝ) :=
    sub_nonneg.mpr (Real.sum_le_exp_of_nonneg hB0 N)
  refine ⟨N, fun x hx => ?_⟩
  rw [OMA.aux_identity]
  refine lt_of_le_of_lt ?_ ((lt_div_iff₀ (by positivity)).mp hN)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ0)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  refine (Complex.abs_re_le_norm _).trans ?_
  refine (Complex.norm_exp_sub_sum_le_exp_norm_sub_sum _ N).trans ?_
  refine OMA.aux_tail_mono N (norm_nonneg _) ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul hx ?_ (norm_nonneg _) hR
  exact Finset.single_le_sum (f := fun j => ‖Complex.log (r j : ℂ)‖)
    (fun j _ => norm_nonneg _) hi
