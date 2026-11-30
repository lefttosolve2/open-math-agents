import OMAStatements.S_mo_444831

open Filter OMA.S_mo_444831
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_444831.main := by
  intro ι s a r R ε hR hε
  classical
  let t := s.filter (fun i => r i ≠ 0)
  let f (k : ℕ) (x : ℝ) := ∑ i ∈ t, term a r i k (x : ℂ)
  let u (k : ℕ) := ∑ i ∈ t, |a i| *
    ((‖Complex.log (r i : ℂ)‖ * R) ^ k / (k.factorial : ℝ))
  have hsum : Summable u := by
    dsimp only [u]
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((NormedSpace.expSeries_div_summable (‖Complex.log (r i : ℂ)‖ * R)).mul_left _).add ih
  have hmajor : ∀ k x, x ∈ {x : ℝ | |x| ≤ R} → ‖f k x‖ ≤ u k := by
    intro k x hx
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simp only [term, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast]
    rw [mul_div_assoc]
    gcongr
    exact hx
  have hu := tendstoUniformlyOn_tsum_nat hsum hmajor
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.mp hu ε hε).exists
  refine ⟨N, fun x hx => ?_⟩
  have herr := hN x hx
  have htsum : (∑' k, f k x) = ∑ i ∈ t,
      (a i : ℂ) * Complex.exp (Complex.log (r i : ℂ) * (x : ℂ)) := by
    have hi (i : ι) : Summable (fun k => term a r i k (x : ℂ)) := by
      simpa only [term, mul_div_assoc] using
        (NormedSpace.expSeries_div_summable (Complex.log (r i : ℂ) * (x : ℂ))).mul_left (a i : ℂ)
    rw [show (∑' k, f k x) = ∑' k, ∑ i ∈ t, term a r i k (x : ℂ) from rfl,
      Summable.tsum_finsetSum (fun i _ => hi i)]
    apply Finset.sum_congr rfl
    intro i _
    simp only [term, mul_div_assoc, tsum_mul_left, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have hpoly : (approx s a r N).eval (x : ℂ) = ∑ k ∈ Finset.range N, f k x := by
    simp only [approx, Polynomial.eval_finsetSum, Polynomial.eval_monomial, f,
      Finset.sum_mul, term, mul_one, mul_pow]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsplit : (∑ i ∈ s, a i * r i ^ x) =
      (∑' k, f k x).re + if x = 0 then ∑ i ∈ s.filter (fun i => r i = 0), a i else 0 := by
    rw [htsum, ← Finset.sum_filter_add_sum_filter_not s (fun i => r i ≠ 0)
      (fun i => a i * r i ^ x)]
    push Not
    congr 1
    · rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hr : r i ≠ 0 := (Finset.mem_filter.mp hi).2
      rw [Real.rpow_def, Complex.cpow_def, if_neg (Complex.ofReal_ne_zero.mpr hr),
        Complex.re_ofReal_mul]
    · split_ifs with h
      · simp [h]
      · exact Finset.sum_eq_zero fun i hi => by simp [(Finset.mem_filter.mp hi).2, Real.zero_rpow h]
  rw [hsplit, add_sub_add_right_eq_sub, hpoly]
  rw [dist_eq_norm] at herr
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans_lt herr
