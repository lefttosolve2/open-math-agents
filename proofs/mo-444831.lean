import OMAStatements.S_mo_444831

namespace OMA.P_mo_444831

open OMA.S_mo_444831 Filter Topology
open scoped BigOperators

theorem solution : type_of% @OMA.S_mo_444831.main := by
  classical
  intro ι s a r R ε hR hε
  let s_nz : Finset ι := s.filter (fun i => r i ≠ 0)
  let s_z : Finset ι := s.filter (fun i => r i = 0)
  -- Uniform Taylor bound for each i ∈ s_nz on |x| ≤ R
  have hterm_unif : ∀ (c : ℝ) (L : ℂ) (δ : ℝ), 0 < δ →
      ∃ N : ℕ, ∀ (M : ℕ), N ≤ M → ∀ x : ℝ, |x| ≤ R →
        ‖(c : ℂ) * (Complex.exp (L * (x : ℂ)) -
          ∑ k ∈ Finset.range M, (L * (x : ℂ)) ^ k / (k.factorial : ℂ))‖ < δ := by
    intro c L δ hδ
    let B : ℝ := ‖L‖ * R
    have hB_nn : 0 ≤ B := mul_nonneg (norm_nonneg L) hR
    -- Series ∑ B^k / k! converges, so its tail goes to 0!
    have hsumm : Summable (fun k : ℕ => (|c| + 1) * (B ^ k / (k.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial B).mul_left (|c| + 1)
    have htend : Tendsto (fun M : ℕ => ∑' k : ℕ, (|c| + 1) * (B ^ (k + M) / ((k + M).factorial : ℝ)))
        atTop (𝓝 0) := by
      have h1 := hsumm.hasSum.tendsto_sum_nat
      have htail : ∀ M : ℕ, (∑' k : ℕ, (|c| + 1) * (B ^ (k + M) / ((k + M).factorial : ℝ))) =
          (∑' k : ℕ, (|c| + 1) * (B ^ k / (k.factorial : ℝ))) -
          ∑ k ∈ Finset.range M, (|c| + 1) * (B ^ k / (k.factorial : ℝ)) := by
        intro M
        have := hsumm.sum_add_tsum_nat_add M
        linarith
      simp_rw [htail]
      simpa using (tendsto_const_nhds (x := ∑' k : ℕ, (|c| + 1) * (B ^ k / (k.factorial : ℝ)))).sub h1
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend δ hδ
    refine ⟨N, fun M hM x hx => ?_⟩
    have hLx : ‖L * (x : ℂ)‖ ≤ B := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hx (norm_nonneg L)
    have hexp_has : HasSum (fun k : ℕ => (L * (x : ℂ)) ^ k / (k.factorial : ℂ))
        (Complex.exp (L * (x : ℂ))) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp (L * (x : ℂ))
    have htail_eq : Complex.exp (L * (x : ℂ)) -
        ∑ k ∈ Finset.range M, (L * (x : ℂ)) ^ k / (k.factorial : ℂ) =
        ∑' k : ℕ, (L * (x : ℂ)) ^ (k + M) / ((k + M).factorial : ℂ) := by
      have hsplit := hexp_has.summable.sum_add_tsum_nat_add M
      rw [hexp_has.tsum_eq] at hsplit
      exact (eq_sub_of_add_eq' hsplit).symm
    rw [htail_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hnorm_le : ‖∑' k : ℕ, (L * (x : ℂ)) ^ (k + M) / ((k + M).factorial : ℂ)‖ ≤
        ∑' k : ℕ, B ^ (k + M) / ((k + M).factorial : ℝ) := by
      have hsumm_shift : Summable (fun k : ℕ => B ^ (k + M) / ((k + M).factorial : ℝ)) :=
        (Real.summable_pow_div_factorial B).comp_injective (add_left_injective M)
      have hterm_le : ∀ k : ℕ,
          ‖(L * (x : ℂ)) ^ (k + M) / ((k + M).factorial : ℂ)‖ ≤
          B ^ (k + M) / ((k + M).factorial : ℝ) := by
        intro k
        rw [norm_div, norm_pow, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hLx _) (by positivity)
      have hsumm_norm : Summable (fun k : ℕ => ‖(L * (x : ℂ)) ^ (k + M) / ((k + M).factorial : ℂ)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsumm_shift
      exact (norm_tsum_le_tsum_norm hsumm_norm).trans (hsumm_norm.tsum_le_tsum hterm_le hsumm_shift)
    have htail_lt : (∑' k : ℕ, (|c| + 1) * (B ^ (k + M) / ((k + M).factorial : ℝ))) < δ := by
      have h := hN M hM
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun k => by positivity)] at h
      exact h
    rw [tsum_mul_left] at htail_lt
    have htsum_nn : 0 ≤ ∑' k : ℕ, B ^ (k + M) / ((k + M).factorial : ℝ) :=
      tsum_nonneg fun k => by positivity
    calc |c| * ‖∑' k : ℕ, (L * (x : ℂ)) ^ (k + M) / ((k + M).factorial : ℂ)‖
        ≤ |c| * ∑' k : ℕ, B ^ (k + M) / ((k + M).factorial : ℝ) :=
          mul_le_mul_of_nonneg_left hnorm_le (abs_nonneg c)
      _ ≤ (|c| + 1) * ∑' k : ℕ, B ^ (k + M) / ((k + M).factorial : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) htsum_nn
      _ < δ := htail_lt
  -- Choose a single N valid for all i ∈ s_nz
  let δ : ℝ := ε / ((s_nz.card : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have hex : ∀ i : ι, ∃ N : ℕ, ∀ M ≥ N, ∀ x : ℝ, |x| ≤ R →
      ‖(a i : ℂ) * (Complex.exp (Complex.log (r i : ℂ) * (x : ℂ)) -
        ∑ k ∈ Finset.range M, (Complex.log (r i : ℂ) * (x : ℂ)) ^ k / (k.factorial : ℂ))‖ < δ :=
    fun i => hterm_unif (a i) (Complex.log (r i : ℂ)) δ hδ
  choose Nf hNf using hex
  let N : ℕ := s_nz.sup Nf
  refine ⟨N, fun x hx => ?_⟩
  -- Rewrite approx evaluation
  have happrox_eval : ((approx s a r N).eval (x : ℂ)).re =
      ∑ i ∈ s_nz, ((a i : ℂ) * ∑ k ∈ Finset.range N,
        (Complex.log (r i : ℂ) * (x : ℂ)) ^ k / (k.factorial : ℂ)).re := by
    unfold approx
    rw [Polynomial.eval_finsetSum]
    have hmon : ∀ k ∈ Finset.range N,
        (Polynomial.monomial k (∑ i ∈ s_nz, term a r i k 1)).eval (x : ℂ) =
        ∑ i ∈ s_nz, (a i : ℂ) * ((Complex.log (r i : ℂ) * (x : ℂ)) ^ k / (k.factorial : ℂ)) := by
      intro k _
      rw [Polynomial.eval_monomial, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold term
      rw [mul_one, mul_pow]
      ring
    rw [Finset.sum_congr rfl hmon, Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Complex.re_sum]
  -- Split ∑ i ∈ s into s_nz and s_z
  have hsplit : (∑ i ∈ s, a i * r i ^ x) =
      (∑ i ∈ s_nz, a i * r i ^ x) + (if x = 0 then ∑ i ∈ s_z, a i else 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i => r i ≠ 0)]
    congr 1
    have hsz_eq : s.filter (fun i => ¬ r i ≠ 0) = s_z := by
      ext i; simp [s_z]
    rw [hsz_eq]
    by_cases hx0 : x = 0
    · subst hx0
      simp only [↓reduceIte, Real.rpow_zero, mul_one]
    · simp only [hx0, ↓reduceIte]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2, Real.zero_rpow hx0, mul_zero]
  rw [hsplit, add_sub_add_right_eq_sub, happrox_eval, ← Finset.sum_sub_distrib]
  have hnz_eq : ∀ i ∈ s_nz,
      a i * r i ^ x - ((a i : ℂ) * ∑ k ∈ Finset.range N,
        (Complex.log (r i : ℂ) * (x : ℂ)) ^ k / (k.factorial : ℂ)).re =
      ((a i : ℂ) * (Complex.exp (Complex.log (r i : ℂ) * (x : ℂ)) -
        ∑ k ∈ Finset.range N, (Complex.log (r i : ℂ) * (x : ℂ)) ^ k / (k.factorial : ℂ))).re := by
    intro i hi
    have hri : r i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hrpow : r i ^ x = (Complex.exp (Complex.log (r i : ℂ) * (x : ℂ))).re := by
      rw [Real.rpow_def, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hri)]
    rw [mul_sub, Complex.sub_re, hrpow]
    congr 1
    simp [Complex.mul_re]
  rw [Finset.sum_congr rfl hnz_eq]
  calc |∑ i ∈ s_nz, ((a i : ℂ) * (Complex.exp (Complex.log (r i : ℂ) * (x : ℂ)) -
          ∑ k ∈ Finset.range N, (Complex.log (r i : ℂ) * (x : ℂ)) ^ k / (k.factorial : ℂ))).re|
      ≤ ∑ i ∈ s_nz, |((a i : ℂ) * (Complex.exp (Complex.log (r i : ℂ) * (x : ℂ)) -
          ∑ k ∈ Finset.range N, (Complex.log (r i : ℂ) * (x : ℂ)) ^ k / (k.factorial : ℂ))).re| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s_nz, ‖(a i : ℂ) * (Complex.exp (Complex.log (r i : ℂ) * (x : ℂ)) -
          ∑ k ∈ Finset.range N, (Complex.log (r i : ℂ) * (x : ℂ)) ^ k / (k.factorial : ℂ))‖ :=
        Finset.sum_le_sum fun i _ => Complex.abs_re_le_norm _
    _ ≤ ∑ _i ∈ s_nz, δ :=
        Finset.sum_le_sum fun i hi => le_of_lt (hNf i N (Finset.le_sup hi) x hx)
    _ = (s_nz.card : ℝ) * δ := by simp
    _ < ε := by
        dsimp only [δ]
        have hpos : (0 : ℝ) < (s_nz.card : ℝ) + 1 := by positivity
        rw [mul_div_assoc', div_lt_iff₀ hpos]
        nlinarith

end OMA.P_mo_444831

theorem OMA.solution : type_of% @OMA.S_mo_444831.main :=
  OMA.P_mo_444831.solution
