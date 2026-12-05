import OMAStatements.S_mo_444831
import Mathlib

/-!
# Proof for `mo-444831`

Proves `OMA.S_mo_444831.main`. Splitting the sum `∑ i ∈ s, a i * r i ^ x` into `r i ≠ 0` and
`r i = 0`:
* When `r i = 0`, `0 ^ x` is `1` at `x = 0` and `0` otherwise, matching the correction term.
* When `r i ≠ 0`, `r i ^ x` agrees with `(Complex.exp (Complex.log (r i : ℂ) * x)).re` for all
  real `x` (both for `r i > 0` and `r i < 0`, via the principal complex logarithm).
Since `Complex.exp` is the limit of its power series and `‖Complex.log (r i : ℂ) * x‖` is uniformly
bounded by `‖Complex.log (r i : ℂ)‖ * R` on `[-R, R]`, the finite sum of polynomial approximations
converges uniformly to the target on `[-R, R]`.
-/

open scoped BigOperators

namespace OMA.P_mo_444831

private lemma rpow_eq_cexp_re (r x : ℝ) (hr : r ≠ 0) :
    r ^ x = (Complex.exp (Complex.log (r : ℂ) * (x : ℂ))).re := by
  rcases lt_or_gt_of_ne hr with hrneg | hrpos
  · rw [Real.rpow_def_of_neg hrneg]
    have hlog_re : (Complex.log (r : ℂ)).re = Real.log r := by
      rw [Complex.log_re, Complex.norm_real, Real.norm_eq_abs, Real.log_abs]
    have hlog_im : (Complex.log (r : ℂ)).im = Real.pi := by
      rw [Complex.log_im]
      exact Complex.arg_ofReal_of_neg hrneg
    have hlog : Complex.log (r : ℂ) = (Real.log r : ℂ) + (Real.pi : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hlog_re, hlog_im]
    rw [hlog, add_mul, mul_right_comm, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.exp_add, Complex.mul_re, Complex.exp_ofReal_re, Complex.exp_ofReal_im,
      Complex.exp_ofReal_mul_I_re, mul_comm x Real.pi]
    simp
  · rw [Real.rpow_def_of_pos hrpos]
    have hlog : Complex.log (r : ℂ) = (Real.log r : ℂ) := by
      rw [← Complex.ofReal_log hrpos.le]
    rw [hlog, ← Complex.ofReal_mul, Complex.exp_ofReal_re]

private lemma approx_eval_eq {ι : Type*} (s : Finset ι) (a r : ι → ℝ) (N : ℕ) (x : ℝ) :
    (OMA.S_mo_444831.approx s a r N).eval (x : ℂ) =
      ∑ i ∈ s.filter (fun i => r i ≠ 0),
        (a i : ℂ) * ∑ k ∈ Finset.range N, (Complex.log (r i : ℂ) * (x : ℂ)) ^ k / k.factorial := by
  unfold OMA.S_mo_444831.approx OMA.S_mo_444831.term
  rw [Polynomial.eval_finsetSum]
  simp_rw [Polynomial.eval_monomial, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma exp_sub_partial_bound (z : ℂ) (B : ℝ) (hz : ‖z‖ ≤ B) (N : ℕ) :
    ‖Complex.exp z - ∑ k ∈ Finset.range N, z ^ k / k.factorial‖ ≤
      ∑' k : ℕ, B ^ (k + N) / ((k + N).factorial : ℝ) := by
  have hB : 0 ≤ B := (norm_nonneg z).trans hz
  have hhas : HasSum (fun k : ℕ => z ^ k / k.factorial) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  have hshift := (hasSum_nat_add_iff' N).mpr hhas
  have hsub : Complex.exp z - ∑ k ∈ Finset.range N, z ^ k / k.factorial =
      ∑' k : ℕ, z ^ (k + N) / ((k + N).factorial : ℂ) := hshift.tsum_eq.symm
  rw [hsub]
  have hsumB : Summable (fun k : ℕ => B ^ (k + N) / ((k + N).factorial : ℝ)) :=
    (Real.summable_pow_div_factorial B).comp_injective (fun a b hab => by omega)
  have hsumZ : Summable (fun k : ℕ => ‖z ^ (k + N) / ((k + N).factorial : ℂ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsumB
    rw [norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz (k + N))
      (Nat.cast_nonneg _)
  calc
    ‖∑' k : ℕ, z ^ (k + N) / ((k + N).factorial : ℂ)‖
        ≤ ∑' k : ℕ, ‖z ^ (k + N) / ((k + N).factorial : ℂ)‖ := norm_tsum_le_tsum_norm hsumZ
    _ ≤ ∑' k : ℕ, B ^ (k + N) / ((k + N).factorial : ℝ) := by
        refine hsumZ.tsum_le_tsum (fun k => ?_) hsumB
        rw [norm_div, norm_pow, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz (k + N))
          (Nat.cast_nonneg _)

end OMA.P_mo_444831

theorem OMA.solution : type_of% @OMA.S_mo_444831.main := by
  intro ι s a r R ε hR hε
  let M : ℝ := 1 + Finset.sum s (fun i => |a i|)
  have hM : 0 < M := by
    have hs : 0 ≤ Finset.sum s (fun i => |a i|) := Finset.sum_nonneg fun i _ => abs_nonneg (a i)
    linarith
  have htend : ∀ i ∈ s, Filter.Tendsto
      (fun N : ℕ => ∑' k : ℕ, (‖Complex.log (r i : ℂ)‖ * R) ^ (k + N) / ((k + N).factorial : ℝ))
      Filter.atTop (nhds 0) := by
    intro i _
    let f := fun k : ℕ => (‖Complex.log (r i : ℂ)‖ * R) ^ k / (k.factorial : ℝ)
    have hsum : HasSum f (∑' k : ℕ, f k) :=
      (Real.summable_pow_div_factorial (‖Complex.log (r i : ℂ)‖ * R)).hasSum
    have heq : (fun N : ℕ => ∑' k : ℕ, f (k + N)) =
        (fun N : ℕ => (∑' k : ℕ, f k) - ∑ k ∈ Finset.range N, f k) := by
      funext N
      exact ((hasSum_nat_add_iff' N).mpr hsum).tsum_eq
    rw [show (fun N : ℕ => ∑' k : ℕ, (‖Complex.log (r i : ℂ)‖ * R) ^ (k + N) / ((k + N).factorial : ℝ)) =
        fun N : ℕ => ∑' k : ℕ, f (k + N) from rfl, heq]
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' k : ℕ, f k)).sub hsum.tendsto_sum_nat
  have htail : ∀ i ∈ s, ∃ N_i : ℕ, ∀ N ≥ N_i,
      ∑' k : ℕ, (‖Complex.log (r i : ℂ)‖ * R) ^ (k + N) / ((k + N).factorial : ℝ) < ε / M := by
    intro i hi
    have hev := (htend i hi).eventually (gt_mem_nhds (div_pos hε hM))
    exact Filter.eventually_atTop.mp hev
  choose N_fn hN_fn using htail
  let N : ℕ := Finset.sup s.attach (fun ⟨i, hi⟩ => N_fn i hi)
  refine ⟨N, fun x hx => ?_⟩
  have hsplit :
      (∑ i ∈ s, a i * r i ^ x) =
        (∑ i ∈ s.filter (fun i => r i ≠ 0), (a i : ℝ) * (Complex.exp (Complex.log (r i : ℂ) * (x : ℂ))).re) +
          (if x = 0 then ∑ i ∈ s.filter (fun i => r i = 0), a i else 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i => r i ≠ 0)]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [OMA.P_mo_444831.rpow_eq_cexp_re (r i) x (Finset.mem_filter.mp hi).2]
    · have hfn : s.filter (fun i => ¬ r i ≠ 0) = s.filter (fun i => r i = 0) := by
        ext i; simp
      rw [hfn]
      by_cases hx0 : x = 0
      · simp [hx0, Real.rpow_zero]
      · simp only [hx0, ↓reduceIte]
        exact Finset.sum_eq_zero fun i hi => by
          simp [(Finset.mem_filter.mp hi).2, Real.zero_rpow hx0]
  rw [hsplit]
  have heval :
      ((OMA.S_mo_444831.approx s a r N).eval (x : ℂ)).re =
        ∑ i ∈ s.filter (fun i => r i ≠ 0),
          a i * (∑ k ∈ Finset.range N, (Complex.log (r i : ℂ) * (x : ℂ)) ^ k / k.factorial).re := by
    rw [OMA.P_mo_444831.approx_eval_eq, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.mul_re]
  have hdiff :
      (∑ i ∈ s.filter (fun i => r i ≠ 0), a i * (Complex.exp (Complex.log (r i : ℂ) * (x : ℂ))).re +
        if x = 0 then ∑ i ∈ s.filter (fun i => r i = 0), a i else 0) -
      (((OMA.S_mo_444831.approx s a r N).eval (x : ℂ)).re +
        if x = 0 then ∑ i ∈ s.filter (fun i => r i = 0), a i else 0) =
      ∑ i ∈ s.filter (fun i => r i ≠ 0),
        a i * ((Complex.exp (Complex.log (r i : ℂ) * (x : ℂ)) -
          ∑ k ∈ Finset.range N, (Complex.log (r i : ℂ) * (x : ℂ)) ^ k / k.factorial).re) := by
    rw [heval, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_sub, Complex.sub_re]
  rw [hdiff]
  calc
    |∑ i ∈ s.filter (fun i => r i ≠ 0),
        a i * ((Complex.exp (Complex.log (r i : ℂ) * (x : ℂ)) -
          ∑ k ∈ Finset.range N, (Complex.log (r i : ℂ) * (x : ℂ)) ^ k / k.factorial).re)|
        ≤ ∑ i ∈ s.filter (fun i => r i ≠ 0),
            |a i * ((Complex.exp (Complex.log (r i : ℂ) * (x : ℂ)) -
              ∑ k ∈ Finset.range N, (Complex.log (r i : ℂ) * (x : ℂ)) ^ k / k.factorial).re)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s.filter (fun i => r i ≠ 0), |a i| * (ε / M) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have his : i ∈ s := (Finset.mem_filter.mp hi).1
        have hNi : N_fn i his ≤ N :=
          Finset.le_sup (f := fun ⟨j, hj⟩ => N_fn j hj) (Finset.mem_attach s ⟨i, his⟩)
        have hz : ‖Complex.log (r i : ℂ) * (x : ℂ)‖ ≤ ‖Complex.log (r i : ℂ)‖ * R := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
        have hbd1 : |(Complex.exp (Complex.log (r i : ℂ) * (x : ℂ)) -
            ∑ k ∈ Finset.range N, (Complex.log (r i : ℂ) * (x : ℂ)) ^ k / k.factorial).re| ≤
            ε / M := by
          calc
            |(Complex.exp (Complex.log (r i : ℂ) * (x : ℂ)) -
                ∑ k ∈ Finset.range N, (Complex.log (r i : ℂ) * (x : ℂ)) ^ k / k.factorial).re|
                ≤ ‖Complex.exp (Complex.log (r i : ℂ) * (x : ℂ)) -
                    ∑ k ∈ Finset.range N, (Complex.log (r i : ℂ) * (x : ℂ)) ^ k / k.factorial‖ :=
              Complex.abs_re_le_norm _
            _ ≤ ∑' k : ℕ, (‖Complex.log (r i : ℂ)‖ * R) ^ (k + N) / ((k + N).factorial : ℝ) :=
              OMA.P_mo_444831.exp_sub_partial_bound _ _ hz N
            _ ≤ ε / M := (hN_fn i his N hNi).le
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hbd1 (abs_nonneg _)
    _ = (∑ i ∈ s.filter (fun i => r i ≠ 0), |a i|) * (ε / M) := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i ∈ s, |a i|) * (ε / M) := by
        refine mul_le_mul_of_nonneg_right ?_ (div_pos hε hM).le
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _
    _ < M * (ε / M) := by
        refine mul_lt_mul_of_pos_right ?_ (div_pos hε hM)
        dsimp [M]; linarith
    _ = ε := mul_div_cancel₀ ε hM.ne'
