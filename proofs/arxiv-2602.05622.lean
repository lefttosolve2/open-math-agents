import OMAStatements.S_arxiv_2602_05622
import Mathlib

/-!
Key step: for 0 ≤ x < 1, the series of x^(n+1) (1-x) H_(n+1) sums to -log (1-x). Writing
a_n = x^(n+1) H_(n+1), each term is a_n - a_(n+1) + x^(n+2)/(n+2), so the partial sums are
x - a_N plus partial sums of the logarithm series without its first term; a_N tends to 0
since 0 ≤ H_n ≤ n. Taking the difference at x = p and x = 1-p gives the logistic gap.
The second claim is two geometric series, the third is a polynomial inequality, using
p(1-p) ≥ α(1-α) and α ≥ 1/2.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_05622.main := by
  intro p α τ hp0 hp1 hpa hap hα1 _
  have hH : ∀ n : ℕ, (0 : ℝ) ≤ (harmonic n : ℝ) ∧ (harmonic n : ℝ) ≤ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [harmonic_succ]
      push_cast
      have h1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
      have h2 : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
      constructor <;> linarith [ih.1, ih.2]
  have key : ∀ x : ℝ, 0 ≤ x → x < 1 →
      HasSum (fun n : ℕ => x ^ (n + 1) * (1 - x) * (harmonic (n + 1) : ℝ)) (-Real.log (1 - x)) := by
    intro x hx0 hx1
    have hlog := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
    have hs : HasSum (fun n : ℕ => x ^ (n + 1 + 1) / ((↑(n + 1) : ℝ) + 1)) (-Real.log (1 - x) - x) := by
      have h0 := (hasSum_nat_add_iff' 1).mpr hlog
      have e : ∑ i ∈ Finset.range 1, x ^ (i + 1) / ((i : ℝ) + 1) = x := by simp
      rw [e] at h0
      exact h0
    have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, x ^ (n + 1) * (1 - x) * (harmonic (n + 1) : ℝ) =
        x - x ^ (N + 1) * (harmonic (N + 1) : ℝ) +
          ∑ n ∈ Finset.range N, x ^ (n + 1 + 1) / ((↑(n + 1) : ℝ) + 1) := by
      intro N
      induction N with
      | zero => simp [harmonic]
      | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, harmonic_succ (N + 1)]
        push_cast
        ring
    have ha : Filter.Tendsto (fun N : ℕ => x ^ (N + 1) * (harmonic (N + 1) : ℝ)) Filter.atTop
        (nhds 0) := by
      have hg : Filter.Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) * x ^ (N + 1)) Filter.atTop
          (nhds 0) :=
        (tendsto_self_mul_const_pow_of_lt_one hx0 hx1).comp (Filter.tendsto_add_atTop_nat 1)
      refine squeeze_zero (fun N => mul_nonneg (pow_nonneg hx0 _) (hH _).1) (fun N => ?_) hg
      have h1 := (hH (N + 1)).2
      have h2 := pow_nonneg hx0 (N + 1)
      nlinarith
    rw [hasSum_iff_tendsto_nat_of_nonneg
      (fun n => mul_nonneg (mul_nonneg (pow_nonneg hx0 _) (by linarith)) (hH _).1)]
    have ht := (tendsto_const_nhds (x := x)).sub ha |>.add hs.tendsto_sum_nat
    rw [show -Real.log (1 - x) = x - 0 + (-Real.log (1 - x) - x) by ring]
    exact ht.congr (fun N => (hpart N).symm)
  refine ⟨?_, ?_, ?_⟩
  · have h := ((key p hp0.le hp1).sub (key (1 - p) (by linarith) (by linarith))).mul_left τ
    have hv : τ * Real.log (p / (1 - p)) = τ * (-Real.log (1 - p) - -Real.log (1 - (1 - p))) := by
      rw [sub_sub_cancel, Real.log_div hp0.ne' (by linarith : (1 : ℝ) - p ≠ 0)]
      ring
    rw [hv]
    exact h.congr_fun (fun n => by ring)
  · have h := ((hasSum_geometric_of_lt_one hp0.le hp1).mul_left p).add
      ((hasSum_geometric_of_lt_one (r := 1 - p) (by linarith) (by linarith)).mul_left (1 - p))
    have hv : p / (1 - p) + (1 - p) / p = p * (1 - p)⁻¹ + (1 - p) * (1 - (1 - p))⁻¹ := by
      rw [sub_sub_cancel]
      ring
    rw [hv]
    exact h.congr_fun (fun n => by ring)
  · have hq : (0 : ℝ) < 1 - p := by linarith
    have hβ : (0 : ℝ) < 1 - α := by linarith
    have h1 : 0 ≤ (p - (1 - α)) * (α - p) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (1 - α) * (2 * α - 1) * (1 - α) :=
      mul_nonneg (mul_nonneg hβ.le (by linarith)) hβ.le
    have h3 : 0 ≤ (p - (1 - α)) * (α - p) * (1 + 2 * (1 - α)) := mul_nonneg h1 (by linarith)
    rw [add_le_add_iff_left, div_add_div _ _ hq.ne' hp0.ne', div_le_div_iff₀ (by positivity) hβ]
    nlinarith
