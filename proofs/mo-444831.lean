import OMAStatements.S_mo_444831
import Mathlib

open scoped BigOperators
open Filter

private lemma exp_uniform (B δ : ℝ) (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ z : ℂ, ‖z‖ ≤ B →
      ‖Complex.exp z - ∑ k ∈ Finset.range N, z ^ k / k.factorial‖ < δ := by
  let g : ℕ → ℝ := fun k => B ^ k / k.factorial
  have hg : Summable g := by
    exact Real.summable_pow_div_factorial B
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hg.hasSum.tendsto_sum_nat δ hδ
  filter_upwards [eventually_ge_atTop M] with N hN z hz
  let f : ℕ → ℂ := fun k => z ^ k / k.factorial
  have hbound (k : ℕ) : ‖f k‖ ≤ g k := by
    simp only [f, g, norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity)
  have hf : Summable (fun k => ‖f k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hg
  have he : Complex.exp z = ∑' k, f k := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
    apply tsum_congr
    intro k
    simp [f, Algebra.smul_def, div_eq_mul_inv, mul_comm]
  rw [he, ← hf.of_norm.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hgt : Summable (fun k => g (k + N)) := (summable_nat_add_iff N).mpr hg
  have hft : Summable (fun k => ‖f (k + N)‖) := (summable_nat_add_iff N).mpr hf
  calc
    _ ≤ ∑' k, ‖f (k + N)‖ := norm_tsum_le_tsum_norm hft
    _ ≤ ∑' k, g (k + N) := hft.tsum_le_tsum (fun k => hbound (k + N)) hgt
    _ < δ := by
      have H := hM N hN
      rw [Real.dist_eq, ← hg.sum_add_tsum_nat_add N] at H
      have ht : 0 ≤ ∑' k, g (k + N) := tsum_nonneg (fun _ => by dsimp [g]; positivity)
      simpa only [sub_add_cancel_left, abs_neg, abs_of_nonneg ht] using H

private lemma sum_uniform {ι : Type} (s : Finset ι) (a r : ι → ℝ) (R ε : ℝ)
    (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ x : ℝ, |x| ≤ R →
    ‖(∑ i ∈ s, (a i : ℂ) * Complex.exp (Complex.log (r i : ℂ) * x)) -
      ∑ i ∈ s, ∑ k ∈ Finset.range N, OMA.S_mo_444831.term a r i k (x : ℂ)‖ < ε := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty => exact Filter.Eventually.of_forall (fun _ x hx => by simpa using hε)
  | @insert i s hi ih =>
    have hhalf : 0 < ε / 2 := by positivity
    let B := ‖Complex.log (r i : ℂ)‖ * max R 0
    let A := ‖(a i : ℂ)‖ + 1
    have hA : 0 < A := by dsimp [A]; positivity
    filter_upwards [ih (ε / 2) hhalf, exp_uniform B (ε / 2 / A) (by dsimp [B]; positivity) (div_pos hhalf hA)] with N hn hni x hx
    let z := Complex.log (r i : ℂ) * (x : ℂ)
    have hz : ‖z‖ ≤ B := by
      rw [show ‖z‖ = ‖Complex.log (r i : ℂ)‖ * |x| by simp [z, Complex.norm_real, Real.norm_eq_abs]]
      exact mul_le_mul_of_nonneg_left (hx.trans (le_max_left _ _)) (norm_nonneg _)
    have hp : (∑ k ∈ Finset.range N, OMA.S_mo_444831.term a r i k (x : ℂ)) =
        (a i : ℂ) * ∑ k ∈ Finset.range N, z ^ k / k.factorial := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      simp [OMA.S_mo_444831.term, z, mul_div_assoc]
    have hi' : ‖(a i : ℂ) * Complex.exp z - ∑ k ∈ Finset.range N, OMA.S_mo_444831.term a r i k (x : ℂ)‖ < ε / 2 := by
      rw [hp, ← mul_sub, norm_mul]
      calc
        _ ≤ A * ‖Complex.exp z - ∑ k ∈ Finset.range N, z ^ k / k.factorial‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          dsimp [A]
          linarith
        _ < A * (ε / 2 / A) := mul_lt_mul_of_pos_left (hni z hz) hA
        _ = ε / 2 := by field_simp
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_sub_add_comm]
    exact (norm_add_le _ _).trans_lt (by linarith [hn x hx])

open OMA.S_mo_444831 in
 theorem OMA.solution : type_of% @OMA.S_mo_444831.main := by
  classical
  intro ι s a r R ε hR hε
  let t := s.filter (fun i => r i ≠ 0)
  obtain ⟨N, hN⟩ := (sum_uniform t a r R ε hε).exists
  refine ⟨N, fun x hx => ?_⟩
  have hpoly : (approx s a r N).eval (x : ℂ) =
      ∑ i ∈ t, ∑ k ∈ Finset.range N, term a r i k (x : ℂ) := by
    unfold approx
    rw [Finset.sum_comm, Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Polynomial.eval_monomial, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    simp [term, mul_pow, div_eq_mul_inv]
    ring
  have hzero : (∑ i ∈ s.filter (fun i => ¬ r i ≠ 0), a i * r i ^ x) =
      if x = 0 then ∑ i ∈ s.filter (fun i => r i = 0), a i else 0 := by
    simp only [not_not]
    split_ifs with hx0
    · simp [hx0]
    · apply Finset.sum_eq_zero
      intro i hi
      rw [(Finset.mem_filter.mp hi).2, Real.zero_rpow hx0, mul_zero]
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => r i ≠ 0), hzero, add_sub_add_right_eq_sub]
  have hre : (∑ i ∈ t, a i * r i ^ x) =
      (∑ i ∈ t, (a i : ℂ) * Complex.exp (Complex.log (r i : ℂ) * (x : ℂ))).re := by
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Real.rpow_def, Complex.cpow_def_of_ne_zero (by exact_mod_cast (Finset.mem_filter.mp hi).2)]
    simp
  change |(∑ i ∈ t, a i * r i ^ x) - ((approx s a r N).eval (x : ℂ)).re| < ε
  rw [hre, hpoly, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans_lt (hN x hx)
