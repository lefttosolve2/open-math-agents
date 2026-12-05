import OMAStatements.S_mo_444831
import Mathlib

namespace OMA.X_mo_444831
open OMA.S_mo_444831

open Filter Topology in
theorem sol : ∀ {ι : Type} (s : Finset ι) (a r : ι → ℝ) (R ε : ℝ),
    0 ≤ R → 0 < ε →
    ∃ N : ℕ, ∀ x : ℝ, |x| ≤ R →
      |(∑ i ∈ s, a i * r i ^ x) -
        (((approx s a r N).eval (x : ℂ)).re +
          if x = 0 then ∑ i ∈ s.filter (fun i => r i = 0), a i else 0)| < ε := by
  intro ι s a r R ε hR hε
  set L : ι → ℂ := fun i => Complex.log (r i : ℂ)
  set M : ℝ := (∑ i ∈ s, ‖L i‖) * R
  set A : ℝ := ∑ i ∈ s, |a i|
  have hM : 0 ≤ M := mul_nonneg (Finset.sum_nonneg (fun i _ => norm_nonneg _)) hR
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have ht := (FloorSemiring.tendsto_pow_div_factorial_atTop M).mul_const (2 * (A + 1))
  rw [zero_mul] at ht
  have h1 : ∀ᶠ N : ℕ in atTop, M ^ N / (N.factorial : ℝ) * (2 * (A + 1)) < ε :=
    ht.eventually (gt_mem_nhds hε)
  have h2 : ∀ᶠ N : ℕ in atTop, ⌈2 * M⌉₊ ≤ N := eventually_ge_atTop _
  obtain ⟨N, hN1, hN2⟩ := (h1.and h2).exists
  refine ⟨N, fun x hx => ?_⟩
  have hbound : ∀ i ∈ s, ‖Complex.exp (L i * x) - ∑ m ∈ Finset.range N, (L i * x) ^ m / (m.factorial : ℂ)‖
      ≤ M ^ N / (N.factorial : ℝ) * 2 := by
    intro i hi
    have hn : ‖L i * (x : ℂ)‖ ≤ M := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (Finset.single_le_sum (f := fun i => ‖L i‖) (fun j _ => norm_nonneg _) hi) hx
        (abs_nonneg _) (Finset.sum_nonneg (fun i _ => norm_nonneg _))
    have hN2' : 2 * M ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hN2)
    calc _ ≤ ‖L i * (x : ℂ)‖ ^ N / (N.factorial : ℝ) * 2 := by
          apply Complex.exp_bound'
          rw [div_le_iff₀ (by positivity)]
          push_cast
          linarith
      _ ≤ M ^ N / (N.factorial : ℝ) * 2 := by gcongr
  have eq1 : ∑ i ∈ s, a i * r i ^ x =
      ∑ i ∈ s.filter (fun i => r i ≠ 0), a i * (Complex.exp (L i * x)).re +
        (if x = 0 then ∑ i ∈ s.filter (fun i => r i = 0), a i else 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i => r i ≠ 0)]
    congr 1
    · refine Finset.sum_congr rfl (fun i hi => ?_)
      have hr : r i ≠ 0 := (Finset.mem_filter.1 hi).2
      rw [Real.rpow_def, Complex.cpow_def_of_ne_zero (by exact_mod_cast hr)]
    · have hf : s.filter (fun i => ¬ r i ≠ 0) = s.filter (fun i => r i = 0) := by
        apply Finset.filter_congr; intro i _; simp
      rw [hf]
      split_ifs with h0
      · refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [h0, Real.rpow_zero, mul_one]
      · apply Finset.sum_eq_zero
        intro i hi
        rw [(Finset.mem_filter.1 hi).2, Real.zero_rpow h0, mul_zero]
  have eq2 : (approx s a r N).eval (x : ℂ) = ∑ i ∈ s.filter (fun i => r i ≠ 0),
      (a i : ℂ) * ∑ m ∈ Finset.range N, (L i * x) ^ m / (m.factorial : ℂ) := by
    simp only [approx, Polynomial.eval_finset_sum, Polynomial.eval_monomial, term, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    simp only [L, mul_one, mul_pow]
    ring
  rw [eq1, eq2, Complex.re_sum]
  have eq3 : ∑ i ∈ s.filter (fun i => r i ≠ 0), a i * (Complex.exp (L i * x)).re +
      (if x = 0 then ∑ i ∈ s.filter (fun i => r i = 0), a i else 0) -
      (∑ i ∈ s.filter (fun i => r i ≠ 0),
        ((a i : ℂ) * ∑ m ∈ Finset.range N, (L i * x) ^ m / (m.factorial : ℂ)).re +
        (if x = 0 then ∑ i ∈ s.filter (fun i => r i = 0), a i else 0)) =
      ∑ i ∈ s.filter (fun i => r i ≠ 0), a i * (Complex.exp (L i * x) -
        ∑ m ∈ Finset.range N, (L i * x) ^ m / (m.factorial : ℂ)).re := by
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.re_ofReal_mul, Complex.sub_re]
    ring
  rw [eq3]
  calc _ ≤ ∑ i ∈ s.filter (fun i => r i ≠ 0), |a i * (Complex.exp (L i * x) -
        ∑ m ∈ Finset.range N, (L i * x) ^ m / (m.factorial : ℂ)).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s.filter (fun i => r i ≠ 0), |a i| * (M ^ N / (N.factorial : ℝ) * 2) := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        rw [abs_mul]
        gcongr
        exact le_trans (Complex.abs_re_le_norm _) (hbound i (Finset.mem_filter.1 hi).1)
    _ ≤ ∑ i ∈ s, |a i| * (M ^ N / (N.factorial : ℝ) * 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => mul_nonneg (abs_nonneg _) (by positivity))
    _ = A * (M ^ N / (N.factorial : ℝ) * 2) := by rw [← Finset.sum_mul]
    _ ≤ (A + 1) * (M ^ N / (N.factorial : ℝ) * 2) := by gcongr; linarith
    _ = M ^ N / (N.factorial : ℝ) * (2 * (A + 1)) := by ring
    _ < ε := hN1

end OMA.X_mo_444831

theorem OMA.solution : type_of% @OMA.S_mo_444831.main := OMA.X_mo_444831.sol
