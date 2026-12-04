import OMAStatements.S_mo_270592
import Mathlib

namespace OMA.P_mo_270592

open OMA.S_mo_270592
open scoped BigOperators

theorem solution : type_of% @OMA.S_mo_270592.main := by
  intro 𝔸 _ _ _ A B
  -- Formula: (fun X => X * A + A * X)^[k] B = ∑ j ∈ range (k + 1), (k.choose j) • (A^j * B * A^(k - j))!
  have hiter : ∀ k : ℕ, (fun X : 𝔸 => X * A + A * X)^[k] B =
      ∑ j ∈ Finset.range (k + 1), (k.choose j) • (A ^ j * B * A ^ (k - j)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
      have hterm1 : (∑ j ∈ Finset.range (k + 1), k.choose j • (A ^ j * B * A ^ (k - j) * A)) =
          ∑ j ∈ Finset.range (k + 1), k.choose j • (A ^ j * B * A ^ (k + 1 - j)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [mul_assoc (A ^ j * B), ← pow_succ, Nat.sub_add_comm hj_le]
      have hterm2 : (∑ j ∈ Finset.range (k + 1), k.choose j • (A * (A ^ j * B * A ^ (k - j)))) =
          ∑ j ∈ Finset.range (k + 1), k.choose j • (A ^ (j + 1) * B * A ^ (k + 1 - (j + 1))) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc A, ← mul_assoc A, ← pow_succ', Nat.succ_sub_succ]
      rw [hterm1, hterm2]
      have hsplit : (∑ j ∈ Finset.range (k + 2), (k + 1).choose j • (A ^ j * B * A ^ (k + 1 - j))) =
          (∑ j ∈ Finset.range (k + 1), k.choose j • (A ^ j * B * A ^ (k + 1 - j))) +
          (∑ j ∈ Finset.range (k + 1), k.choose j • (A ^ (j + 1) * B * A ^ (k + 1 - (j + 1)))) := by
        rw [Finset.sum_range_succ', Nat.choose_zero_right, one_smul, Nat.sub_zero]
        rw [Finset.sum_range_succ' (fun j => k.choose j • (A ^ j * B * A ^ (k + 1 - j))) k,
          Nat.choose_zero_right, one_smul, Nat.sub_zero]
        rw [Finset.sum_range_succ (fun j => k.choose j • (A ^ (j + 1) * B * A ^ (k + 1 - (j + 1)))) k,
          Nat.choose_self, one_smul]
        rw [Finset.sum_range_succ (fun j => (k + 1).choose (j + 1) • (A ^ (j + 1) * B * A ^ (k + 1 - (j + 1)))) k,
          Nat.choose_self, one_smul]
        have hmid : (∑ j ∈ Finset.range k, (k + 1).choose (j + 1) • (A ^ (j + 1) * B * A ^ (k + 1 - (j + 1)))) =
            (∑ j ∈ Finset.range k, k.choose (j + 1) • (A ^ (j + 1) * B * A ^ (k + 1 - (j + 1)))) +
            (∑ j ∈ Finset.range k, k.choose j • (A ^ (j + 1) * B * A ^ (k + 1 - (j + 1)))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Nat.choose_succ_succ, add_smul, add_comm]
        rw [hmid]
        abel
      exact hsplit.symm
  -- Rewrite term k as Cauchy product ∑ p ∈ antidiagonal k, ((p.1!)⁻¹ • A^p.1) * (B * ((p.2!)⁻¹ • A^p.2))!
  let f : ℕ → 𝔸 := fun j => ((j.factorial : ℝ)⁻¹) • A ^ j
  let g : ℕ → 𝔸 := fun j => B * (((j.factorial : ℝ)⁻¹) • A ^ j)
  have hf_sum : HasSum f (NormedSpace.exp A) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  have hg_sum : HasSum g (B * NormedSpace.exp A) := hf_sum.mul_left B
  have hf_norm : Summable (fun j => ‖f j‖) := by
    have h := (Real.summable_pow_div_factorial ‖A‖).mul_left (max ‖(1 : 𝔸)‖ 1)
    refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_) h
    dsimp only [f]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_eq_div]
    cases j with
    | zero =>
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      exact le_max_left _ _
    | succ k =>
      have hpow : ‖A ^ (k + 1)‖ ≤ ‖A‖ ^ (k + 1) := norm_pow_le' A (Nat.succ_pos k)
      have h1 : ‖A ^ (k + 1)‖ / ((k + 1).factorial : ℝ) ≤ ‖A‖ ^ (k + 1) / ((k + 1).factorial : ℝ) :=
        div_le_div_of_nonneg_right hpow (by positivity)
      have h2 : 1 ≤ max ‖(1 : 𝔸)‖ 1 := le_max_right _ _
      have hnn : 0 ≤ ‖A‖ ^ (k + 1) / ((k + 1).factorial : ℝ) := by positivity
      calc ‖A ^ (k + 1)‖ / ((k + 1).factorial : ℝ)
          ≤ 1 * (‖A‖ ^ (k + 1) / ((k + 1).factorial : ℝ)) := by linarith
        _ ≤ max ‖(1 : 𝔸)‖ 1 * (‖A‖ ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right h2 hnn
  have hg_norm : Summable (fun j => ‖g j‖) := by
    refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_) (hf_norm.mul_left ‖B‖)
    dsimp only [g]
    exact norm_mul_le B (f j)
  have hcauchy : HasSum (fun k => ∑ j ∈ Finset.range (k + 1), f j * g (k - j))
      (NormedSpace.exp A * B * NormedSpace.exp A) := by
    have h := hasSum_sum_range_mul_of_summable_norm' hf_norm hf_sum.summable hg_norm hg_sum.summable
    rwa [hf_sum.tsum_eq, hg_sum.tsum_eq, ← mul_assoc] at h
  refine hcauchy.congr_fun fun k => ?_
  rw [hiter k, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  dsimp only [f, g]
  rw [smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_smul, ← mul_assoc (A ^ j),
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  have hch := Nat.choose_mul_factorial_mul_factorial hj_le
  have hchR : (k.choose j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast hch
  have h1 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have h2 : ((k - j).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - j)
  have h3 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp [h1, h2, h3]
  linarith [hchR]

end OMA.P_mo_270592

theorem OMA.solution : type_of% @OMA.S_mo_270592.main :=
  OMA.P_mo_270592.solution
