import OMAStatements.S_mse_511378
import Mathlib

/-!
# Proof of MSE 511378: A finite denominator exclusion for ζ(3)

We establish:
- `6 / 5 < ζ(3)` via the finite partial sum of the first 16 terms (`1.200222... > 6/5`).
- `ζ(3) < 11 / 9` via the first 4 terms plus the telescoping tail bound
  `1 / (k + 1)^3 ≤ 1 / (2 * k^2) - 1 / (2 * (k + 1)^2)` (`1.208912... < 11/9`).
- No rational `a / b` with `1 ≤ b ≤ 10` lies strictly in `(6 / 5, 11 / 9)`, because
  `6 * b < 5 * a` and `9 * a < 11 * b` force `54 * b + 9 ≤ 45 * a ≤ 55 * b - 5`, so `14 ≤ b`.
-/

theorem OMA.solution : type_of% @OMA.S_mse_511378.main := by
  let f : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) ^ 3
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n => by positivity
  have hf_sum : Summable f := by
    have hpow : Summable (fun k : ℕ => ((k : ℝ) ^ (3 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3)
    have hshift : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (3 : ℝ))⁻¹) :=
      (summable_nat_add_iff 1).mpr hpow
    refine hshift.congr ?_
    intro n
    dsimp [f]
    push_cast
    rw [one_div, Real.rpow_ofNat]
  have hz_eq : OMA.S_mse_511378.zetaThree = ∑' n, f n := rfl
  have hlo : (6 : ℝ) / 5 < OMA.S_mse_511378.zetaThree := by
    rw [hz_eq]
    have hsum16 : (6 : ℝ) / 5 < ∑ i ∈ Finset.range 16, f i := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, f]
      norm_num
    have hle : ∑ i ∈ Finset.range 16, f i ≤ ∑' n, f n :=
      hf_sum.sum_le_tsum (Finset.range 16) (fun n _ => hf_nonneg n)
    exact hsum16.trans_le hle
  have hhi : OMA.S_mse_511378.zetaThree < (11 : ℝ) / 9 := by
    rw [hz_eq]
    have hsplit : ∑' n, f n = ∑ i ∈ Finset.range 4, f i + ∑' k, f (k + 4) :=
      (hf_sum.sum_add_tsum_nat_add 4).symm
    have hf_shift : Summable (fun k => f (k + 4)) := (summable_nat_add_iff 4).mpr hf_sum
    have htele : ∀ M : ℕ, ∑ k ∈ Finset.range M, f (k + 4) ≤
        1 / (2 * (4 : ℝ) ^ 2) - 1 / (2 * ((M : ℝ) + 4) ^ 2) := by
      intro M
      induction M with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hstep : f (m + 4) ≤
            1 / (2 * ((m : ℝ) + 4) ^ 2) - 1 / (2 * ((m : ℝ) + 5) ^ 2) := by
          dsimp [f]
          have hm1 : (0 : ℝ) < (m : ℝ) + 4 := by positivity
          have hm2 : (0 : ℝ) < (m : ℝ) + 5 := by positivity
          rw [le_sub_iff_add_le]
          have hcast : ((m + 4 : ℕ) : ℝ) + 1 = (m : ℝ) + 5 := by push_cast; ring
          rw [hcast]
          have h1 : 1 / ((m : ℝ) + 5) ^ 3 + 1 / (2 * ((m : ℝ) + 5) ^ 2) =
              (2 + ((m : ℝ) + 5)) / (2 * ((m : ℝ) + 5) ^ 3) := by
            field_simp
          rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have hcast' : ((m + 1 : ℕ) : ℝ) + 4 = (m : ℝ) + 5 := by push_cast; ring
        rw [hcast']
        linarith
    have htail_le : ∑' k, f (k + 4) ≤ 1 / 32 := by
      have hbound : ∀ M : ℕ, ∑ k ∈ Finset.range M, f (k + 4) ≤ 1 / 32 := by
        intro M
        have h0 : 0 ≤ 1 / (2 * ((M : ℝ) + 4) ^ 2) := by positivity
        linarith [htele M]
      exact le_of_tendsto (hf_shift.hasSum.tendsto_sum_nat) (Filter.Eventually.of_forall hbound)
    have hsum4 : ∑ i ∈ Finset.range 4, f i + 1 / 32 < (11 : ℝ) / 9 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, f]
      norm_num
    calc
      ∑' n, f n = ∑ i ∈ Finset.range 4, f i + ∑' k, f (k + 4) := hsplit
      _ ≤ ∑ i ∈ Finset.range 4, f i + 1 / 32 := by gcongr
      _ < (11 : ℝ) / 9 := hsum4
  refine ⟨hlo, hhi, ?_⟩
  intro a b hb hb10 hEq
  rw [hEq] at hlo hhi
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have h1 : (6 : ℝ) * b < 5 * a := by
    have := mul_lt_mul_of_pos_right hlo hb_pos
    field_simp at this
    linarith
  have h2 : (9 : ℝ) * a < 11 * b := by
    have := mul_lt_mul_of_pos_right hhi hb_pos
    field_simp at this
    linarith
  have h1z : (6 : ℤ) * b < 5 * a := by exact_mod_cast h1
  have h2z : (9 : ℤ) * a < 11 * b := by exact_mod_cast h2
  omega
