import OMAStatements.S_arxiv_2107_08947
import Mathlib

/-!
Write p = q + m and b i = a (q + i) / a q, so b 0 = 1. Dividing the root equation by
a q * x ^ q gives ∑ i < m, b (i + 1) * x ^ (i + 1) = -1, hence m ≥ 1. With Sc the sum of the
b (i + 1) ^ 2, the bound is T = (p + 1) * (Sc + 1) ≥ 2. If |x| ≥ 1 then T * |x| > 1. If |x| < 1,
Cauchy-Schwarz gives 1 ≤ Sc * (m * x ^ 2) < T ^ 2 * x ^ 2, so again T * |x| > 1.
-/

open Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2107_08947.main := by
  intro K _ _ _ p q a x hqp haq _ hx hroot
  obtain ⟨m, rfl⟩ : ∃ m, p = q + m := ⟨p - q, by omega⟩
  rw [Nat.add_sub_cancel_left] at hroot ⊢
  have hnorm : ∑ i ∈ range (m + 1), a (q + i) / a q * x ^ i = 0 := by
    have h : a q * x ^ q * ∑ i ∈ range (m + 1), a (q + i) / a q * x ^ i = 0 := by
      rw [mul_sum, ← hroot]
      refine sum_congr rfl (fun i _ => ?_)
      linear_combination (a (q + i) * x ^ q * x ^ i) * mul_inv_cancel₀ haq
    rcases mul_eq_zero.1 h with h0 | h0
    · exact absurd h0 (mul_ne_zero haq (pow_ne_zero q hx))
    · exact h0
  rw [sum_range_succ', add_zero, div_self haq, pow_zero, mul_one] at hnorm
  have hneg : ∑ i ∈ range m, a (q + (i + 1)) / a q * x ^ (i + 1) = -1 := by linarith
  have hS : ∑ i ∈ range (m + 1), (a (q + i) / a q) ^ 2 =
      ∑ i ∈ range m, (a (q + (i + 1)) / a q) ^ 2 + 1 := by
    rw [sum_range_succ', add_zero, div_self haq, one_pow]
  rw [hS]
  have hCS0 : (∑ i ∈ range m, a (q + (i + 1)) / a q * x ^ (i + 1)) ^ 2 ≤
      (∑ i ∈ range m, (a (q + (i + 1)) / a q) ^ 2) * ∑ i ∈ range m, (x ^ (i + 1)) ^ 2 :=
    sum_mul_sq_le_sq_mul_sq (range m) (fun i => a (q + (i + 1)) / a q) (fun i => x ^ (i + 1))
  rw [hneg] at hCS0
  have hScnn : 0 ≤ ∑ i ∈ range m, (a (q + (i + 1)) / a q) ^ 2 :=
    sum_nonneg (fun i _ => sq_nonneg _)
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, sum_range_zero] at hneg
      exfalso
      linarith
    · exact h0
  have hP1 : (m : K) ≤ ((q + m : ℕ) : K) := Nat.cast_le.2 (Nat.le_add_left m q)
  have hm1 : (1 : K) ≤ m := Nat.one_le_cast.2 hm
  have hx2 : 0 < x ^ 2 := lt_of_le_of_ne (sq_nonneg x) (Ne.symm (pow_ne_zero 2 hx))
  generalize ∑ i ∈ range m, (a (q + (i + 1)) / a q) ^ 2 = Sc at hScnn hCS0 ⊢
  generalize ((q + m : ℕ) : K) = P at hP1 ⊢
  have hTpos : 0 < (P + 1) * (Sc + 1) := mul_pos (by linarith) (by linarith)
  have hTm : (m : K) < (P + 1) * (Sc + 1) := by
    linarith [mul_nonneg (by linarith : (0 : K) ≤ P + 1) hScnn]
  have hTS : Sc < (P + 1) * (Sc + 1) := by
    linarith [mul_nonneg (by linarith : (0 : K) ≤ P) hScnn]
  have hT2 : 2 ≤ (P + 1) * (Sc + 1) := by
    linarith [mul_nonneg (by linarith : (0 : K) ≤ P + 1) hScnn]
  generalize (P + 1) * (Sc + 1) = T at hTpos hTm hTS hT2 ⊢
  have key : 1 < T * |x| := by
    rcases le_or_gt 1 |x| with hx1 | hx1
    · have := mul_le_mul_of_nonneg_left hx1 hTpos.le
      linarith
    · have hx2le : x ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg x) hx1.le
      have hSx : ∑ i ∈ range m, (x ^ (i + 1)) ^ 2 ≤ (m : K) * x ^ 2 := by
        calc ∑ i ∈ range m, (x ^ (i + 1)) ^ 2 ≤ ∑ i ∈ range m, x ^ 2 :=
              sum_le_sum (fun i _ => by
                rw [pow_right_comm]
                exact pow_le_of_le_one (sq_nonneg x) hx2le (Nat.succ_ne_zero i))
          _ = (m : K) * x ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]
      have hCS : 1 ≤ Sc * ((m : K) * x ^ 2) := by
        have := mul_le_mul_of_nonneg_left hSx hScnn
        linarith
      have h1 : Sc * m < T * T := by
        linarith [mul_pos hTpos (sub_pos.2 hTS), mul_nonneg hScnn (sub_nonneg.2 hTm.le)]
      have h2 : Sc * m * x ^ 2 < T * T * x ^ 2 := mul_lt_mul_of_pos_right h1 hx2
      have h3 : 1 < (T * |x|) ^ 2 := by
        rw [mul_pow, sq_abs]
        linarith
      by_contra hc
      rw [not_lt] at hc
      have := pow_le_one₀ (n := 2) (mul_nonneg hTpos.le (abs_nonneg x)) hc
      linarith
  calc T⁻¹ = T⁻¹ * 1 := (mul_one _).symm
    _ < T⁻¹ * (T * |x|) := mul_lt_mul_of_pos_left key (inv_pos.2 hTpos)
    _ = |x| := by rw [← mul_assoc, inv_mul_cancel₀ hTpos.ne', one_mul]
