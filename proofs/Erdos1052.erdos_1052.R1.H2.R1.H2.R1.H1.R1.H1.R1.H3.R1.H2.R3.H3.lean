import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R3.H3

Suppose `k = |S| ≥ 21`. Every factor `(z + 1) / (z - 2 - k)` is at least `1 + 24 / z`
(because `k + 3 ≥ 24` and `0 < z - 2 - k ≤ z`), so `1 + ∑ 24 / z ≤ ∏ (z + 1) / (z - 2 - k) ≤ 2101 / 2097`
and `∑ 5 / z ≤ 5 / 12582`. On the other hand `∏ (1 + a) ≤ 1 / (1 - ∑ a)` for `0 ≤ a ≤ 1`
(as `∏ (1 + a) ∏ (1 - a) = ∏ (1 - a²) ≤ 1` and `∏ (1 - a) ≥ 1 - ∑ a`), so
`∏ (1 + 5 / z) ≤ 12582 / 12577 < 2501 / 2500`, a contradiction.
-/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R3
-- Credit: @SulkBash

namespace Erdos1052StepCard20

open Finset

lemma one_add_sum_le_prod (S : Finset ℕ) (b : ℕ → ℚ) (hb : ∀ z ∈ S, 0 ≤ b z) :
    1 + ∑ z ∈ S, b z ≤ ∏ z ∈ S, (1 + b z) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [sum_insert hx, prod_insert hx]
    have hS := ih (fun z hz => hb z (mem_insert_of_mem hz))
    have hx0 := hb x (mem_insert_self x S)
    have hs0 : 0 ≤ ∑ z ∈ S, b z := sum_nonneg (fun z hz => hb z (mem_insert_of_mem hz))
    nlinarith [mul_le_mul_of_nonneg_left hS (by linarith : (0 : ℚ) ≤ 1 + b x), mul_nonneg hx0 hs0]

lemma one_sub_sum_le_prod (S : Finset ℕ) (a : ℕ → ℚ) (h0 : ∀ z ∈ S, 0 ≤ a z)
    (h1 : ∀ z ∈ S, a z ≤ 1) : 1 - ∑ z ∈ S, a z ≤ ∏ z ∈ S, (1 - a z) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [sum_insert hx, prod_insert hx]
    have hS := ih (fun z hz => h0 z (mem_insert_of_mem hz)) (fun z hz => h1 z (mem_insert_of_mem hz))
    have hx0 := h0 x (mem_insert_self x S)
    have hx1 := h1 x (mem_insert_self x S)
    have hs0 : 0 ≤ ∑ z ∈ S, a z := sum_nonneg (fun z hz => h0 z (mem_insert_of_mem hz))
    nlinarith [mul_le_mul_of_nonneg_left hS (by linarith : (0 : ℚ) ≤ 1 - a x), mul_nonneg hx0 hs0]

lemma prod_one_add_le (S : Finset ℕ) (a : ℕ → ℚ) (h0 : ∀ z ∈ S, 0 ≤ a z)
    (h1 : ∀ z ∈ S, a z ≤ 1) (hs : ∑ z ∈ S, a z < 1) :
    ∏ z ∈ S, (1 + a z) ≤ 1 / (1 - ∑ z ∈ S, a z) := by
  have hpos : 0 < 1 - ∑ z ∈ S, a z := by linarith
  have hPm := one_sub_sum_le_prod S a h0 h1
  have hPp : 0 ≤ ∏ z ∈ S, (1 + a z) :=
    prod_nonneg (fun z hz => by linarith [h0 z hz])
  have hmul : (∏ z ∈ S, (1 + a z)) * (∏ z ∈ S, (1 - a z)) = ∏ z ∈ S, (1 - a z ^ 2) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl (fun z _ => by ring)
  have hle1 : ∏ z ∈ S, (1 - a z ^ 2) ≤ 1 :=
    prod_le_one (fun z hz => by nlinarith [h0 z hz, h1 z hz])
      (fun z hz => by nlinarith [h0 z hz])
  rw [le_div_iff₀ hpos]
  calc (∏ z ∈ S, (1 + a z)) * (1 - ∑ z ∈ S, a z)
      ≤ (∏ z ∈ S, (1 + a z)) * (∏ z ∈ S, (1 - a z)) := mul_le_mul_of_nonneg_left hPm hPp
    _ ≤ 1 := hmul ▸ hle1

end Erdos1052StepCard20

open Erdos1052StepCard20 Finset in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3.H3 := by
  intro S hz hprod hlow
  by_contra hk
  push_neg at hk
  have hk21 : (21 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hk
  have hz24 : ∀ z ∈ S, (24 : ℚ) ≤ (z : ℚ) := by
    intro z hzS
    have := hz z hzS
    exact_mod_cast (by omega : 24 ≤ z)
  have hzpos : ∀ z ∈ S, (0 : ℚ) < (z : ℚ) := fun z hzS => by linarith [hz24 z hzS]
  -- each factor dominates `1 + 24 / z`
  have hfac : ∀ z ∈ S, 1 + 24 / (z : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
    intro z hzS
    have hzk : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast hz z hzS
    have hd : 0 < (z : ℚ) - 2 - (S.card : ℚ) := by linarith
    have hz0 := hzpos z hzS
    rw [le_div_iff₀ hd]
    have h24 : 24 / (z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)) ≤ 24 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hz0]
      nlinarith
    nlinarith
  have hb0 : ∀ z ∈ S, (0 : ℚ) ≤ 24 / (z : ℚ) := fun z hzS => (div_pos (by norm_num) (hzpos z hzS)).le
  have hsum24 : 1 + ∑ z ∈ S, 24 / (z : ℚ) ≤ 2101 / 2097 :=
    calc 1 + ∑ z ∈ S, 24 / (z : ℚ) ≤ ∏ z ∈ S, (1 + 24 / (z : ℚ)) := one_add_sum_le_prod S _ hb0
      _ ≤ ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
          prod_le_prod (fun z hzS => by linarith [hb0 z hzS]) hfac
      _ ≤ 2101 / 2097 := hprod
  -- translate to `∑ 5 / z`
  have hrel : ∑ z ∈ S, 5 / (z : ℚ) = 5 / 24 * ∑ z ∈ S, 24 / (z : ℚ) := by
    rw [mul_sum]
    exact sum_congr rfl (fun z hzS => by have := (hzpos z hzS).ne'; field_simp)
  have hsum5 : ∑ z ∈ S, 5 / (z : ℚ) ≤ 5 / 12582 := by
    rw [hrel]; linarith
  have ha0 : ∀ z ∈ S, (0 : ℚ) ≤ 5 / (z : ℚ) := fun z hzS => (div_pos (by norm_num) (hzpos z hzS)).le
  have ha1 : ∀ z ∈ S, 5 / (z : ℚ) ≤ 1 := by
    intro z hzS
    rw [div_le_one (hzpos z hzS)]
    linarith [hz24 z hzS]
  have hup := prod_one_add_le S (fun z => 5 / (z : ℚ)) ha0 ha1 (by linarith)
  have hden : (12577 : ℚ) / 12582 ≤ 1 - ∑ z ∈ S, 5 / (z : ℚ) := by linarith
  have hup2 : 1 / (1 - ∑ z ∈ S, 5 / (z : ℚ)) ≤ 12582 / 12577 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 12582 / 12577 := hup.trans hup2
  linarith
