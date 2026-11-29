import OMAReductions.R_Erdos147_erdos_147_variants_janzer_conjecture_R3
import Mathlib

/-! Step H1 of Erdos147.erdos_147.variants.janzer_conjecture.R3: take k with 1 / k < ε. With
t = n ^ (2 - 2 / r + 1 / k) we have t ^ (r * k) * n ^ (2 * k) = n ^ (2 * r * k + r), so the
integer bound gives e n ≤ C * t ≤ C * n ^ (2 - 2 / r + ε) for n ≥ 1. -/

namespace E147R3H1

lemma bridge (e : ℕ → ℕ) (r : ℕ) (hr : 3 ≤ r) (ε : ℝ) (m C N : ℕ)
    (hm : 1 / ((m : ℝ) + 1) < ε)
    (h : ∀ n : ℕ, N ≤ n →
      e n ^ (r * (m + 1)) * n ^ (2 * (m + 1)) ≤ C ^ (r * (m + 1)) * n ^ (2 * r * (m + 1) + r)) :
    (fun n : ℕ => (e n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (2 - 2 / (r : ℝ) + ε)) := by
  have hr0 : r ≠ 0 := by omega
  have hrr : (r : ℝ) ≠ 0 := by exact_mod_cast hr0
  have hkr : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hrk0 : r * (m + 1) ≠ 0 := Nat.mul_ne_zero hr0 (by omega)
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  filter_upwards [Filter.eventually_ge_atTop N, Filter.eventually_ge_atTop 1] with n hn hn1
  have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)]
  set t : ℝ := (n : ℝ) ^ (2 - 2 / (r : ℝ) + 1 / ((m : ℝ) + 1)) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg hn0.le _
  have h1 : t ^ (r * (m + 1)) * (n : ℝ) ^ (2 * (m + 1)) = (n : ℝ) ^ (2 * r * (m + 1) + r) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_natCast (n : ℝ) (2 * (m + 1)),
      ← Real.rpow_add hn0, ← Real.rpow_natCast (n : ℝ) (2 * r * (m + 1) + r)]
    congr 1
    push_cast
    field_simp
    ring
  have h2 : (e n : ℝ) ^ (r * (m + 1)) * (n : ℝ) ^ (2 * (m + 1)) ≤
      ((C : ℝ) * t) ^ (r * (m + 1)) * (n : ℝ) ^ (2 * (m + 1)) := by
    rw [mul_pow, mul_assoc, h1]
    exact_mod_cast h n hn
  have hpos : (0 : ℝ) < (n : ℝ) ^ (2 * (m + 1)) := pow_pos hn0 _
  have h3 := le_of_mul_le_mul_right h2 hpos
  have h4 : (0 : ℝ) ≤ (C : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) ht0
  have h5 := le_of_pow_le_pow_left₀ hrk0 h4 h3
  have h6 : t ≤ (n : ℝ) ^ (2 - 2 / (r : ℝ) + ε) := by
    apply Real.rpow_le_rpow_of_exponent_le hn1'
    linarith
  exact h5.trans (mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg _))

end E147R3H1

theorem OMA.solution : OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R3.H1 := by
  intro h r hr ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨q, H, hq, hreg, C, N, hCN⟩ := h r hr (m + 1) (by omega)
  exact ⟨q, H, hq, hreg, E147R3H1.bridge _ r hr ε m C N hm hCN⟩
