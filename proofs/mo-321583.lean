import OMAStatements.S_mo_321583
import Mathlib

/-!
The Lambert series `∑ n^a / (1 - q^n)`.

* For `0 < q < 1`: `∑ n^a q^n / (1 - q^n) = ∑ σ_a(n) q^n` is Mathlib's
  `tsum_pow_div_one_sub_eq_tsum_sigma`, with summability from
  `summable_norm_pow_mul_geometric_div_one_sub` (`part_lt`); the terms `n^a / (1 - q^n)` are at
  least `1`, so that series diverges (`not_summable`), and `1 / (1 - x) = 1 + x / (1 - x)` gives
  the splitting of the partial sums (`partial_sum`).
* For `q > 1`: `n^a / (1 - q^n) = -(n^a r^n / (1 - r^n))` with `r = q⁻¹`, which reduces to the first
  case (`part_gt`).
-/

namespace MO321583

/-- The Lambert series in `q` with `0 < q < 1`. -/
theorem part_lt (a : ℕ) (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    Summable (fun n : ℕ+ => (n : ℝ) ^ a * q ^ (n : ℕ) / (1 - q ^ (n : ℕ))) ∧
    (∑' n : ℕ+, (n : ℝ) ^ a * q ^ (n : ℕ) / (1 - q ^ (n : ℕ))) =
      ∑' n : ℕ+, (ArithmeticFunction.sigma a n : ℝ) * q ^ (n : ℕ) := by
  have hq : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos h0]
    exact h1
  refine ⟨?_, ?_⟩
  · have h := summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℝ) a hq
    exact h.subtype _
  · exact tsum_pow_div_one_sub_eq_tsum_sigma hq a

theorem part_gt (a : ℕ) (q : ℝ) (hq : 1 < q) :
    Summable (fun n : ℕ+ => (n : ℝ) ^ a / (1 - q ^ (n : ℕ))) ∧
    (∑' n : ℕ+, (n : ℝ) ^ a / (1 - q ^ (n : ℕ))) =
      -(∑' n : ℕ+, (ArithmeticFunction.sigma a n : ℝ) * q⁻¹ ^ (n : ℕ)) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hr0 : 0 < q⁻¹ := inv_pos.mpr hq0
  have hr1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  obtain ⟨hs, ht⟩ := part_lt a q⁻¹ hr0 hr1
  have e : (fun n : ℕ+ => (n : ℝ) ^ a / (1 - q ^ (n : ℕ))) =
      fun n : ℕ+ => -((n : ℝ) ^ a * q⁻¹ ^ (n : ℕ) / (1 - q⁻¹ ^ (n : ℕ))) := by
    funext n
    have hx1 : 1 < q ^ (n : ℕ) := one_lt_pow₀ hq n.ne_zero
    have hx0 : q ^ (n : ℕ) ≠ 0 := by positivity
    have h1 : 1 - q ^ (n : ℕ) ≠ 0 := by linarith
    have h2 : q ^ (n : ℕ) - 1 ≠ 0 := by linarith
    rw [inv_pow]
    have h3 : 1 - (q ^ (n : ℕ))⁻¹ = (q ^ (n : ℕ) - 1) / q ^ (n : ℕ) := by
      field_simp
    rw [h3]
    field_simp
    ring
  rw [e]
  refine ⟨hs.neg, ?_⟩
  rw [tsum_neg, ht]

theorem not_summable (a : ℕ) (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ¬ Summable (fun n : ℕ+ => (n : ℝ) ^ a / (1 - q ^ (n : ℕ))) := by
  intro hs
  have hge : ∀ n : ℕ+, 1 ≤ (n : ℝ) ^ a / (1 - q ^ (n : ℕ)) := by
    intro n
    have hx0 : 0 < q ^ (n : ℕ) := by positivity
    have hx1 : q ^ (n : ℕ) < 1 := pow_lt_one₀ h0.le h1 n.ne_zero
    have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt n.pos
    have hna : (1 : ℝ) ≤ (n : ℝ) ^ a := one_le_pow₀ hn
    rw [one_le_div (by linarith)]
    linarith
  have hev := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds (zero_lt_one' ℝ))
  rw [Filter.eventually_cofinite] at hev
  have huniv : (Set.univ : Set ℕ+) ⊆ {n : ℕ+ | ¬ (n : ℝ) ^ a / (1 - q ^ (n : ℕ)) < 1} :=
    fun n _ => not_lt.mpr (hge n)
  exact Set.infinite_univ (hev.subset huniv)

theorem partial_sum (a : ℕ) (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ a / (1 - q ^ n)) =
      (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ a) +
        (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ a * q ^ n / (1 - q ^ n)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hx1 : q ^ n < 1 := pow_lt_one₀ h0.le h1 (by omega)
  have hne : 1 - q ^ n ≠ 0 := by linarith
  field_simp
  ring

end MO321583

theorem OMA.solution : type_of% @OMA.S_mo_321583.main := by
  intro a q
  refine ⟨fun hq => MO321583.part_gt a q hq, fun h0 h1 => ?_⟩
  obtain ⟨hs, ht⟩ := MO321583.part_lt a q h0 h1
  exact ⟨MO321583.not_summable a q h0 h1, fun N => MO321583.partial_sum a q h0 h1 N, hs, ht⟩
