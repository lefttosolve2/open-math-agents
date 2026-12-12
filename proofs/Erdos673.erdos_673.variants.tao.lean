import FormalConjectures.ErdosProblems.«673»

/-! Based on the previous count argument on main. Each divisor a of n/m
contributes the ratio at its rank, since the next divisor is at most m*a. -/
open Finset Nat Erdos673

theorem OMA.solution : type_of% @Erdos673.erdos_673.variants.tao := by
  intro n m hn hm d
  have e := count_succ (· ∣ n) n
  rw [count_eq_card_filter_range, filter_dvd_eq_divisors hn.ne', if_pos dvd_rfl] at e
  let c := count (· ∣ n)
  have H {i} (h : i + 1 ≤ c n) := nth_lt_nth' i.lt_add_one fun f => h.trans_lt (count_lt_card f dvd_rfl)
  have F {a} (h : a ∈ (n / m).divisors) : a ∣ n ∧ a < m * a ∧ m * a ∣ n ∧ c a < c n := by
    have x := lt_mul_left (pos_of_mem_divisors h) hm
    have y := mul_dvd_of_dvd_div d (dvd_of_mem_divisors h)
    have z := dvd_of_mul_left_dvd y
    exact ⟨z, x, y, count_strict_mono z (x.trans_le (le_of_dvd hn y))⟩
  rw [G, ← sum_range fun i => (nth _ i / nth _ (i+1) : ℝ), e, div_eq_mul_inv, ← nsmul_eq_mul]
  constructor
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (image_subset_iff.2 fun a h => mem_range.2 (F h).2.2.2) fun _ _ _ => by positivity)
    rw [sum_image fun a h b w => count_injective (F h).1 (F w).1]
    refine card_nsmul_le_sum _ _ _ fun a h => ?_
    have ⟨z, x, y, w⟩ := F h
    rw [le_div_iff₀ (mod_cast (H w).pos), inv_mul_le_iff₀ (mod_cast hm.pos)]
    norm_cast
    grind [nth_count, → le_nth_of_lt_nth_succ]
  · exact (sum_le_card_nsmul _ _ 1 fun i h =>
      div_le_one_of_le₀ (mod_cast (H (mem_range.1 h)).le) (by positivity)).trans (by simp)
