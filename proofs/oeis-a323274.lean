import OMAStatements.S_oeis_a323274

-- Problem: A323274: a(n) = ceiling(1/(e - 1/0! - 1/1! - 1/2! - ... - 1/n!)).
-- Upstream: formal-conjectures statements/oeis-a323274.lean:0 (declaration OMA.S_oeis_a323274.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Disproof at n = 4. The remainders e - Sum_{k<=4} 1/k! = e - 65/24 and
e - Sum_{k<=5} 1/k! = e - 163/60 are positive (e > 2.7182818283) and the second is smaller, so
0 < a(4) <= a(5) and b(4) = a(4)/a(5) <= 1 < 5. -/

namespace A323274Aux

open OMA.S_oeis_a323274

theorem s5 : ∑ k ∈ Finset.range 5, 1 / ((k.factorial : ℕ) : ℝ) = 65 / 24 := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem s6 : ∑ k ∈ Finset.range 6, 1 / ((k.factorial : ℕ) : ℝ) = 163 / 60 := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem a4_le_a5 : a 4 ≤ a 5 := by
  have he := Real.exp_one_gt_d9
  unfold a
  apply Int.ceil_mono
  rw [show (4 : ℕ) + 1 = 5 from rfl, show (5 : ℕ) + 1 = 6 from rfl, s5, s6]
  apply one_div_le_one_div_of_le
  · norm_num at he ⊢
    linarith
  · linarith

theorem a5_pos : 0 < a 5 := by
  have he := Real.exp_one_gt_d9
  unfold a
  rw [show (5 : ℕ) + 1 = 6 from rfl, s6, Int.ceil_pos]
  apply one_div_pos.mpr
  norm_num at he ⊢
  linarith

theorem b4_le : b 4 ≤ 1 := by
  show (a 4 : ℝ) / (a 5 : ℝ) ≤ 1
  have h1 : (0 : ℝ) < (a 5 : ℝ) := by exact_mod_cast a5_pos
  rw [div_le_one h1]
  exact_mod_cast a4_le_a5

end A323274Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a323274.main) := by
  intro h
  have h4 := (h 4 (by norm_num)).1.1
  have hb := A323274Aux.b4_le
  push_cast at h4
  linarith
