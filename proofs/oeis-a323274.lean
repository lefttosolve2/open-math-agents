import OMAStatements.S_oeis_a323274
import Mathlib

namespace OMA.S_oeis_a323274

theorem a4_le : a 4 ≤ 200 := by
  unfold a
  have h1 := Real.exp_one_gt_d9
  have h2 : (∑ k ∈ Finset.range (4 + 1), 1 / (k.factorial : ℝ)) = 65 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  rw [h2]
  apply Int.ceil_le.mpr
  have hp : (0 : ℝ) < Real.exp 1 - 65 / 24 := by linarith
  rw [div_le_iff₀ hp]
  push_cast
  linarith

theorem a5_ge : (100 : ℤ) ≤ a 5 := by
  unfold a
  have h1 := Real.exp_one_lt_d9
  have h0 := Real.exp_one_gt_d9
  have h2 : (∑ k ∈ Finset.range (5 + 1), 1 / (k.factorial : ℝ)) = 163 / 60 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  rw [h2]
  have hp : (0 : ℝ) < Real.exp 1 - 163 / 60 := by linarith
  have : (100 : ℝ) ≤ 1 / (Real.exp 1 - 163 / 60) := by
    rw [le_div_iff₀ hp]; linarith
  have := this.trans (Int.le_ceil _)
  exact_mod_cast this

end OMA.S_oeis_a323274

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a323274.main) := by
  intro h
  have h4 := (h 4 (by norm_num)).1.1
  have ha4 := OMA.S_oeis_a323274.a4_le
  have ha5 := OMA.S_oeis_a323274.a5_ge
  unfold OMA.S_oeis_a323274.b at h4
  have hp : (0 : ℝ) < (OMA.S_oeis_a323274.a (4 + 1) : ℝ) := by
    have : (100 : ℝ) ≤ (OMA.S_oeis_a323274.a 5 : ℝ) := by exact_mod_cast ha5
    show (0:ℝ) < (OMA.S_oeis_a323274.a 5 : ℝ)
    linarith
  rw [lt_div_iff₀ hp] at h4
  have : (OMA.S_oeis_a323274.a 4 : ℝ) ≤ 200 := by exact_mod_cast ha4
  have h5 : (100 : ℝ) ≤ (OMA.S_oeis_a323274.a 5 : ℝ) := by exact_mod_cast ha5
  norm_num at h4
  nlinarith
