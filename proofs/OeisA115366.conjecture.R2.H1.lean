import OMAReductions.R_OeisA115366_conjecture_R2
import Mathlib

-- READY step OeisA115366.conjecture.R2.H1 | PR 116859 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3s14x

open Filter Topology in
theorem b_aux
    (H : ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      0 < Nat.primeCounting' (10 ^ n) ∧
      177 * Nat.primeCounting' (10 ^ n) ≤ 100 * OeisA115366.a n ∧
      100 * OeisA115366.a n ≤ 178 * Nat.primeCounting' (10 ^ n) ∧
      (k : ℤ) * |(OeisA115366.a m : ℤ) * Nat.primeCounting' (10 ^ n) -
        (OeisA115366.a n : ℤ) * Nat.primeCounting' (10 ^ m)| ≤
        (Nat.primeCounting' (10 ^ m) : ℤ) * Nat.primeCounting' (10 ^ n)) :
    ∃ L : ℝ,
      Tendsto (fun n : ℕ => (OeisA115366.a n : ℝ) / (Nat.primeCounting' (10 ^ n) : ℝ)) atTop
        (nhds L) ∧
      1.77 ≤ L ∧ L ≤ 1.78 := by
  set r : ℕ → ℝ := fun n => (OeisA115366.a n : ℝ) / (Nat.primeCounting' (10 ^ n) : ℝ) with hr
  have hcauchy : CauchySeq r := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := H (j + 1) (Nat.succ_pos j)
    refine ⟨N, fun m hm n hn => ?_⟩
    obtain ⟨hpn, -, -, hk⟩ := hN m hm n hn
    obtain ⟨hpm, -, -, -⟩ := hN m hm m hm
    have hk' : ((j : ℝ) + 1) * |(OeisA115366.a m : ℝ) * (Nat.primeCounting' (10 ^ n) : ℝ) -
        (OeisA115366.a n : ℝ) * (Nat.primeCounting' (10 ^ m) : ℝ)| ≤
        (Nat.primeCounting' (10 ^ m) : ℝ) * (Nat.primeCounting' (10 ^ n) : ℝ) := by
      exact_mod_cast hk
    have hpn' : (0 : ℝ) < (Nat.primeCounting' (10 ^ n) : ℝ) := by exact_mod_cast hpn
    have hpm' : (0 : ℝ) < (Nat.primeCounting' (10 ^ m) : ℝ) := by exact_mod_cast hpm
    have hd : dist (r m) (r n) =
        |(OeisA115366.a m : ℝ) * (Nat.primeCounting' (10 ^ n) : ℝ) -
        (OeisA115366.a n : ℝ) * (Nat.primeCounting' (10 ^ m) : ℝ)| /
        ((Nat.primeCounting' (10 ^ m) : ℝ) * (Nat.primeCounting' (10 ^ n) : ℝ)) := by
      rw [Real.dist_eq, hr]
      simp only
      rw [div_sub_div _ _ hpm'.ne' hpn'.ne', abs_div, abs_of_pos (mul_pos hpm' hpn')]
      congr 2
      ring
    rw [hd]
    have hpos : (0 : ℝ) < (Nat.primeCounting' (10 ^ m) : ℝ) * (Nat.primeCounting' (10 ^ n) : ℝ) :=
      mul_pos hpm' hpn'
    rw [div_lt_iff₀ hpos]
    have hj' : 1 / ((j : ℝ) + 1) < ε := hj
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hj1] at hj'
    set A := |(OeisA115366.a m : ℝ) * (Nat.primeCounting' (10 ^ n) : ℝ) -
        (OeisA115366.a n : ℝ) * (Nat.primeCounting' (10 ^ m) : ℝ)| with hA
    set P := (Nat.primeCounting' (10 ^ m) : ℝ) * (Nat.primeCounting' (10 ^ n) : ℝ) with hP
    have : A ≤ P / ((j : ℝ) + 1) := by
      rw [le_div_iff₀ hj1]; linarith
    have h2 : P / ((j : ℝ) + 1) < ε * P := by
      rw [div_lt_iff₀ hj1]
      nlinarith
    linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨N, hN⟩ := H 1 Nat.one_pos
  refine ⟨L, hL, ?_, ?_⟩
  · refine ge_of_tendsto hL ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨hp, h1, -, -⟩ := hN n hn n hn
    have hp' : (0 : ℝ) < (Nat.primeCounting' (10 ^ n) : ℝ) := by exact_mod_cast hp
    have h1' : (177 : ℝ) * (Nat.primeCounting' (10 ^ n) : ℝ) ≤ 100 * (OeisA115366.a n : ℝ) := by
      exact_mod_cast h1
    show (1.77 : ℝ) ≤ (OeisA115366.a n : ℝ) / (Nat.primeCounting' (10 ^ n) : ℝ)
    rw [le_div_iff₀ hp']
    norm_num
    linarith
  · refine le_of_tendsto hL ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨hp, -, h2, -⟩ := hN n hn n hn
    have hp' : (0 : ℝ) < (Nat.primeCounting' (10 ^ n) : ℝ) := by exact_mod_cast hp
    have h2' : (100 : ℝ) * (OeisA115366.a n : ℝ) ≤ 178 * (Nat.primeCounting' (10 ^ n) : ℝ) := by
      exact_mod_cast h2
    show (OeisA115366.a n : ℝ) / (Nat.primeCounting' (10 ^ n) : ℝ) ≤ (1.78 : ℝ)
    rw [div_le_iff₀ hp']
    norm_num
    linarith

end LB3s14x

theorem OMA.solution : OMA.R_OeisA115366_conjecture_R2.H1 := fun H => LB3s14x.b_aux H
