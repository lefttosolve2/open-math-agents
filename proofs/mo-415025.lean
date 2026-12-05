import OMAStatements.S_mo_415025
import Mathlib
open OMA.S_mo_415025
namespace OMAAux_S_mo_415025

theorem main_aux :
    ∀ (p : ℕ) [Fact p.Prime],
      Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ((n * n.factorial : ℕ) : ℚ_[p]))
          Filter.atTop (nhds (-1)) ∧
        Filter.Tendsto
          (fun N : ℕ => ∑ n ∈ Finset.range N, ((n.factorial * (n ^ 2 + 1) : ℕ) : ℚ_[p]))
          Filter.atTop (nhds 1)  := by
  intro p _
  have hp : p.Prime := Fact.out
  have hdvd : ∀ k : ℕ, p ^ k ∣ (p * k).factorial := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨m, hm⟩ : ∃ m, p * (k + 1) = m + 1 := by
        refine ⟨p * (k + 1) - 1, ?_⟩
        have : 0 < p * (k + 1) := Nat.mul_pos hp.pos (Nat.succ_pos k)
        omega
      have hle : p * k ≤ m := by
        have h1 : p * (k + 1) = p * k + p := by ring
        have h2 := hp.two_le
        omega
      rw [hm, Nat.factorial_succ, ← hm, pow_succ']
      exact mul_dvd_mul (dvd_mul_right p (k + 1)) (ih.trans (Nat.factorial_dvd_factorial hle))
  have hfac : Filter.Tendsto (fun N : ℕ => ((N.factorial : ℕ) : ℚ_[p])) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hinv : ((p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hinv
    refine ⟨p * k, fun N hN => ?_⟩
    rw [dist_zero_right]
    have h1 : ((p ^ k : ℕ) : ℤ) ∣ ((N.factorial : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.2 ((hdvd k).trans (Nat.factorial_dvd_factorial hN))
    have h2 := (Padic.norm_int_le_pow_iff_dvd (p := p) ((N.factorial : ℕ) : ℤ) k).2
      (by exact_mod_cast h1)
    rw [Int.cast_natCast] at h2
    refine lt_of_le_of_lt h2 ?_
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact hk
  have s1 : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n * n.factorial : ℕ) : ℚ_[p])
      = ((N.factorial : ℕ) : ℚ_[p]) + -1 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.factorial_succ]
      push_cast
      ring
  have s2 : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n.factorial * (n ^ 2 + 1) : ℕ) : ℚ_[p])
      = ((N.factorial : ℕ) : ℚ_[p]) * ((N : ℚ_[p]) - 1) + 1 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.factorial_succ]
      push_cast
      ring
  refine ⟨?_, ?_⟩
  · simp only [s1]
    simpa using hfac.add_const (-1 : ℚ_[p])
  · simp only [s2]
    have h0 : Filter.Tendsto (fun N : ℕ => ((N.factorial : ℕ) : ℚ_[p]) * ((N : ℚ_[p]) - 1))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm (fun N => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 hfac)
      rw [norm_mul]
      have : ‖(N : ℚ_[p]) - 1‖ ≤ 1 := by
        have := Padic.norm_int_le_one (p := p) ((N : ℤ) - 1)
        simpa using this
      exact mul_le_of_le_one_right (norm_nonneg _) this
    simpa using h0.add_const (1 : ℚ_[p])
end OMAAux_S_mo_415025

theorem OMA.solution : type_of% @OMA.S_mo_415025.main := by exact @OMAAux_S_mo_415025.main_aux
