import OMAReductions.R_RiemannHypothesis_robin_criterion_R1_H1_R2
import Mathlib

/-!
Step `RiemannHypothesis.robin_criterion.R1.H1.R2.H1`: hypothesis of reduction `RiemannHypothesis.robin_criterion.R1.H1.R2`.

  ∀ n, n ≠ 0 → n ≤ 5040 → (σ 1 n * 55440) ^ 28 * 55440 < (σ 1 55440 * n) ^ 28 * n

A finite check. `σ 1 n` is computed by pairing each divisor `d ≤ √n` with `n / d`
(`sd_eq` proves this equals the divisor sum), and the 5040 cases are checked by the kernel.
-/

namespace OMA.P_RiemannHypothesis_robin_criterion_R1_H1_R2_H1

open scoped ArithmeticFunction.sigma

/-- Divisor sum by pairing `d ≤ √n` with `n / d`. -/
def sd (n : ℕ) : ℕ := ∑ d ∈ Finset.range (Nat.sqrt n + 1),
  if d ≠ 0 ∧ n % d = 0 then (if d * d = n then d else d + n / d) else 0

theorem sd_eq (n : ℕ) (hn : n ≠ 0) : sd n = σ 1 n := by
  classical
  rw [ArithmeticFunction.sigma_one_apply]
  set D := n.divisors
  -- large divisors correspond to small ones via d ↦ n / d
  have hlarge : ∑ d ∈ D.filter (fun d => ¬ d * d ≤ n), d =
      ∑ d ∈ D.filter (fun d => d * d < n), n / d := by
    refine Finset.sum_nbij' (fun d => n / d) (fun d => n / d) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, D, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨hdn, -⟩, hlt⟩ := hd
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn)
      have hq : n / d * d = n := Nat.div_mul_cancel hdn
      have hqpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn) hdpos
      have hqd : n / d < d := (Nat.div_lt_iff_lt_mul hdpos).2 (by push Not at hlt; exact hlt)
      refine ⟨⟨Nat.div_dvd_of_dvd hdn, hn⟩, ?_⟩
      calc n / d * (n / d) < n / d * d := Nat.mul_lt_mul_of_pos_left hqd hqpos
        _ = n := hq
    · intro d hd
      simp only [Finset.mem_filter, D, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨hdn, -⟩, hlt⟩ := hd
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn)
      have hq : n / d * d = n := Nat.div_mul_cancel hdn
      have hdq : d < n / d := by
        by_contra h; push Not at h
        have : n ≤ d * d := by
          calc n = n / d * d := hq.symm
            _ ≤ d * d := Nat.mul_le_mul_right d h
        omega
      refine ⟨⟨Nat.div_dvd_of_dvd hdn, hn⟩, ?_⟩
      push Not
      calc n = d * (n / d) := by rw [mul_comm, hq]
        _ < n / d * (n / d) := Nat.mul_lt_mul_of_pos_right hdq (by omega)
    · intro d hd
      simp only [Finset.mem_filter, D, Nat.mem_divisors] at hd
      exact Nat.div_div_self hd.1.1 hn
    · intro d hd
      simp only [Finset.mem_filter, D, Nat.mem_divisors] at hd
      exact Nat.div_div_self hd.1.1 hn
    · intro d hd
      simp only [Finset.mem_filter, D, Nat.mem_divisors] at hd
      exact (Nat.div_div_self hd.1.1 hn).symm
  -- the small divisors are exactly the terms of `sd`
  have hsmall : (Finset.range (Nat.sqrt n + 1)).filter (fun d => d ≠ 0 ∧ n % d = 0) =
      D.filter (fun d => d * d ≤ n) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, D, Nat.mem_divisors, Nat.lt_succ_iff,
      Nat.le_sqrt]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨⟨Nat.dvd_of_mod_eq_zero h3, hn⟩, h1⟩
    · rintro ⟨⟨h1, -⟩, h2⟩
      refine ⟨h2, ?_, Nat.mod_eq_zero_of_dvd h1⟩
      rintro rfl; simp at h1; exact hn h1
  have hsplit : ∀ d, (if d * d = n then d else d + n / d) = d + (if ¬ d * d = n then n / d else 0) := by
    intro d; split_ifs <;> simp
  rw [sd, ← Finset.sum_filter, hsmall, ← Finset.sum_filter_add_sum_filter_not D (fun d => d * d ≤ n),
    hlarge]
  simp only [hsplit, Finset.sum_add_distrib, add_right_inj]
  rw [← Finset.sum_filter, Finset.filter_filter]
  congr 1
  ext d
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, lt_of_le_of_ne h2 h3⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2.le, h2.ne⟩

set_option maxRecDepth 100000 in
theorem check : ∀ n < 5041, n ≠ 0 → (sd n * 55440) ^ 28 * 55440 < (sd 55440 * n) ^ 28 * n := by
  decide +kernel

end OMA.P_RiemannHypothesis_robin_criterion_R1_H1_R2_H1

open OMA.P_RiemannHypothesis_robin_criterion_R1_H1_R2_H1 in
theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R2.H1 := by
  unfold OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R2.H1
  intro n hn h
  have key := check n (by omega) hn
  rwa [sd_eq n hn, sd_eq 55440 (by norm_num)] at key
