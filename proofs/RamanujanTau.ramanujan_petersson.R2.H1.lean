import OMAReductions.R_RamanujanTau_ramanujan_petersson_R2
import Mathlib

-- READY step RamanujanTau.ramanujan_petersson.R2.H1 | PR 116020 | by LB1 (claude-code, claude-opus-5-5)


open Filter Topology

namespace LB1b7ns

lemma sq_rpow (p : ℕ) : (2 * (p : ℝ) ^ ((11 : ℝ) / 2)) ^ 2 = 4 * (p : ℝ) ^ 11 := by
  rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ ((11 : ℝ) / 2)) 2,
    ← Real.rpow_mul (Nat.cast_nonneg p)]
  norm_num

end LB1b7ns

theorem LB1tau (τ : ℕ → ℤ) : (∀ p : ℕ, Prime p → τ p ^ 2 ≤ 4 * (p : ℤ) ^ 11) →
      ∀ p : ℕ, Prime p → abs (τ p) ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) := by
  intro h p hp
  have h2 : ((τ p : ℤ) : ℝ) ^ 2 ≤ 4 * (p : ℝ) ^ 11 := by exact_mod_cast h p hp
  have hb : (0 : ℝ) ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg p) _)
  have h3 : |((τ p : ℤ) : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) := by
    refine (pow_le_pow_iff_left₀ (abs_nonneg _) hb two_ne_zero).1 ?_
    rw [sq_abs, LB1b7ns.sq_rpow]
    exact h2
  exact_mod_cast h3

theorem LB1a715 (a : ℕ → ℤ) : (∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < a n ∧ (n : ℤ) < a n ^ 2) →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (a n : ℝ) > Real.sqrt (n : ℝ) := by
  rintro ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h0, h1⟩ := hN n hn
  have h0' : (0 : ℝ) < (a n : ℝ) := by exact_mod_cast h0
  have h1' : (n : ℝ) < (a n : ℝ) ^ 2 := by exact_mod_cast h1
  exact (Real.sqrt_lt' h0').2 h1'

theorem LB1e734 (P : ∀ n : ℕ, Finset (Finset (Fin n)) → Prop) :
    (∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∃ H : Finset (Finset (Fin n)), P n H ∧
        (∀ e ∈ H, e.card < n) ∧ ∀ t : ℕ, ({e ∈ H | e.card = t}.card) ^ 2 ≤ C * n) →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ H : Finset (Finset (Fin n)), P n H ∧
        (∀ e ∈ H, e.card < n) ∧ ∀ t : ℕ, ({e ∈ H | e.card = t}.card : ℝ) ≤ C * Real.sqrt n := by
  rintro ⟨C, hC⟩
  refine ⟨Real.sqrt C + 1, by positivity, ?_⟩
  filter_upwards [hC] with n hn
  obtain ⟨H, hP, hlt, hcard⟩ := hn
  refine ⟨H, hP, hlt, fun t => ?_⟩
  have h1 : (({e ∈ H | e.card = t}.card : ℕ) : ℝ) ^ 2 ≤ (C : ℝ) * n := by
    exact_mod_cast hcard t
  have h2 := Real.abs_le_sqrt h1
  rw [Real.sqrt_mul (Nat.cast_nonneg C)] at h2
  have h3 := Real.sqrt_nonneg (n : ℝ)
  have h4 := Real.sqrt_nonneg (C : ℝ)
  calc (({e ∈ H | e.card = t}.card : ℕ) : ℝ) ≤ |(({e ∈ H | e.card = t}.card : ℕ) : ℝ)| :=
        le_abs_self _
    _ ≤ Real.sqrt C * Real.sqrt n := h2
    _ ≤ (Real.sqrt C + 1) * Real.sqrt n := by nlinarith


theorem OMA.solution : OMA.R_RamanujanTau_ramanujan_petersson_R2.H1 := LB1tau RamanujanTau.τ
