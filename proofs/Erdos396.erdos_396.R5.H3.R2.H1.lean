import OMAReductions.R_Erdos396_erdos_396_R5_H3_R2
import Mathlib

/-!
For a finite set of primes the digit sieve loss is eventually negligible: the ratio of the half
digit count to the prime is at most three quarters, so a long enough digit window makes the main
term small, and the remaining square root and constant terms are small once T is large.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R2.H1 := by
  intro P M D hP
  obtain ⟨r, hr⟩ : ∃ r : ℕ, 4 * D * P.card * 3 ^ r ≤ 4 ^ r := by
    obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one
      (show (0 : ℝ) < 1 / (4 * D * P.card + 1) by positivity) (show (3 / 4 : ℝ) < 1 by norm_num)
    refine ⟨r, ?_⟩
    rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hr
    have h3 : (0 : ℝ) < 3 ^ r := by positivity
    have : (4 * D * P.card * 3 ^ r : ℝ) ≤ 4 ^ r := by nlinarith
    exact_mod_cast this
  refine ⟨r, max (64 * D ^ 2 * M) (8 * D * (1 + ∑ p ∈ P, ((p + 1) / 2) ^ r)), fun T hT => ?_⟩
  have h1 : 64 * D ^ 2 * M ≤ T := le_trans (le_max_left _ _) hT
  have h2 : 8 * D * (1 + ∑ p ∈ P, ((p + 1) / 2) ^ r) ≤ T := le_trans (le_max_right _ _) hT
  have hs : 8 * D * Nat.sqrt (M * T) ≤ T := by
    apply (Nat.pow_le_pow_iff_left (n := 2) (by norm_num)).mp
    calc (8 * D * Nat.sqrt (M * T)) ^ 2 = 64 * D ^ 2 * (Nat.sqrt (M * T)) ^ 2 := by ring
      _ ≤ 64 * D ^ 2 * (M * T) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
      _ = (64 * D ^ 2 * M) * T := by ring
      _ ≤ T * T := Nat.mul_le_mul_right _ h1
      _ = T ^ 2 := by ring
  have h3 : 4 * D * ∑ p ∈ P, T / p ^ (r + 1) * ((p + 1) / 2) ^ r ≤ T := by
    have each : ∀ p ∈ P, 4 ^ r * (T / p ^ (r + 1) * ((p + 1) / 2) ^ r) ≤ 3 ^ r * T := by
      intro p hp
      have hp2 := (hP p hp).two_le
      have hh : 4 * ((p + 1) / 2) ≤ 3 * p := by omega
      have hq : T / p ^ (r + 1) * p ^ r ≤ T :=
        le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ r)))
          (Nat.div_mul_le_self _ _)
      calc 4 ^ r * (T / p ^ (r + 1) * ((p + 1) / 2) ^ r)
          = (4 * ((p + 1) / 2)) ^ r * (T / p ^ (r + 1)) := by
            rw [mul_pow]
            ring
        _ ≤ (3 * p) ^ r * (T / p ^ (r + 1)) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh r)
        _ = 3 ^ r * (T / p ^ (r + 1) * p ^ r) := by
            rw [mul_pow]
            ring
        _ ≤ 3 ^ r * T := Nat.mul_le_mul_left _ hq
    have hsum : 4 ^ r * ∑ p ∈ P, T / p ^ (r + 1) * ((p + 1) / 2) ^ r ≤ P.card * (3 ^ r * T) := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_card_nsmul P _ _ each) ?_
      rw [smul_eq_mul]
    have hfin : 4 ^ r * (4 * D * ∑ p ∈ P, T / p ^ (r + 1) * ((p + 1) / 2) ^ r) ≤ 4 ^ r * T := by
      calc 4 ^ r * (4 * D * ∑ p ∈ P, T / p ^ (r + 1) * ((p + 1) / 2) ^ r)
          = 4 * D * (4 ^ r * ∑ p ∈ P, T / p ^ (r + 1) * ((p + 1) / 2) ^ r) := by ring
        _ ≤ 4 * D * (P.card * (3 ^ r * T)) := Nat.mul_le_mul_left _ hsum
        _ = (4 * D * P.card * 3 ^ r) * T := by ring
        _ ≤ 4 ^ r * T := Nat.mul_le_mul_right _ hr
    exact Nat.le_of_mul_le_mul_left hfin (pow_pos (by norm_num) r)
  have split : ∑ p ∈ P, (T / p ^ (r + 1) + 1) * ((p + 1) / 2) ^ r
      = (∑ p ∈ P, T / p ^ (r + 1) * ((p + 1) / 2) ^ r) + ∑ p ∈ P, ((p + 1) / 2) ^ r := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  rw [split]
  generalize (∑ p ∈ P, T / p ^ (r + 1) * ((p + 1) / 2) ^ r) = S at h3 ⊢
  generalize (∑ p ∈ P, ((p + 1) / 2) ^ r) = K at h2 ⊢
  generalize Nat.sqrt (M * T) = q at hs ⊢
  nlinarith
