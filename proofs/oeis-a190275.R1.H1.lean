import OMAReductions.R_oeis_a190275_R1

-- Step oeis-a190275.R1.H1: hypothesis H1 of reduction oeis-a190275.R1
-- Kernel search for q < 24 with r = pq - q - 1 prime (trial division up to 100), for every odd prime p <= 400.

namespace OMAHelp_a2pr
def pc (B n : ℕ) : Bool := decide (2 ≤ n ∧ ∀ m < B, 2 ≤ m → m < n → n % m ≠ 0)
lemma pc_of_prime {B n : ℕ} (h : n.Prime) : pc B n = true := by
  simp only [pc, decide_eq_true_eq]
  refine ⟨h.two_le, fun m _ hm2 hmn hmod => ?_⟩
  rcases h.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hmod) with h' | h' <;> omega
lemma prime_of_pc {B n : ℕ} (hB : n < B * B) (h : pc B n = true) : n.Prime := by
  simp only [pc, decide_eq_true_eq] at h
  obtain ⟨h2, hm⟩ := h
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  have hlt := (Nat.not_prime_iff_minFac_lt h2).mp hp
  have hpr := Nat.minFac_prime (show n ≠ 1 by omega)
  have h2' := hpr.two_le
  have hB' : n.minFac < B := by
    by_contra hc
    push Not at hc
    have : B * B ≤ n.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul hc hc
    omega
  exact hm _ hB' h2' hlt (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
def pp (B n : ℕ) : Bool := decide (n < B * B) && pc B n
lemma prime_of_pp {B n : ℕ} (h : pp B n = true) : n.Prime := by
  simp only [pp, Bool.and_eq_true, decide_eq_true_eq] at h
  exact prime_of_pc h.1 h.2
end OMAHelp_a2pr

open OMAHelp_a2pr in
theorem OMA.solution : OMA.R_oeis_a190275_R1.H1 := by
  show ∀ p : ℕ, p ≤ 400 → p.Prime → 2 < p → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ p * q = q + r + 1
  have key : ∀ p < 401, p.Prime → 2 < p → ∃ q < 24, q.Prime ∧ pp 100 (p * q - q - 1) = true ∧
      q < p * q - q - 1 ∧ q + 1 ≤ p * q := by
    decide +kernel
  intro p h1 hp h2
  obtain ⟨q, -, hq, hr, hlt, hle⟩ := key p (by omega) hp h2
  exact ⟨q, p * q - q - 1, hq, prime_of_pp hr, hlt, by omega⟩
