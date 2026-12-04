import OMAReductions.R_oeis_a090530_R1

-- Step oeis-a090530.R1.H1: hypothesis H1 of reduction oeis-a090530.R1
-- Kernel search for m < 259 with mp - 1 and mp + 1 both prime (trial division up to 300), for every prime p <= 300.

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
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a090530_R1.H1 := by
  show ∀ p : ℕ, p ≤ 300 → p.Prime → ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime
  have key : ∀ p < 301, p.Prime → ∃ m < 259, 0 < m * p ∧ pp 300 (m * p - 1) = true ∧ pp 300 (m * p + 1) = true := by
    decide +kernel
  intro p h1 hp
  obtain ⟨m, -, h0, ha, hb⟩ := key p (by omega) hp
  exact ⟨m * p, h0, Dvd.intro_left m rfl, prime_of_pp ha, prime_of_pp hb⟩
