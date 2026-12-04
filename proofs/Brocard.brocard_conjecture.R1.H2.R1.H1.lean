import OMAReductions.R_Brocard_brocard_conjecture_R1_H2_R1

-- Step Brocard.brocard_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction Brocard.brocard_conjecture.R1.H2.R1
-- Kernel search for a prime in (x(x+1), (x+1)^2) for 2 <= x < 256, trial division up to 260.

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
lemma chunks (P : ℕ → Prop) (N C K : ℕ) (hN : N ≤ K * C)
    (h : ∀ j < K, ∀ i < C, j * C + i < N → P (j * C + i)) : ∀ n < N, P n := by
  intro n hn
  have hC : 0 < C := by
    rcases Nat.eq_zero_or_pos C with h0 | h0
    · subst h0; omega
    · exact h0
  have h1 : n / C < K := by rw [Nat.div_lt_iff_lt_mul hC]; omega
  have := h (n / C) h1 (n % C) (Nat.mod_lt _ hC) (by rw [Nat.div_add_mod']; exact hn)
  rwa [Nat.div_add_mod'] at this
end OMAHelp_a2pr

open OMAHelp_a2pr in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_R1_H2_R1.H1 := by
  show ∀ x : ℕ, 2 ≤ x → x < 256 → ∃ p : ℕ, p.Prime ∧ x * (x + 1) < p ∧ p < (x + 1) ^ 2
  have key : ∀ x < 256, 2 ≤ x → ∃ i < x, pp 260 (x * (x + 1) + 1 + i) = true := by
    decide +kernel
  intro x h1 h2
  obtain ⟨i, hi, h⟩ := key x h2 h1
  refine ⟨_, prime_of_pp h, by omega, ?_⟩
  have : (x + 1) ^ 2 = x * (x + 1) + x + 1 := by ring
  omega
