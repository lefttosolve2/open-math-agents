import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib

namespace OMAA6deCarryDigit

theorem aux (p n : ℕ) (hp : 0 < p) :
    ∀ j : ℕ, (∀ r < j, 2 * ((n / p ^ r) % p) < p) → 2 * (n % p ^ j) < p ^ j := by
  intro j
  induction j with
  | zero => intro _; simp [Nat.mod_one]
  | succ j ih =>
    intro h
    have h1 : 2 * (n % p ^ j) < p ^ j := ih (fun r hr => h r (by omega))
    have h2 : 2 * ((n / p ^ j) % p) < p := h j (by omega)
    have e : n % p ^ (j + 1) = n % p ^ j + p ^ j * ((n / p ^ j) % p) := Nat.mod_pow_succ
    have m : p ^ j * (2 * ((n / p ^ j) % p) + 1) ≤ p ^ j * p := Nat.mul_le_mul_left _ h2
    have e2 : p ^ j * (2 * ((n / p ^ j) % p) + 1) = 2 * (p ^ j * ((n / p ^ j) % p)) + p ^ j := by ring
    have e3 : p ^ (j + 1) = p ^ j * p := pow_succ p j
    rw [e, e3]
    omega

theorem main : ∀ p n : ℕ, p.Prime → (∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)) →
    (p ≤ 2 * (n % p) ∨ ∃ r : ℕ, 1 ≤ r ∧ p ≤ 2 * ((n / p ^ r) % p)) := by
  intro p n hp ⟨j, _, hc⟩
  by_contra hne
  push_neg at hne
  obtain ⟨h0, hr⟩ := hne
  have hall : ∀ r < j, 2 * ((n / p ^ r) % p) < p := by
    intro r _
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · simpa using h0
    · exact hr r hr1
  have := aux p n hp.pos j hall
  omega

end OMAA6deCarryDigit

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1.H1 :=
  OMAA6deCarryDigit.main
