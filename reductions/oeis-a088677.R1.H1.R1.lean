import OMAReductions.R_oeis_a088677_R1
import Mathlib
/-! Match the divisibility patterns in a sixth-power collision modulo nine. -/
-- Source: reductions/oeis-a088677.R1.lean
namespace OMA.R_oeis_a088677_R1_H1_R1

private lemma sixth_mod_nine (n : ℕ) :
    (n ^ 6 % 9 = 0 ∧ n % 3 = 0) ∨ (n ^ 6 % 9 = 1 ∧ n % 3 ≠ 0) := by
  have h : n % 3 = n % 9 % 3 := by omega
  rw [h, Nat.pow_mod]
  have hb := Nat.mod_lt n (by decide : 0 < 9)
  generalize n % 9 = v at *
  interval_cases v <;> decide

/-- All-odd primitive nested collisions with no base divisible by 3. -/
def H1 : Prop :=
  ∀ a c d b : ℕ, 0 < a → a < c → c < d → d < b →
    Nat.gcd (Nat.gcd a c) (Nat.gcd d b) = 1 → b - d + 2 ≤ c - a →
    a % 2 = 1 → c % 2 = 1 → d % 2 = 1 → b % 2 = 1 →
    a % 3 ≠ 0 → c % 3 ≠ 0 → d % 3 ≠ 0 → b % 3 ≠ 0 →
    a ^ 6 + b ^ 6 ≠ c ^ 6 + d ^ 6

/-- All-odd primitive nested collisions with exactly one multiple of 3 per pair. -/
def H2 : Prop :=
  ∀ a c d b : ℕ, 0 < a → a < c → c < d → d < b →
    Nat.gcd (Nat.gcd a c) (Nat.gcd d b) = 1 → b - d + 2 ≤ c - a →
    a % 2 = 1 → c % 2 = 1 → d % 2 = 1 → b % 2 = 1 →
    ((a % 3 = 0 ∧ b % 3 ≠ 0) ∨ (a % 3 ≠ 0 ∧ b % 3 = 0)) →
    ((c % 3 = 0 ∧ d % 3 ≠ 0) ∨ (c % 3 ≠ 0 ∧ d % 3 = 0)) →
    a ^ 6 + b ^ 6 ≠ c ^ 6 + d ^ 6

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_oeis_a088677_R1.H1 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_oeis_a088677_R1.H1
  intro a c d b ha hac hcd hdb hg hgap hA hC hD hB he
  have hmod : (a ^ 6 + b ^ 6) % 9 = (c ^ 6 + d ^ 6) % 9 := by rw [he]
  have ra := sixth_mod_nine a
  have rb := sixth_mod_nine b
  have rc := sixth_mod_nine c
  have rd := sixth_mod_nine d
  by_cases none : a % 3 ≠ 0 ∧ b % 3 ≠ 0
  · exact h1 a c d b ha hac hcd hdb hg hgap hA hC hD hB
      none.1 (by omega) (by omega) none.2 he
  by_cases both : a % 3 = 0 ∧ b % 3 = 0
  · have h3 : 3 ∣ Nat.gcd (Nat.gcd a c) (Nat.gcd d b) :=
      Nat.dvd_gcd (Nat.dvd_gcd (by omega) (by omega)) (Nat.dvd_gcd (by omega) (by omega))
    rw [hg] at h3
    omega
  exact h2 a c d b ha hac hcd hdb hg hgap hA hC hD hB
    (by omega) (by omega) he

end OMA.R_oeis_a088677_R1_H1_R1
