import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R1_H2_R1

open scoped BigOperators

-- Bound the number of odd prime components other than five.
def H1 : Prop :=
  ∃ K : ℕ, ∀ (S : Finset ℕ) (e : ℕ → ℕ) (a b : ℕ),
    50 ≤ a → a % 4 = 2 → 0 < b → Even b →
    (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ 0 < e p ∧ p ^ e p % 3 = 1) →
    (1 + 2 ^ a) * (1 + 5 ^ b) * (∏ p ∈ S, (1 + p ^ e p)) =
      2 * 2 ^ a * 5 ^ b * (∏ p ∈ S, p ^ e p) → S.card ≤ K

-- Products of at most K plus one factors of the form (1 + x) / x
-- have a uniform gap below two whenever they are strictly below two.
def H2 : Prop :=
  ∀ K : ℕ, ∃ C : ℕ, ∀ (S : Finset ℕ) (x : ℕ → ℕ) (y : ℕ), S.card ≤ K →
    let U := (1 + y) * ∏ p ∈ S, (1 + x p)
    let V := y * ∏ p ∈ S, x p
    U < 2 * V → U ≤ C * (2 * V - U)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R1.H2 := by
  rintro ⟨K, hK⟩ hgap
  obtain ⟨C, hC⟩ := hgap K
  refine ⟨C, ?_⟩
  intro S e a b ha hm hb he hp hid
  have hc := hK S e a b ha hm hb he hp hid
  let U := (1 + 5 ^ b) * ∏ p ∈ S, (1 + p ^ e p)
  let V := 5 ^ b * ∏ p ∈ S, p ^ e p
  have hu : 0 < U := by dsimp [U]; positivity
  have h : (1 + 2 ^ a) * U = 2 ^ a * (2 * V) := by
    dsimp [U, V]
    linear_combination hid
  have hlt : U < 2 * V := by
    by_contra! hn
    have := Nat.mul_le_mul_left (2 ^ a) hn
    nlinarith
  have hsub : 2 * V - U + U = 2 * V := Nat.sub_add_cancel hlt.le
  have hid' : 2 ^ a * (2 * V - U) = U := by
    rw [← hsub] at h
    nlinarith only [h]
  have hg : U ≤ C * (2 * V - U) := hC S (fun p => p ^ e p) (5 ^ b) hc hlt
  have hh := hid'.le.trans hg
  have hpow : 2 ^ a ≤ C := by
    by_contra! hn
    have := Nat.mul_lt_mul_of_pos_right hn (Nat.sub_pos_of_lt hlt)
    omega
  exact (Nat.lt_two_pow_self (n := a)).le.trans hpow

end OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R1_H2_R1
