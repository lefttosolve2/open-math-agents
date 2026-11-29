import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∀ (m : ℕ) (S : Finset ℕ), 10 ≤ m → m % 2 = 1 →
    (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
    (2 ^ m + 1) * (∏ p ∈ S, (p + 1)) ∣ 2 ^ (m + 1) * (∏ p ∈ S, p) →
    100 * (∏ p ∈ S, (p + 1)) ≤ 199 * (∏ p ∈ S, p)

def H2 : Prop :=
  ∀ (m : ℕ) (S : Finset ℕ), 10 ≤ m → m % 4 = 0 →
    (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
    (2 ^ m + 1) * (∏ p ∈ S, (p + 1)) ∣ 2 ^ (m + 1) * (∏ p ∈ S, p) →
    100 * (∏ p ∈ S, (p + 1)) ≤ 199 * (∏ p ∈ S, p)

def H3 : Prop :=
  ∀ (m : ℕ) (S : Finset ℕ), 10 ≤ m → m % 4 = 2 → (7 ∉ S ∨ 13 ∉ S) →
    (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
    (2 ^ m + 1) * (∏ p ∈ S, (p + 1)) ∣ 2 ^ (m + 1) * (∏ p ∈ S, p) →
    100 * (∏ p ∈ S, (p + 1)) ≤ 199 * (∏ p ∈ S, p)

def H4 : Prop :=
  ∀ (m : ℕ) (S : Finset ℕ), 10 ≤ m → m % 4 = 2 → 7 ∈ S → 13 ∈ S → 103 ∉ S →
    (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
    (2 ^ m + 1) * (∏ p ∈ S, (p + 1)) ∣ 2 ^ (m + 1) * (∏ p ∈ S, p) →
    100 * (∏ p ∈ S, (p + 1)) ≤ 199 * (∏ p ∈ S, p)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R1_H1_R1.H3 := by
  intro oddBound fourBound shortBound lastBound m S hm hs he
  have hd := dvd_of_eq he
  let P := ∏ p ∈ S, (p + 1)
  let Q := ∏ p ∈ S, p
  have hQ : 0 < Q := Finset.prod_pos fun p hp => (hs p hp).1.pos
  have ha : (1024 : ℕ) ≤ 2 ^ m := by
    calc
      (1024 : ℕ) = 2 ^ 10 := by decide
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have eqn : (2 ^ m + 1) * P = (2 ^ m * 2) * Q := by
    simpa only [pow_succ] using he
  have impossible (h : 100 * P ≤ 199 * Q) : False := by
    have h₁ := Nat.mul_le_mul_left (2 ^ m + 1) h
    have h₂ := Nat.mul_lt_mul_of_pos_right (show 199 * (2 ^ m + 1) < 200 * 2 ^ m by omega) hQ
    nlinarith only [h₁, h₂, eqn]
  have even : m % 2 ≠ 1 := fun h => impossible (oddBound m S hm h hs hd)
  have four : m % 4 ≠ 0 := fun h => impossible (fourBound m S hm h hs hd)
  have hr : m % 4 = 2 := by omega
  have both : ¬ (7 ∉ S ∨ 13 ∉ S) := fun h => impossible (shortBound m S hm hr h hs hd)
  have h7 : 7 ∈ S := by by_contra h; exact both (Or.inl h)
  have h13 : 13 ∈ S := by by_contra h; exact both (Or.inr h)
  refine ⟨hr, h7, h13, ?_⟩
  by_contra h
  exact impossible (lastBound m S hm hr h7 h13 h hs hd)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R1_H1_R1_H3_R1
