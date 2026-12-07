import OMAReductions.R_oeis_a387231_R1

/-!
A rise and a fall at values with identical prime divisors certify an initial
interval of the permutation. Its endpoint can be read off from their successors.
The parent reduction of @gabrielmontufar already proves coverage of all evens.
-/
namespace OMA.R_oeis_a387231_R1_H1_R1

open OMA.S_oeis_a387231

/-- A rise and a fall with identical prime factors certify an entire initial interval. -/
def H1 : Prop := ∀ i j, 2 ≤ i → 2 ≤ j → a (i-1) < a i → a j < a (j-1) →
  (∀ p : ℕ, p.Prime → (p ∣ a i ↔ p ∣ a j)) →
  ∀ m, 1 ≤ m → m ≤ min (a (i+1)) (a (j+1)) →
  ∃ n, 1 ≤ n ∧ n ≤ max i j + 1 ∧ a n = m

/-- The endpoints of these finite certificates are unbounded. -/
def H2 : Prop := ∀ B, ∃ i j, 2 ≤ i ∧ 2 ≤ j ∧ a (i-1) < a i ∧ a j < a (j-1) ∧
  (∀ p : ℕ, p.Prime → (p ∣ a i ↔ p ∣ a j)) ∧ B ≤ min (a (i+1)) (a (j+1))

theorem main : H1 → H2 → OMA.R_oeis_a387231_R1.H1 := by
  intro certify unbounded m hm _
  obtain ⟨i,j,hi,hj,up,down,support,hle⟩ := unbounded (m^2)
  obtain ⟨n,hn,_,he⟩ := certify i j hi hj up down support (m^2) (Nat.one_le_pow 2 m hm) hle
  exact ⟨n,hn,he⟩

end OMA.R_oeis_a387231_R1_H1_R1
