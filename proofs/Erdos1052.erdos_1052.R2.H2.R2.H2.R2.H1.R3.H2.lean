import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R2.H1.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R2.H1.R3
-- Credit: @KevinBigham
-- H2 := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →     ∀ a : ℕ, ∀ S : Finset ℕ,       let b := 2 ^ a * c       let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)       5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →       (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →       let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x       let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y       ∀ t ∈ S, t ∣ 2 ^ a + 1 → ∀ q ∈ S, Relation.ReflTransGen sole t q →         3 ≤ q ∧ q ≤ t ∧ t ≤ 2 ^ a + 1

-- A sole step x -> y has y in S with y dividing 1 + x. Members of S are odd primes,
-- so y = 1 + x is impossible and y <= x: sole-chains only decrease.
-- With thanks to the author of the parent reduction for the edge / sole setup.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3.H2 := by
  intro c _ _ a S b u _ _ hsub hS edge sole t ht htd q hq hchain
  have hodd : ∀ x ∈ S, 3 ≤ x ∧ x % 2 = 1 := by
    intro x hx
    have h3 := (Finset.mem_Icc.mp (hsub hx)).1
    rcases (hS x hx).1.eq_two_or_odd with h | h
    · omega
    · exact ⟨h3, h⟩
  have key : q ∈ S ∧ q ≤ t := by
    clear hq
    induction hchain with
    | refl => exact ⟨ht, le_refl _⟩
    | tail _ hstep ih =>
      obtain ⟨⟨hyS, hdvd⟩, _⟩ := hstep
      have hx := hodd _ ih.1
      have hy := hodd _ hyS
      have hle := Nat.le_of_dvd (by omega) hdvd
      have hxt := ih.2
      exact ⟨hyS, by omega⟩
  refine ⟨(hodd q key.1).1, key.2, ?_⟩
  exact Nat.le_of_dvd (by positivity) htd
