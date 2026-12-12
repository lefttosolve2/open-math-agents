import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R1
import Mathlib

/-!
# Controlling the split valuation by support and residue bounds

Only a congruence class of primes can give a large contribution.
Repeated prime powers reduce to the same class via the square of
their base, and the size of the repeated support is already bounded.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R1_H3_R1

/-- Bound the number of odd primes outside the repeated support. -/
def H1 : Prop :=
  ∀ K M z : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → z ∈ S →
    (∃ p₀ ∈ S, p₀.Prime ∧ 3 ≤ p₀ ∧ p₀ ≤ M ∧ ∀ r ∈ S, p₀ ≤ r) →
    (∀ p ∈ n.primeFactors.erase 2, (Even (n.factorization p) ∨ p % 4 = 1) →
      (1 + p ^ n.factorization p).factorization 2 = 1) →
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤
      n.factorization 3 →
    ((n.primeFactors.erase 2) \ S).card ≤ A

/-- Exclude the class −1 modulo a sufficiently large power of two. -/
def H2 : Prop :=
  ∀ K M z : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → z ∈ S →
    (∃ p₀ ∈ S, p₀.Prime ∧ 3 ≤ p₀ ∧ p₀ ≤ M ∧ ∀ r ∈ S, p₀ ≤ r) →
    (∀ p ∈ n.primeFactors.erase 2, (Even (n.factorization p) ∨ p % 4 = 1) →
      (1 + p ^ n.factorization p).factorization 2 = 1) →
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤
      n.factorization 3 →
    ∀ p : ℕ, p ∈ S ∨ p ∈ (n.primeFactors.erase 2) \ S →
      p % 4 = 3 → ¬ 2 ^ A ∣ 1 + p

section Helpers

private lemma descend (p e : ℕ) (hp : Odd p) (k : ℕ)
    (hd : 2 ^ k ∣ 1 + p ^ e) :
    2 ^ k ∣ 2 ∨ (Odd e ∧ 2 ^ k ∣ 1 + p) := by
  induction k with
  | zero => left; simp
  | succ k ih =>
    have prev : 2 ^ k ∣ 1 + p := by
      rcases ih (dvd_trans (pow_dvd_pow 2 (Nat.le_succ k)) hd) with h | h
      · exact dvd_trans h (by obtain ⟨u, rfl⟩ := hp; exact ⟨u + 1, by ring⟩)
      · exact h.2
    have sq : p ^ 2 ≡ 1 [MOD 2 ^ (k + 1)] := by
      obtain ⟨u, rfl⟩ := hp
      obtain ⟨v, hv⟩ := prev
      have eq : (2 * u + 1) ^ 2 = 1 + 2 ^ (k + 1) * (v * u) := by
        rw [pow_succ 2 k]
        calc
          _ = 1 + (1 + (2 * u + 1)) * 2 * u := by ring
          _ = _ := by rw [hv]; ring
      rw [eq]
      have m : 2 ^ (k + 1) * (v * u) ≡ 0 [MOD 2 ^ (k + 1)] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      simpa only [add_zero] using m.add_left 1
    have m := Nat.modEq_zero_iff_dvd.mpr hd
    rcases Nat.even_or_odd e with ⟨u, hu⟩ | ⟨u, hu⟩
    · left
      rw [hu, ← two_mul u, pow_mul] at m
      have z := ((sq.pow u).add_left 1).symm.trans m
      simpa only [one_pow, show (1 : ℕ) + 1 = 2 from rfl] using Nat.modEq_zero_iff_dvd.mp z
    · right
      refine ⟨⟨u, hu⟩, ?_⟩
      rw [hu, pow_succ p (2 * u), pow_mul] at m
      have z := (((sq.pow u).mul_right p).add_left 1).symm.trans m
      simpa only [one_pow, one_mul] using Nat.modEq_zero_iff_dvd.mp z

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R1.H3 := by
  intro size avoid _ _ K M z
  obtain ⟨B, hb⟩ := size K M z
  obtain ⟨D, hd⟩ := avoid K M z
  refine ⟨K * (D + 1) + B * (D + 1), ?_⟩
  intro n hn ns S hs bad small hz least balance par mod3
  have card := hb n hn ns S hs bad small hz least par mod3
  have excl := hd n hn ns S hs bad small hz least par mod3
  let T := (n.primeFactors.erase 2) \ S
  have bound : ∀ p : ℕ, p ∈ S ∨ p ∈ T → ∀ e : ℕ,
      (1 + p ^ e).factorization 2 ≤ D + 1 := by
    intro p hp e
    have oddp : Odd p := by
      rcases hp with h | h
      · obtain ⟨pr, ne, _⟩ := (hs p).mp h
        exact pr.odd_of_ne_two ne
      · obtain ⟨ne, mem⟩ := Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1
        exact (Nat.prime_of_mem_primeFactors mem).odd_of_ne_two ne
    by_contra! big
    have div : 2 ^ (D + 2) ∣ 1 + p ^ e :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr big
    have lo : 2 ^ 2 ∣ 2 ^ (D + 2) := pow_dvd_pow 2 (by omega)
    rcases descend p e oddp (D + 2) div with h | ⟨_, h⟩
    · exact (by decide : ¬ 2 ^ 2 ∣ (2 : ℕ)) (dvd_trans lo h)
    · have h4 : 4 ∣ 1 + p := dvd_trans lo h
      exact excl p hp (by omega) (dvd_trans (pow_dvd_pow 2 (by omega : D ≤ D + 2)) h)
  have left : ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 ≤ K * (D + 1) := by
    calc
      _ ≤ ∑ _p ∈ S, (D + 1) := Finset.sum_le_sum fun p hp => bound p (.inl hp) _
      _ = S.card * (D + 1) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ small
  have right : ∑ p ∈ T, (1 + p).factorization 2 ≤ B * (D + 1) := by
    calc
      _ ≤ ∑ _p ∈ T, (D + 1) := by
        apply Finset.sum_le_sum
        intro p hp
        simpa only [pow_one] using bound p (.inr hp) 1
      _ = T.card * (D + 1) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ card
  have h := Nat.add_le_add left right
  dsimp only [T] at h
  rw [balance] at h
  exact (Nat.le_succ _).trans h

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R1_H3_R1
