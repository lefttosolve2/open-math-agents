import OMAReductions.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1_H1_R1
import Mathlib

-- Step HyperperfectNumber.infinitely_many_hyperperfect_numbers.R1.H1.R1.H1: hypothesis H1 of reduction HyperperfectNumber.infinitely_many_hyperperfect_numbers.R1.H1.R1

/-!
Bridge. With `p = 2 r + 3` and `S = ∑_{i < e} p ^ i`, the geometric sum gives
`(p - 1) S + 1 = p ^ e`, hence `p ^ (e + 1) - (p - 1) = p (p - 1) S + 1`, the number whose
primality the hypothesis provides. The size condition `B ≤ p ∨ B ≤ e` gives `B ≤ max p e`.
-/

lemma OMAHyperH1_key (p : ℕ) (hp : 1 ≤ p) :
    ∀ e, (p - 1) * (∑ i ∈ Finset.range e, p ^ i) + 1 = p ^ e := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  intro e
  induction e with
  | zero => simp
  | succ e ih =>
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [Finset.sum_range_succ, pow_succ, ← ih]
    ring

theorem OMA.solution :
    OMA.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1_H1_R1.H1 := by
  unfold OMA.R_HyperperfectNumber_infinitely_many_hyperperfect_numbers_R1_H1_R1.H1
  intro h B
  rcases h B with h1 | ⟨r, e, he, hB, hp, hprime⟩
  · exact Or.inl h1
  · right
    refine ⟨2 * r + 3, e, by omega, he, ?_, hp, ?_⟩
    · rcases hB with hB | hB
      · exact le_max_of_le_left hB
      · exact le_max_of_le_right hB
    · have key := OMAHyperH1_key (2 * r + 3) (by omega) e
      have hsub : 2 * r + 3 - 1 = 2 * r + 2 := by omega
      rw [hsub] at key
      set S := ∑ i ∈ Finset.range e, (2 * r + 3) ^ i with hS
      have e1 : (2 * r + 3) ^ (e + 1) = (2 * r + 3) * (2 * r + 2) * S + (2 * r + 3) := by
        rw [pow_succ, ← key]; ring
      rw [e1, hsub, show (2 * r + 3) * (2 * r + 2) * S + (2 * r + 3) - (2 * r + 2) =
        (2 * r + 3) * (2 * r + 2) * S + 1 by omega]
      exact hprime
