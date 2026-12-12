import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R3
import Mathlib

/-!
# A finite-prime loss and a tail estimate

Count the tail survivors first. Each must either pass every digit
test or fail a local central binomial test. A vanishing local loss
allows us to double the constant in the tail estimate.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R3_H2_R1

open Finset
open scoped Classical

/-- For a fixed finite prime range, the relative loss tends to zero. -/
def H1 : Prop :=
  ∀ k B M C c : ℕ, 2 * k + 2 ≤ B → B ≤ C → k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ U : ℕ, ∀ T : ℕ, U ≤ T →
      let W := (range T).filter fun t => ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)
      c * (W.filter fun t =>
        ∃ p : ℕ, p.Prime ∧ B < p ∧ p ≤ C ∧ p ^ 2 ≤ M * (t + 1) - 1 ∧
        ∃ i ≤ k, p ∣ M * (t + 1) - 1 - i ∧
          ¬ p ∣ ((M * (t + 1) - 1 - i) / p).centralBinom).card ≤ W.card

/-- Uniform positive proportion for the tail after choosing a cutoff. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ d B₂ : ℕ, 1 ≤ d ∧ 2 * k + 2 ≤ B₂ ∧
    ∀ B : ℕ, B₂ ≤ B → ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ C : ℕ, B ≤ C ∧ ∃ V : ℕ, ∀ T : ℕ, V ≤ T →
      let W := (range T).filter fun t => ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)
      W.card ≤ d * (W.filter fun t =>
        ∀ p : ℕ, p.Prime → C < p → p ^ 2 ≤ M * (t + 1) - 1 → ∀ i ≤ k,
          p ∣ M * (t + 1) - 1 - i → p ∣ ((M * (t + 1) - 1 - i) / p).centralBinom).card

section Helpers

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/97809
private lemma no_carry_of_small_digits {p q : ℕ} (hp : p.Prime)
    (hsmall : ∀ d : ℕ, 2 * ((q / p ^ d) % p) < p) :
    ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j := by
  intro j
  induction j with
  | zero => rw [pow_zero, Nat.mod_one]; decide
  | succ j ih =>
    have hd : 2 * ((q / p ^ j) % p) + 1 ≤ p := hsmall j
    rw [pow_succ, Nat.mod_mul]
    have hmul : p ^ j * (2 * ((q / p ^ j) % p)) + p ^ j ≤ p ^ j * p := by
      calc p ^ j * (2 * ((q / p ^ j) % p)) + p ^ j
          = p ^ j * (2 * ((q / p ^ j) % p) + 1) := by ring
        _ ≤ p ^ j * p := Nat.mul_le_mul_left _ hd
    have hlin : 2 * (q % p ^ j + p ^ j * ((q / p ^ j) % p)) =
        2 * (q % p ^ j) + p ^ j * (2 * ((q / p ^ j) % p)) := by ring
    omega

private lemma carry (p q : ℕ) (hp : p.Prime) (hdvd : p ∣ q.centralBinom) :
    ∃ r : ℕ, p ≤ 2 * ((q / p ^ r) % p) := by
  by_contra! hsmall
  have hnc := no_carry_of_small_digits hp hsmall
  have hpos : 1 ≤ q.centralBinom.factorization p :=
    (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero q)).mp hdvd
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (q + q)))] at hpos
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos)
  have hc := (mem_filter.mp hj).2
  have hlt := hnc j
  omega

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R3.H2 := by
  intro localLoss tailBound k
  obtain ⟨d, B₂, hd, hB₂, h⟩ := tailBound k
  refine ⟨2 * d, B₂, by omega, hB₂, ?_⟩
  intro B hB M hM hfac
  obtain ⟨C, hc, V, hv⟩ := h B hB M hM hfac
  obtain ⟨U, hu⟩ := localLoss k B M C (2 * d) (by omega) hc hM hfac
  refine ⟨max U V, ?_⟩
  intro T ht
  let W := (range T).filter fun t => ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)
  let L := W.filter fun t =>
        ∃ p : ℕ, p.Prime ∧ B < p ∧ p ≤ C ∧ p ^ 2 ≤ M * (t + 1) - 1 ∧
        ∃ i ≤ k, p ∣ M * (t + 1) - 1 - i ∧
          ¬ p ∣ ((M * (t + 1) - 1 - i) / p).centralBinom
  let R := W.filter fun t =>
        ∀ p : ℕ, p.Prime → C < p → p ^ 2 ≤ M * (t + 1) - 1 → ∀ i ≤ k,
          p ∣ M * (t + 1) - 1 - i → p ∣ ((M * (t + 1) - 1 - i) / p).centralBinom
  let G := (range T).filter fun t =>
          (∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)) ∧
          (∀ p : ℕ, p.Prime → B < p → p ^ 2 ≤ M * (t + 1) - 1 → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i →
            ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1 - i) / p / p ^ r) % p))
  have low : 2 * d * L.card ≤ W.card := hu T (by omega)
  have high : W.card ≤ d * R.card := hv T (by omega)
  have sub : R ⊆ G ∪ L := by
    intro t htR
    obtain ⟨htW, htP⟩ := mem_filter.mp htR
    by_cases htL : t ∈ L
    · exact mem_union.mpr (.inr htL)
    apply mem_union.mpr
    left
    obtain ⟨htT, smooth⟩ := mem_filter.mp htW
    refine mem_filter.mpr ⟨htT, smooth, ?_⟩
    intro p hp bp sq i hi div
    apply carry p _ hp
    by_cases pc : p ≤ C
    · by_contra fail
      exact htL (mem_filter.mpr ⟨htW, p, hp, bp, pc, sq, i, hi, div, fail⟩)
    · exact htP p hp (by omega) sq i hi div
  have card := (card_le_card sub).trans (card_union_le G L)
  have both := Nat.mul_le_mul_left (2 * d) card
  rw [Nat.mul_add] at both
  change W.card ≤ 2 * d * G.card
  rw [Nat.mul_assoc 2 d] at low
  rw [Nat.mul_assoc 2 d R.card, Nat.mul_assoc 2 d L.card] at both
  omega

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R3_H2_R1
