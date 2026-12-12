import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H1_R1
import Mathlib

/-! Separate the last edge of a path to a seed divisor by its quotient modulo six. -/
-- Source: reductions/Erdos1052.erdos_1052.R2.H2.R6.H1.R1.H1.R1.lean
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H1_R1_H1_R1

open Finset
open scoped Classical

private def Step (S : Finset ℕ) (p r : ℕ) : Prop :=
  p % 3 = 1 ∧ r ∈ S ∧ p < r ∧ p ∣ r + 1

private def Reached (U a : ℕ) (S : Finset ℕ) (r : ℕ) : Prop :=
  r % 3 = 1 ∧ r ∣ 2 ^ a + 1 ∧
    (S.filter (fun x => U + 3 < x ∧ x + 1 = 2 ^ (x + 1).log2 ∧
      Relation.TransGen (Step S) x r)).Nonempty

private def Tight (S : Finset ℕ) (r : ℕ) : Prop :=
  ∃ p ∈ S, p % 3 = 1 ∧ r + 1 = p * 2

private def Wide (S : Finset ℕ) (r : ℕ) : Prop :=
  ∃ p ∈ S, p % 3 = 1 ∧ p ∣ r + 1 ∧ 8 * p ≤ r + 1

private def Bound (P : Finset ℕ → ℕ → Prop) : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
    3 ∣ U → 1 / 100 < (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → 4 ≤ S.card →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      ((2 ^ a + 1) * U) * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p →
      (S.filter (fun r => Reached U a S r ∧ P S r)).card ≤ K

private lemma split_last {U a r : ℕ} {S : Finset ℕ}
    (primes : ∀ p ∈ S, p.Prime) (hr : r ∈ S) (hit : Reached U a S r) :
    Tight S r ∨ Wide S r := by
  obtain ⟨hr3, _, x, hx⟩ := hit
  obtain ⟨hxS, _, _, path⟩ := mem_filter.mp hx
  obtain ⟨p, chain, edge⟩ := Relation.TransGen.tail'_iff.mp path
  have hpS : p ∈ S := by
    cases chain with
    | refl => exact hxS
    | tail _ last => exact last.2.1
  obtain ⟨hp3, _, _, hd⟩ := edge
  have hodd := (primes p hpS).odd_of_ne_two (by omega)
  have heven : 2 ∣ r + 1 :=
    even_iff_two_dvd.mp ((primes r hr).odd_of_ne_two (by omega)).add_one
  obtain ⟨m, hm⟩ := hd
  have hn : ¬ 2 ∣ p := by
    simpa only [even_iff_two_dvd] using Nat.not_even_iff_odd.mpr hodd
  rw [hm] at heven
  have hm2 := (Nat.prime_two.dvd_mul.mp heven).resolve_left hn
  have hm3 : (r + 1) % 3 = m % 3 := by
    rw [hm, Nat.mul_mod, hp3, one_mul, Nat.mod_mod]
  by_cases h : m = 2
  · exact Or.inl ⟨p, hpS, hp3, h ▸ hm⟩
  · have h8 : 8 ≤ m := by omega
    refine Or.inr ⟨p, hpS, hp3, ⟨m, hm⟩, ?_⟩
    rw [hm, Nat.mul_comm 8]
    exact Nat.mul_le_mul_left p h8

/-- Endpoints with a predecessor in S of quotient two. -/
def H1 : Prop := Bound Tight

/-- Endpoints admitting a predecessor of quotient at least eight. -/
def H2 : Prop := Bound Wide

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H1_R1.H1 := by
  intro small large c hc hf U h3 hmass
  obtain ⟨A, ha⟩ := small c hc hf h3 hmass
  obtain ⟨B, hb⟩ := large c hc hf h3 hmass
  refine ⟨A + B, ?_⟩
  intro a S ha5 hs4 hp eqn
  refine le_trans (b := (S.filter (Reached U a S)).card) ?_ ?_
  · apply Finset.card_le_card
    intro r hr
    obtain ⟨hrS, hmod, hdvd, x, hx⟩ := Finset.mem_filter.mp hr
    obtain ⟨hxS, hbig, hpow, path⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hrS, hmod, hdvd, x,
      Finset.mem_filter.mpr ⟨hxS, hbig, hpow, path⟩⟩
  have sub : S.filter (Reached U a S) ⊆
      S.filter (fun r => Reached U a S r ∧ Tight S r) ∪
      S.filter (fun r => Reached U a S r ∧ Wide S r) := by
    intro r hr
    obtain ⟨hrS, hit⟩ := mem_filter.mp hr
    rcases split_last (fun p h => (hp p h).1) hrS hit with h | h
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hrS, hit, h⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hrS, hit, h⟩))
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (ha a S ha5 hs4 hp eqn) (hb a S ha5 hs4 hp eqn)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H1_R1_H1_R1
