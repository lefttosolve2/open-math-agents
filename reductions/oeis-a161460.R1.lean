import OMAStatements.S_oeis_a161460
import Mathlib

-- Reduction oeis-a161460.R1 of A161460
-- Credit: @HamsaOmar-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the bounded case: every even divisor-count pair with both counts at most 12,
-- other than (2, 2), is attained at least twice. Explicit witnesses for all 35 pairs
-- were kernel-checked in note #1246626 on this problem.
-- H2 is the remaining large-pair core.

namespace OMA.R_oeis_a161460_R1

open OMA.S_oeis_a161460

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b56f7b7c224a079c0d7aa4a41e2985628bc5e8bb/proofs/oeis-a376114.lean#L25-L44 (via LTS Wiki)
private lemma odd_product {f : ℕ → ℕ} (S : Finset ℕ) :
    Odd (∏ i ∈ S, f i) ↔ ∀ i ∈ S, Odd (f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih => simp [hx, Nat.odd_mul, ih]

private lemma odd_count_iff_square {n : ℕ} (hn : n ≠ 0) :
    Odd n.divisors.card ↔ IsSquare n := by
  rw [Nat.card_divisors hn, odd_product]
  constructor
  · intro h
    refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
    rw [← pow_two, ← Finset.prod_pow]
    calc
      n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := Nat.prod_primeFactors_pow_factorization hn
      _ = _ := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [← pow_mul]
        have := (Nat.odd_iff.mp (h p hp))
        congr 1
        omega
  · rintro ⟨x, rfl⟩ p _
    have hx : x ≠ 0 := by aesop
    rw [Nat.factorization_mul hx hx, Finsupp.add_apply]
    exact ⟨x.factorization p, by omega⟩

private lemma eq_two_of_even_card_two {n : ℕ} (hn : 0 < n) (he : Even n)
    (hc : (Nat.divisors n).card = 2) : n = 2 := by
  by_contra hne
  obtain ⟨r, hr⟩ := he
  have hn1 : n ≠ 1 := by omega
  have hsub : ({1, 2, n} : Finset ℕ) ⊆ Nat.divisors n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Nat.mem_divisors]
    rcases hx with rfl | rfl | rfl
    · exact ⟨one_dvd n, by omega⟩
    · exact ⟨⟨r, by omega⟩, by omega⟩
    · exact ⟨dvd_refl _, by omega⟩
  have hcard : ({1, 2, n} : Finset ℕ).card = 3 := by
    have h1n : (1 : ℕ) ≠ n := fun h => hn1 h.symm
    have h2n : (2 : ℕ) ≠ n := fun h => hne h.symm
    rw [Finset.card_insert_of_notMem (by simp [h1n]), Finset.card_insert_of_notMem (by simp [h2n]), Finset.card_singleton]
  have hle := Finset.card_le_card hsub
  omega

private lemma two_le_card_even {n : ℕ} (hn : 0 < n) (h : Even (Nat.divisors n).card) :
    2 ≤ (Nat.divisors n).card := by
  obtain ⟨r, hr⟩ := h
  have hmem : 1 ∈ Nat.divisors n := Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
  have hpos : 0 < (Nat.divisors n).card := Finset.card_pos.mpr ⟨1, hmem⟩
  omega

def H1 : Prop :=
  ∀ a b : ℕ, Even a → Even b → 2 ≤ a → 2 ≤ b → a ≤ 12 → b ≤ 12 →
    ¬ (a = 2 ∧ b = 2) →
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ≠ v ∧
      (Nat.divisors u).card = a ∧ (Nat.divisors (u + 1)).card = b ∧
      (Nat.divisors v).card = a ∧ (Nat.divisors (v + 1)).card = b

def H2 : Prop :=
  ∀ a b : ℕ, Even a → Even b → 2 ≤ a → 2 ≤ b →
    ¬ (a = 2 ∧ b = 2) → (12 < a ∨ 12 < b) →
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ≠ v ∧
      (Nat.divisors u).card = a ∧ (Nat.divisors (u + 1)).card = b ∧
      (Nat.divisors v).card = a ∧ (Nat.divisors (v + 1)).card = b

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a161460.main := by
  intro h1 h2 k hk
  by_cases hk2 : k = 2
  · exact Or.inl hk2
  by_cases hsq1 : IsSquare k
  · exact Or.inr (Or.inl hsq1)
  by_cases hsq2 : IsSquare (k + 1)
  · exact Or.inr (Or.inr hsq2)
  exfalso
  have hkpos : 0 < k := hk.1
  have hev1 : Even (Nat.divisors k).card := by
    rcases Nat.even_or_odd (Nat.divisors k).card with h | h
    · exact h
    · exact absurd ((odd_count_iff_square (by omega)).mp h) hsq1
  have hev2 : Even (Nat.divisors (k + 1)).card := by
    rcases Nat.even_or_odd (Nat.divisors (k + 1)).card with h | h
    · exact h
    · exact absurd ((odd_count_iff_square (by omega)).mp h) hsq2
  have hge1 : 2 ≤ (Nat.divisors k).card := two_le_card_even hkpos hev1
  have hge2 : 2 ≤ (Nat.divisors (k + 1)).card := two_le_card_even (by omega) hev2
  have hne22 : ¬ ((Nat.divisors k).card = 2 ∧ (Nat.divisors (k + 1)).card = 2) := by
    rintro ⟨hc1, hc2⟩
    rcases Nat.even_or_odd k with hpar | hpar
    · exact hk2 (eq_two_of_even_card_two hkpos hpar hc1)
    · have hev : Even (k + 1) := hpar.add_one
      have h2 := eq_two_of_even_card_two (n := k + 1) (by omega) hev hc2
      have hk1 : k = 1 := by omega
      subst hk1
      simp at hc1
  obtain ⟨u, v, hu, hv, huv, hu1, hu2, hv1, hv2⟩ : ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ≠ v ∧
      (Nat.divisors u).card = (Nat.divisors k).card ∧ (Nat.divisors (u + 1)).card = (Nat.divisors (k + 1)).card ∧
      (Nat.divisors v).card = (Nat.divisors k).card ∧ (Nat.divisors (v + 1)).card = (Nat.divisors (k + 1)).card := by
    by_cases hsmall : (Nat.divisors k).card ≤ 12 ∧ (Nat.divisors (k + 1)).card ≤ 12
    · exact h1 _ _ hev1 hev2 hge1 hge2 hsmall.1 hsmall.2 hne22
    · push Not at hsmall
      have hbig : 12 < (Nat.divisors k).card ∨ 12 < (Nat.divisors (k + 1)).card := by
        by_contra hcon
        push Not at hcon
        have hb2 := hsmall hcon.1
        omega
      exact h2 _ _ hev1 hev2 hge1 hge2 hne22 hbig
  by_cases huk : u = k
  · exact hk.2 v hv (fun h => huv (huk.trans h.symm)) ⟨hv1, hv2⟩
  · exact hk.2 u hu huk ⟨hu1, hu2⟩

end OMA.R_oeis_a161460_R1
