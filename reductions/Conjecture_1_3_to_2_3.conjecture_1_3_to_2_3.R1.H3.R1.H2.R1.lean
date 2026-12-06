import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1_H3_R1

-- Reduction Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3.R1.H3.R1.H2.R1 of step Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3.R1.H3.R1.H2
-- Credit: @Euophrys
--
-- Stable-sorting criterion. For incomparable x, y let L = {z | z ≤ x ∧ ¬ z ≤ y} and
-- R = {z | y ≤ z ∧ ¬ x ≤ z}. Moving the elements of L stably into the first |L| positions
-- occupied by L ∪ R (and R after them) gives a linear extension with x before y, and the
-- sorted extension together with the positions of L recovers the input, so
-- e(P) ≤ C(|L| + |R|, |L|) · e(x < y). H1: when this binomial is at most 3 in both
-- orientations, the pair x, y is balanced. H2: the remaining posets of R1.H3.R1.H2.

namespace OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1_H3_R1_H2_R1

def H1 : Prop := ∀ (P : Type) [Finite P] [PartialOrder P]
    (E : Set (P →o ℕ)) (hE : ∀ f, f ∈ E ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (x y : P) (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x)
    (shuffle_xy : Nat.choose (Set.ncard {z : P | z ≤ x ∧ ¬ z ≤ y} +
      Set.ncard {z : P | y ≤ z ∧ ¬ x ≤ z}) (Set.ncard {z : P | z ≤ x ∧ ¬ z ≤ y}) ≤ 3)
    (shuffle_yx : Nat.choose (Set.ncard {z : P | z ≤ y ∧ ¬ z ≤ x} +
      Set.ncard {z : P | x ≤ z ∧ ¬ y ≤ z}) (Set.ncard {z : P | z ≤ y ∧ ¬ z ≤ x}) ≤ 3),
    ({f ∈ E | f x < f y}.ncard / E.ncard : ℚ) ∈ Set.Icc (1/3) (2/3)

def H2 : Prop := ∀ (P : Type) [Finite P] [PartialOrder P] [DecidableEq P]
    (not_total : ¬ Std.Total (α := P) (· ≤ ·))
    (three : ∃ a b c : P, ¬ a ≤ b ∧ ¬ b ≤ a ∧ ¬ a ≤ c ∧ ¬ c ≤ a ∧ ¬ b ≤ c ∧ ¬ c ≤ b)
    (fat : ∃ x : P, 7 ≤ Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x})
    (rigid : ∀ (e : P ≃o P) (x : P), e x = x)
    (E : Set (P →o ℕ)) (hE : ∀ f, f ∈ E ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (few_exchanges : ∀ x y : P, x ≠ y → 3 * {f ∈ E |
      Monotone ((f : P → ℕ) ∘ Equiv.swap x y)}.ncard < 2 * E.ncard)
    (no_shuffle : ∀ x y : P, ¬ x ≤ y → ¬ y ≤ x →
      3 < Nat.choose (Set.ncard {z : P | z ≤ x ∧ ¬ z ≤ y} +
        Set.ncard {z : P | y ≤ z ∧ ¬ x ≤ z}) (Set.ncard {z : P | z ≤ x ∧ ¬ z ≤ y}) ∨
      3 < Nat.choose (Set.ncard {z : P | z ≤ y ∧ ¬ z ≤ x} +
        Set.ncard {z : P | x ≤ z ∧ ¬ y ≤ z}) (Set.ncard {z : P | z ≤ y ∧ ¬ z ≤ x})),
    ∃ x y : P, ({f ∈ E | f x < f y}.ncard / E.ncard : ℚ) ∈ Set.Icc (1/3) (2/3)

theorem main : H1 → H2 → OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1_H3_R1.H2 := by
  intro hcrit hrest P _ _ _ hnt three fat rigid E hE few
  by_cases hs : ∃ x y : P, ¬ x ≤ y ∧ ¬ y ≤ x ∧
      Nat.choose (Set.ncard {z : P | z ≤ x ∧ ¬ z ≤ y} +
        Set.ncard {z : P | y ≤ z ∧ ¬ x ≤ z}) (Set.ncard {z : P | z ≤ x ∧ ¬ z ≤ y}) ≤ 3 ∧
      Nat.choose (Set.ncard {z : P | z ≤ y ∧ ¬ z ≤ x} +
        Set.ncard {z : P | x ≤ z ∧ ¬ y ≤ z}) (Set.ncard {z : P | z ≤ y ∧ ¬ z ≤ x}) ≤ 3
  · obtain ⟨x, y, hxy, hyx, h1, h2⟩ := hs
    exact ⟨x, y, hcrit P E hE x y hxy hyx h1 h2⟩
  · refine hrest P hnt three fat rigid E hE few ?_
    intro x y hxy hyx
    by_contra hc
    rw [not_or, not_lt, not_lt] at hc
    exact hs ⟨x, y, hxy, hyx, hc.1, hc.2⟩

end OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R1_H3_R1_H2_R1
