import Mathlib

/-!
# Linear intervals in the type-B tilting posets

Source: https://oeis.org/A344717 (Frédéric Chapoton, 2021).
Credit: @hulkholden

We use the combinatorial definition in Clément Chenevière's thesis,
https://theses.hal.science/tel-04255439, Definition 4.4.1 (p. 92):
the tilting poset is the restriction of the Cambrian lattice to full-support
elements. Definition 3.4.3 (p. 75) defines that lattice using c-sorting words
and right weak order. Conjectures 7.3.5 and 7.3.7 (pp. 151-152) make explicit
that the count is conjectured for every orientation, not just one Coxeter word.

The formula below is the total count from OEIS, for n >= 2. Single-element
intervals are included. The poset and its intervals are defined independently
of the proposed formula. Division on the right is rational division.
-/

namespace OMA.S_oeis_a344717

abbrev W (n : ℕ) := (CoxeterMatrix.B n).Group
abbrev system (n : ℕ) := (CoxeterMatrix.B n).toCoxeterSystem

-- Positions are zero based in the infinite repetition of the Coxeter word c.
-- For the nonempty words in main, every selected position has a letter.
def lettersAt {n : ℕ} (c : List (Fin n)) (positions : List ℕ) : List (Fin n) :=
  positions.filterMap fun i => getElem? c (i % c.length)

def reducedSubword {n : ℕ} (c : List (Fin n)) (w : W n)
    (positions : List ℕ) : Prop :=
  positions.Pairwise (· < ·) ∧
    (system n).IsReduced (lettersAt c positions) ∧
    (system n).wordProd (lettersAt c positions) = w

-- The sorting word is the lexicographically first reduced subword of c^infinity.
def isSortingWord {n : ℕ} (c : List (Fin n)) (w : W n)
    (positions : List ℕ) : Prop :=
  reducedSubword c w positions ∧
    ∀ other : List ℕ, reducedSubword c w other → ¬ List.Lex (· < ·) other positions

-- Selected letters in consecutive copies of c form a decreasing chain of subsets.
def nestedBlocks {n : ℕ} (c : List (Fin n)) (positions : List ℕ) : Prop :=
  ∀ (block : ℕ) (i : Fin c.length),
    (block + 1) * c.length + i.val ∈ positions → block * c.length + i.val ∈ positions

def inTiltingPoset {n : ℕ} (c : List (Fin n)) (w : W n) : Prop :=
  ∃ positions : List ℕ, isSortingWord c w positions ∧ nestedBlocks c positions ∧
    ∀ i : Fin n, i ∈ lettersAt c positions

-- The length-additivity characterization of right weak order.
def weakLE {n : ℕ} (u v : W n) : Prop :=
  (system n).length u + (system n).length (u⁻¹ * v) = (system n).length v

def isLinearInterval {n : ℕ} (c : List (Fin n)) (u v : W n) : Prop :=
  inTiltingPoset c u ∧ inTiltingPoset c v ∧ weakLE u v ∧
    ∀ x y : W n, inTiltingPoset c x → inTiltingPoset c y →
      weakLE u x → weakLE x v → weakLE u y → weakLE y v →
      weakLE x y ∨ weakLE y x

noncomputable def linearIntervalCount {n : ℕ} (c : List (Fin n)) : ℕ :=
  Nat.card { endpoints : W n × W n // isLinearInterval c endpoints.1 endpoints.2 }

theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ c : List (Fin n),
    c.Perm (List.finRange n) →
    (linearIntervalCount c : ℚ) =
      (3 * (n : ℚ) - 9 / 2 - 1 / (n : ℚ) + 6 / ((n : ℚ) + 1)) *
        (Nat.choose (2 * n - 2) (n - 1) : ℚ) := by
  sorry

end OMA.S_oeis_a344717
