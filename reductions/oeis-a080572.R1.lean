import OMAStatements.S_oeis_a080572
import Mathlib.Tactic

-- Reduction oeis-a080572.R1 of A080572: Number of ordered pairs (i,j), 0 <= i,j < n, for which (i & j) is nonzero, where & is the bitwise AND operator.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a080572.R1: the finite orders 1..3, and the open tail

The target asks, for every `n > 0`, for a Latin square of order `n` with a critical set at
least as large as `A080572 n`, the number of pairs `i, j < n` with `i &&& j ≠ 0`.

`A080572 n` is `0` for `n = 1`, `1` for `n = 2` and `2` for `n = 3`; explicit witnesses for the
three orders are proved below by computation. The open part is the inequality for every `n ≥ 4`
(the values `A080572 n` grow like `n² - n^log₂ 3`, and only the orders `2^k` and `2^k - 1` are
covered by the Stinson–van Rees and Fu–Fu–Liao constructions, while Bean–Mahmoodian give only
`lcs n ≤ n² - 3n + 3`).

* `H1`: the finite window `4 ≤ n ≤ 6`.
* `H2`: the open tail `n ≥ 7`.
-/

namespace OMA.R_oeis_a080572_R1

open OMA.S_oeis_a080572

private instance decEqFun {α β : Type*} [Fintype α] [DecidableEq β] : DecidableEq (α → β) :=
  fun f g => decidable_of_iff (∀ a, f a = g a) funext_iff.symm

private abbrev IsLatinB {n : ℕ} (L : Square n) : Prop :=
  (∀ i v, ∃ j, L i j = v) ∧ (∀ j v, ∃ i, L i j = v)

private lemma isLatinB_iff {n : ℕ} (L : Square n) : IsLatinB L ↔ IsLatin L := by
  unfold IsLatinB IsLatin
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i => (Finite.surjective_iff_bijective).mp (by intro v; exact h1 i v),
           fun j => (Finite.surjective_iff_bijective).mp (by intro v; exact h2 j v)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i v => (h1 i).2 v, fun j v => (h2 j).2 v⟩

private instance isLatinDecidablePred {n : ℕ} : DecidablePred (IsLatin : Square n → Prop) :=
  fun L => decidable_of_iff (IsLatinB L) (isLatinB_iff L)

private instance determinesDecidable {n : ℕ} (L : Square n) (C : Finset (Fin n × Fin n)) :
    Decidable (Determines L C) :=
  decidable_of_iff (∀ M : Square n, IsLatin M → (∀ p ∈ C, M p.1 p.2 = L p.1 p.2) → M = L) Iff.rfl

private instance isCriticalDecidable {n : ℕ} (L : Square n) (C : Finset (Fin n × Fin n)) :
    Decidable (IsCritical L C) :=
  decidable_of_iff (IsLatin L ∧ Determines L C ∧ ∀ D ⊂ C, ¬ Determines L D) Iff.rfl

/-- The finite window of orders `4 ≤ n ≤ 6`. -/
def H1 : Prop := ∀ n : ℕ, 3 < n → n ≤ 6 →
    ∃ (L : Square n) (C : Finset (Fin n × Fin n)), IsCritical L C ∧ bitAndCount n ≤ C.card

/-- The open tail: the claim for every order `n ≥ 7`. -/
def H2 : Prop := ∀ n : ℕ, 6 < n →
    ∃ (L : Square n) (C : Finset (Fin n × Fin n)), IsCritical L C ∧ bitAndCount n ≤ C.card

lemma case1 : ∃ (L : Square 1) (C : Finset (Fin 1 × Fin 1)), IsCritical L C ∧ bitAndCount 1 ≤ C.card := by
  refine ⟨!![(0:Fin 1)], (∅ : Finset (Fin 1 × Fin 1)), ?_, by decide⟩
  decide

lemma case2 : ∃ (L : Square 2) (C : Finset (Fin 2 × Fin 2)), IsCritical L C ∧ bitAndCount 2 ≤ C.card := by
  refine ⟨!![(0:Fin 2), 1; 1, 0], {((0:Fin 2),(0:Fin 2))}, ?_, by decide⟩
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
lemma case3 : ∃ (L : Square 3) (C : Finset (Fin 3 × Fin 3)), IsCritical L C ∧ bitAndCount 3 ≤ C.card := by
  refine ⟨!![(0:Fin 3), 1, 2; 1, 2, 0; 2, 0, 1],
    {((0:Fin 3),(0:Fin 3)), ((0:Fin 3),(1:Fin 3)), ((1:Fin 3),(0:Fin 3))}, ?_, by decide⟩
  decide

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a080572.main := by
  intro h1 h2 n hn
  by_cases h3 : n ≤ 3
  · interval_cases n
    · exact case1
    · exact case2
    · exact case3
  · by_cases h6 : n ≤ 6
    · exact h1 n (by omega) h6
    · exact h2 n (by omega)

end OMA.R_oeis_a080572_R1
