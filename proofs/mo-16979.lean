import OMAStatements.S_mo_16979
import Mathlib

/-!
Disproof of the yes/no question of MathOverflow question 16979
(https://mathoverflow.net/questions/16979): the trivial necessary half-covering condition is
not sufficient for a lax coloring to exist.

Counterexample: the one given in the answer to MathOverflow question 16979 (credit to that
answerer), which is also the sanity check recorded in the statement file.
Take X = Unit, Y = Bool, TX = {∅}, TY = {∅, {true}, {false}}.
* The Y half-condition holds: a set S ⊆ Bool has at most 2 elements, and if it is nonempty one of
  the singletons {true}, {false} meets it in 1 element; if it is empty take ∅.
* In any lax coloring (A, B) every column of B lies in TX = {∅}, so B = ∅ and A is everything;
  the row of () is then all of Bool, which is not in TY.

AI-assisted (Claude). Credit: @timlantin.
-/

namespace OMA.P16979

open OMA.S_mo_16979

/-- The tolerable family on `Bool`. -/
def TY : Set (Set Bool) := {∅, {true}, {false}}

lemma ncard_le_two (S : Set Bool) : S.ncard ≤ 2 := by
  have h := Set.ncard_le_ncard (Set.subset_univ S) Set.finite_univ
  have h2 : (Set.univ : Set Bool).ncard = 2 := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]
  omega

lemma halfCond_TY : HalfCond TY := by
  intro S
  by_cases ht : true ∈ S
  · refine ⟨{true}, by simp [TY], ?_⟩
    have : ({true} : Set Bool) ∩ S = {true} := by
      ext b; constructor
      · intro hb; exact hb.1
      · intro hb; exact ⟨hb, by rw [Set.mem_singleton_iff.mp hb]; exact ht⟩
    rw [this, Set.ncard_singleton]
    exact ncard_le_two S
  · by_cases hf : false ∈ S
    · refine ⟨{false}, by simp [TY], ?_⟩
      have : ({false} : Set Bool) ∩ S = {false} := by
        ext b; constructor
        · intro hb; exact hb.1
        · intro hb; exact ⟨hb, by rw [Set.mem_singleton_iff.mp hb]; exact hf⟩
      rw [this, Set.ncard_singleton]
      exact ncard_le_two S
    · refine ⟨∅, by simp [TY], ?_⟩
      have : S = ∅ := by
        ext b
        cases b
        · simp [hf]
        · simp [ht]
      rw [this]
      simp

end OMA.P16979

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_16979.main) := by
  intro h
  obtain ⟨A, B, hU, hA, hB⟩ :=
    h Unit Bool {∅} OMA.P16979.TY (Or.inr OMA.P16979.halfCond_TY)
  have hBe : ∀ y : Bool, ((), y) ∉ B := by
    intro y hy
    have h1 : {x : Unit | (x, y) ∈ B} = ∅ := hB y
    have h2 : () ∈ {x : Unit | (x, y) ∈ B} := hy
    rw [h1] at h2
    exact h2
  have hAll : ∀ y : Bool, y ∈ {y : Bool | ((), y) ∈ A} := by
    intro y
    have h1 : ((), y) ∈ A ∪ B := by rw [hU]; exact Set.mem_univ _
    rcases h1 with h1 | h1
    · exact h1
    · exact absurd h1 (hBe y)
  have hrow := hA ()
  rcases hrow with h0 | h0 | h0
  · have := hAll true
    rw [h0] at this
    exact this
  · have := hAll false
    rw [h0] at this
    exact Bool.noConfusion (Set.mem_singleton_iff.mp this)
  · have := hAll true
    rw [h0] at this
    exact Bool.noConfusion (Set.mem_singleton_iff.mp this)
