import OMAStatements.S_mo_255318
import Mathlib

/-!
# Bounded search for canonical words in braid quotients

An identity test checks whether two words agree by reversing and negating the
second word and appending it to the first. Search in increasing length, with a
fixed order within each length, stopping at the first equivalent word. The
input word itself is a candidate, so the search needs only lengths up to its
length. Equality of the selected words is exactly equality in the quotient.

The remaining tasks are a polynomial-time identity decider for the braid
quotients and a group-independent TM2 implementation of bounded word search
with a computable test. The latter makes no polynomial-time claim.
-/

namespace OMA.R_mo_255318_R1

open OMA.S_mo_255318 Computability

private def words {α : Type} (alphabet : List α) : ℕ → List (List α)
  | 0 => [[]]
  | k + 1 => alphabet.flatMap fun a => (words alphabet k).map (a :: ·)

private theorem mem_words {α : Type} (alphabet : List α) (all : ∀ a, a ∈ alphabet)
    (w : List α) (k : ℕ) : w ∈ words alphabet k ↔ w.length = k := by
  induction k generalizing w with
  | zero => cases w <;> simp [words]
  | succ k ih =>
    cases w with
    | nil => simp [words, List.mem_flatMap]
    | cons a w => simp [words, List.mem_flatMap, all, ih]

private def through {α : Type} (alphabet : List α) (k : ℕ) : List (List α) :=
  (List.range (k + 1)).flatMap (words alphabet)

private theorem mem_through {α : Type} (alphabet : List α) (all : ∀ a, a ∈ alphabet)
    (w : List α) (k : ℕ) : w ∈ through alphabet k ↔ w.length ≤ k := by
  simp [through, List.mem_flatMap, mem_words alphabet all]

private theorem through_succ {α : Type} (alphabet : List α) (k : ℕ) :
    through alphabet (k + 1) = through alphabet k ++ words alphabet (k + 1) := by
  simp [through, List.range_succ, List.flatMap_append]

private def negative {α : Type} (w : List (α × Bool)) : List (α × Bool) :=
  w.reverse.map fun a => (a.1, !a.2)

private def alphabet (n : ℕ) : List (Fin (n - 1) × Bool) :=
  (List.finRange (n - 1)).flatMap fun i => [(i, false), (i, true)]

private theorem mem_alphabet (n : ℕ) (a : Fin (n - 1) × Bool) : a ∈ alphabet n := by
  rcases a with ⟨i, b⟩
  cases b <;> simp [alphabet, List.mem_flatMap]

private def selectWord {n : ℕ} (test : Word n → Bool) (w : Word n) : Word n :=
  ((through (alphabet n) w.length).find? (fun v => test (v ++ negative w))).getD w

private theorem value_append {n : ℕ} (r : ℕ) (u v : Word n) :
    wordValue r (u ++ v) = wordValue r u * wordValue r v := by
  simp [wordValue]

private theorem value_negative {n : ℕ} (r : ℕ) (w : Word n) :
    wordValue r (negative w) = (wordValue r w)⁻¹ := by
  induction w with
  | nil => simp [negative, wordValue]
  | cons a w ih =>
    rcases a with ⟨i, b⟩
    have he : negative ((i, b) :: w) = negative w ++ [(i, !b)] := by simp [negative]
    rw [he, value_append, ih]
    cases b <;> simp [wordValue, mul_inv_rev]

private theorem test_eq {n r : ℕ} {test : Word n → Bool}
    (spec : ∀ w, test w = true ↔ wordValue r w = 1) (u v : Word n) :
    test (u ++ negative v) = true ↔ wordValue r u = wordValue r v := by
  rw [spec, value_append, value_negative, mul_inv_eq_one]

private theorem find_candidate {n r : ℕ} {test : Word n → Bool}
    (spec : ∀ w, test w = true ↔ wordValue r w = 1) (w : Word n) :
    ∃ v, (through (alphabet n) w.length).find? (fun v => test (v ++ negative w)) = some v := by
  have hs : ((through (alphabet n) w.length).find? (fun v => test (v ++ negative w))).isSome :=
    List.find?_isSome.mpr ⟨w, (mem_through _ (mem_alphabet n) _ _).mpr le_rfl,
      (test_eq spec w w).mpr rfl⟩
  exact Option.isSome_iff_exists.mp hs

private theorem find_mono {α : Type} {p : List α → Bool} (alphabet : List α)
    {k m : ℕ} (hkm : k ≤ m) {v : List α} (h : (through alphabet k).find? p = some v) :
    (through alphabet m).find? p = some v := by
  induction m with
  | zero =>
    have hk : k = 0 := by omega
    simpa [hk] using h
  | succ m ih =>
    by_cases hk : k = m + 1
    · simpa [hk] using h
    · simp [through_succ, List.find?_append, ih (by omega : k ≤ m)]

private theorem select_value {n r : ℕ} {test : Word n → Bool}
    (spec : ∀ w, test w = true ↔ wordValue r w = 1) (w : Word n) :
    wordValue r (selectWord test w) = wordValue r w := by
  obtain ⟨v, hv⟩ := find_candidate spec w
  have ht := List.find?_some (p := fun v => test (v ++ negative w)) hv
  simpa [selectWord, hv] using (test_eq spec v w).mp ht

private theorem select_eq_of_value_eq {n r : ℕ} {test : Word n → Bool}
    (spec : ∀ w, test w = true ↔ wordValue r w = 1) {u v : Word n}
    (h : wordValue r u = wordValue r v) : selectWord test u = selectWord test v := by
  wlog huv : u.length ≤ v.length generalizing u v
  · exact (this h.symm (by omega)).symm
  have hp : (fun w => test (w ++ negative u)) = (fun w => test (w ++ negative v)) := by
    funext w
    apply Bool.eq_iff_iff.mpr
    rw [test_eq spec, test_eq spec, h]
  obtain ⟨w, hw⟩ := find_candidate spec u
  have hwv := find_mono (alphabet n) huv hw
  unfold selectWord
  rw [← hp, hw, hwv]
  rfl

private theorem select_shortest {n r : ℕ} {test : Word n → Bool}
    (spec : ∀ w, test w = true ↔ wordValue r w = 1) {u v : Word n}
    (h : wordValue r u = wordValue r v) : (selectWord test u).length ≤ v.length := by
  rw [select_eq_of_value_eq spec h]
  obtain ⟨w, hw⟩ := find_candidate spec v
  have hm : w.length ≤ v.length :=
    (mem_through _ (mem_alphabet n) _ _).mp (List.mem_of_find?_eq_some hw)
  simpa [selectWord, hw] using hm

/-- Produce polynomial-time identity tests for the braid quotients. -/
def H1 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → ∃ test : Word n → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id encodeBool test) ∧
    ∀ w, test w = true ↔ wordValue r w = 1

/-- Compile bounded word search with any computable Boolean test on signed words. -/
def H2 : Prop :=
  ∀ (n : ℕ) (test : Word n → Bool), Nonempty (Turing.TM2Computable id encodeBool test) →
    Nonempty (Turing.TM2Computable id id (selectWord test))

theorem main : H1 → H2 → type_of% @OMA.S_mo_255318.main := by
  intro decideWord compile n r hr
  obtain ⟨test, htest, spec⟩ := decideWord n r hr
  refine ⟨⟨test, htest, spec⟩, selectWord test, ?_, select_value spec, ?_⟩
  · obtain ⟨machine⟩ := htest
    exact compile n test ⟨machine.toTM2ComputableInTime.toTM2Computable⟩
  · intro u v
    exact ⟨fun h => by simpa only [select_value spec] using congrArg (wordValue r) h,
      select_eq_of_value_eq spec⟩

end OMA.R_mo_255318_R1
