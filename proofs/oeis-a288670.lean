import OMAStatements.S_oeis_a288670
import Mathlib.Tactic.Ring

/-!
Proof of the length formula for the binary replacement word of A288670.

Call a word u splitting when rewrite (u ++ v) = rewrite u ++ rewrite v for every v.
Splitting words are closed under concatenation, and word 0, word 1, word 2 are splitting.
Strong induction establishes simultaneously that every word n is splitting and that
word (n + 3) = word n ++ word n ++ word (n + 1). Taking lengths gives the recurrence
of reference with matching initial values 2, 4, 5.
-/

namespace OMA.Helpers

open OMA.S_oeis_a288670

/-- The parse of u is self-contained. -/
private def Spl (u : List Bool) : Prop :=
  ∀ v, rewrite (u ++ v) = rewrite u ++ rewrite v

private lemma spl_append {u w : List Bool} (hu : Spl u) (hw : Spl w) : Spl (u ++ w) := by
  intro v
  rw [List.append_assoc, hu, hw, hu w, List.append_assoc]

private lemma word_succ (n : ℕ) : word (n + 1) = rewrite (word n) := by
  rw [word]

private lemma word0 : word 0 = [false, false] := by
  rw [word]

private lemma word1 : word 1 = [false, true, true, false] := by
  rw [word_succ, word0]
  simp [rewrite]

private lemma word2 : word 2 = [false, true, false, false, false] := by
  rw [word_succ, word1]
  simp [rewrite]

private lemma word3 : word 3 = [false, false, false, false, false, true, true, false] := by
  rw [word_succ, word2]
  simp [rewrite]

private lemma spl0 : Spl (word 0) := by
  intro v
  rw [word0]
  simp [rewrite]

private lemma spl1 : Spl (word 1) := by
  intro v
  rw [word1]
  simp [rewrite]

private lemma spl2 : Spl (word 2) := by
  intro v
  rw [word2]
  simp [rewrite]

private lemma key (n : ℕ) :
    Spl (word n) ∧ word (n + 3) = word n ++ word n ++ word (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    refine ⟨?_, ?_⟩
    · match n, ih with
      | 0, _ => exact spl0
      | 1, _ => exact spl1
      | 2, _ => exact spl2
      | m + 3, ih =>
        rw [(ih m (by omega)).2]
        exact spl_append (spl_append (ih m (by omega)).1 (ih m (by omega)).1)
          (ih (m + 1) (by omega)).1
    · match n, ih with
      | 0, _ => rw [word3, word0, word1]; rfl
      | m + 1, ih =>
        have h := (ih m (by omega)).2
        have hs := (ih m (by omega)).1
        rw [word_succ (m + 1 + 2), show m + 1 + 2 = m + 3 by omega, h, List.append_assoc, hs,
          hs, ← word_succ, ← word_succ, List.append_assoc]

theorem len (n : ℕ) : (word n).length = reference n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rw [word0]; rfl
    | 1, _ => rw [word1]; rfl
    | 2, _ => rw [word2]; rfl
    | m + 3, ih =>
      rw [(key m).2, List.length_append, List.length_append, ih m (by omega),
        ih (m + 1) (by omega), reference]
      ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a288670.main := OMA.Helpers.len
