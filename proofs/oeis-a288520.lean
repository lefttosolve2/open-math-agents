import OMAStatements.S_oeis_a288520

/-!
Proof of `oeis-a288520`: for every `n : ℕ`, `(word n).length = a288523 n`.

Under the block decomposition `A = [false, true, false]`, `B = [false, false, true, false]`,
`C = [true, false]` with a fixed trailing `true`, `scan` acts as the morphism
`A ↦ B`, `B ↦ A C C`, `C ↦ A`, and `word (n + 1)` is the expansion of the `n`-th iterate
starting from `[A]`. Tracking the counts of `A, B, C` gives the length recurrence
`L (k + 4) + 2 = L (k + 2) + 2 * L (k + 1)`, whose first difference matches `a288523`.
-/

namespace OMA.P_oeis_a288520

open OMA.S_oeis_a288520

private def blkA : List Bool := [false, true, false]
private def blkB : List Bool := [false, false, true, false]
private def blkC : List Bool := [true, false]

private lemma scan_blkA (w : List Bool) : scan (blkA ++ w) = blkB ++ scan w := rfl
private lemma scan_blkB (w : List Bool) :
    scan (blkB ++ w) = blkA ++ blkC ++ blkC ++ scan w := rfl
private lemma scan_blkC (w : List Bool) : scan (blkC ++ w) = blkA ++ scan w := rfl

private inductive Sym where
  | A | B | C
  deriving DecidableEq

private def expand : List Sym → List Bool
  | [] => [true]
  | .A :: xs => blkA ++ expand xs
  | .B :: xs => blkB ++ expand xs
  | .C :: xs => blkC ++ expand xs

private def morph : List Sym → List Sym
  | [] => []
  | .A :: xs => .B :: morph xs
  | .B :: xs => .A :: .C :: .C :: morph xs
  | .C :: xs => .A :: morph xs

private lemma scan_expand (xs : List Sym) : scan (expand xs) = expand (morph xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | A => simp [expand, morph, scan_blkA, ih]
    | B => simp [expand, morph, scan_blkB, List.append_assoc, ih]
    | C => simp [expand, morph, scan_blkC, ih]

private lemma word_succ (n : ℕ) : word (n + 1) = expand (morph^[n] [.A]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [word, ih, scan_expand]
    simp only [Function.iterate_succ_apply']

private lemma expand_length (xs : List Sym) :
    (expand xs).length = 3 * xs.count .A + 4 * xs.count .B + 2 * xs.count .C + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [expand, blkA, blkB, blkC, ih] <;> omega

private lemma morph_countA (xs : List Sym) :
    (morph xs).count .A = xs.count .B + xs.count .C := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [morph, ih] <;> omega

private lemma morph_countB (xs : List Sym) :
    (morph xs).count .B = xs.count .A := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [morph, ih]

private lemma morph_countC (xs : List Sym) :
    (morph xs).count .C = 2 * xs.count .B := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [morph, ih]
    omega

private lemma expand_morph3_length (xs : List Sym) :
    (expand (morph (morph (morph xs)))).length + 2 =
      (expand (morph xs)).length + 2 * (expand xs).length := by
  simp only [expand_length, morph_countA, morph_countB, morph_countC]
  omega

private lemma word_length_step (k : ℕ) :
    (word (k + 4)).length + 2 = (word (k + 2)).length + 2 * (word (k + 1)).length := by
  rw [word_succ (k + 3), word_succ (k + 1), word_succ k]
  simp only [Function.iterate_succ_apply']
  exact expand_morph3_length (morph^[k] [.A])

private lemma word_length_rec (k : ℕ) :
    (word (k + 5)).length =
      (word (k + 4)).length + (word (k + 3)).length + (word (k + 2)).length -
        2 * (word (k + 1)).length := by
  have h0 := word_length_step k
  have h1 : (word (k + 5)).length + 2 =
      (word (k + 3)).length + 2 * (word (k + 2)).length := word_length_step (k + 1)
  omega

private lemma main_aux : ∀ n : ℕ, (word n).length = a288523 n
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | n + 5 => by
    have h4 := main_aux (n + 4)
    have h3 := main_aux (n + 3)
    have h2 := main_aux (n + 2)
    have h1 := main_aux (n + 1)
    have hr := word_length_rec n
    simp only [a288523]
    omega

end OMA.P_oeis_a288520

theorem OMA.solution : type_of% @OMA.S_oeis_a288520.main := OMA.P_oeis_a288520.main_aux
