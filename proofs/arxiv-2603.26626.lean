import OMAStatements.S_arxiv_2603_26626
import Mathlib

/-!
The first identity is a free-group computation; the second follows by induction on `n`, writing
`a ^ (n + 1) = a ^ n * a` and applying the first identity.
-/

open OMA.S_arxiv_2603_26626

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_26626.main := by
  intro G _ n a b c hn
  clear hn
  have h1 : ∀ x y : G, gcomm (x * y) c = gconj x (gcomm y c) * gcomm x c := by
    intro x y
    simp only [gcomm, gconj]
    group
  refine ⟨h1 a b, ?_⟩
  induction n with
  | zero => simp [gcomm, gconj]
  | succ n ih =>
    rw [pow_succ, h1, ih, List.range_succ]
    simp
