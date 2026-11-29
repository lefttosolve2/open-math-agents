import OMAStatements.S_oeis_a267447
import Mathlib

/-!
Rule 129 is the bitwise complement of Rule 126 (`129 = 255 - 126`), and Rule 126 only checks
whether its three inputs are all equal, so it is unchanged when every input is complemented.
Hence after one step the two automata are complementary, and they stay complementary:
`cell 129 t i = !cell 126 t i` for every `t ≥ 1`. So the OFF cells of Rule 129 are exactly the
ON cells of Rule 126.
-/

namespace OMA.P267447

open OMA.S_oeis_a267447

lemma out_first (l c r : Bool) : ruleOut 129 l c r = !ruleOut 126 l c r := by
  cases l <;> cases c <;> cases r <;> decide

lemma out_step (l c r : Bool) : ruleOut 129 (!l) (!c) (!r) = !ruleOut 126 l c r := by
  cases l <;> cases c <;> cases r <;> decide

lemma cell_compl (t : ℕ) : ∀ i : ℤ, cell 129 (t + 1) i = !cell 126 (t + 1) i := by
  induction t with
  | zero =>
    intro i
    simp only [cell]
    exact out_first _ _ _
  | succ t ih =>
    intro i
    have h1 : cell 129 (t + 1 + 1) i =
        ruleOut 129 (cell 129 (t + 1) (i - 1)) (cell 129 (t + 1) i) (cell 129 (t + 1) (i + 1)) :=
      rfl
    have h2 : cell 126 (t + 1 + 1) i =
        ruleOut 126 (cell 126 (t + 1) (i - 1)) (cell 126 (t + 1) i) (cell 126 (t + 1) (i + 1)) :=
      rfl
    rw [h1, h2, ih (i - 1), ih i, ih (i + 1)]
    exact out_step _ _ _

end OMA.P267447

open OMA.S_oeis_a267447 OMA.P267447 in
theorem OMA.solution : type_of% @OMA.S_oeis_a267447.main := by
  intro n hn
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  unfold a A071051 offCount onCount
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cell_compl t]
  cases cell 126 (t + 1) ((j : ℤ) - ((t + 1 : ℕ) : ℤ)) <;> rfl
