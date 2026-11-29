import OMAStatements.S_oeis_a247308
import Mathlib

/-!
OEIS A247308. `terms n` lists `a (n - 1), ..., a 0`, newest first, and has length `n`. From index 17
on, the next term is by definition the stated combination of the first 17 entries of that list,
which are `a (d + 16), ..., a d`.
-/

namespace OMA.A247308

open OMA.S_oeis_a247308

lemma length_terms (n : ℕ) : (terms n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (nextTerm (terms n) :: terms n).length = n + 1
    rw [List.length_cons, ih]

lemma getD_terms (n j : ℕ) : (terms (n + 1 + j)).getD j 0 = a n := by
  induction j with
  | zero =>
    show (nextTerm (terms n) :: terms n).getD 0 0 = a n
    rfl
  | succ j ih =>
    show (nextTerm (terms (n + 1 + j)) :: terms (n + 1 + j)).getD (j + 1) 0 = a n
    rw [List.getD_cons_succ]
    exact ih

lemma getD_at (d c j : ℕ) (h : c + j = 16) : (terms (d + 17)).getD j 0 = a (d + c) := by
  have e : d + 17 = d + c + 1 + j := by omega
  rw [e]
  exact getD_terms (d + c) j

end OMA.A247308

open OMA.S_oeis_a247308 OMA.A247308 in
theorem OMA.solution : type_of% @OMA.S_oeis_a247308.main := by
  intro d
  have hlen : ¬ (terms (d + 17)).length < 17 := by
    rw [length_terms]
    omega
  have h : a (d + 17) = 3 * (terms (d + 17)).getD 0 0 + 2 * (terms (d + 17)).getD 1 0
      + 7 * (terms (d + 17)).getD 2 0 + (terms (d + 17)).getD 3 0
      - 5 * (terms (d + 17)).getD 4 0 + 3 * (terms (d + 17)).getD 5 0
      - 2 * (terms (d + 17)).getD 6 0 - 18 * (terms (d + 17)).getD 7 0
      + 18 * (terms (d + 17)).getD 8 0 + 2 * (terms (d + 17)).getD 9 0
      - 3 * (terms (d + 17)).getD 10 0 + 5 * (terms (d + 17)).getD 11 0
      - (terms (d + 17)).getD 12 0 - 7 * (terms (d + 17)).getD 13 0
      - 2 * (terms (d + 17)).getD 14 0 - 3 * (terms (d + 17)).getD 15 0
      + (terms (d + 17)).getD 16 0 := by
    show nextTerm (terms (d + 17)) = _
    unfold nextTerm
    rw [if_neg hlen]
  rw [h, getD_at d 16 0 rfl, getD_at d 15 1 rfl, getD_at d 14 2 rfl, getD_at d 13 3 rfl,
    getD_at d 12 4 rfl, getD_at d 11 5 rfl, getD_at d 10 6 rfl, getD_at d 9 7 rfl,
    getD_at d 8 8 rfl, getD_at d 7 9 rfl, getD_at d 6 10 rfl, getD_at d 5 11 rfl,
    getD_at d 4 12 rfl, getD_at d 3 13 rfl, getD_at d 2 14 rfl, getD_at d 1 15 rfl,
    getD_at d 0 16 rfl]
  rfl
