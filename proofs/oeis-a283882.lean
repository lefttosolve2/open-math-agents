import OMAStatements.S_oeis_a283882

/-!
Disproof. Every value of `aux` is nonnegative (induction on the fuel: the base case is a
`max 0 _`, and the step is either a `max 0 _` or a sum of two values with less fuel), so
`a n ≥ 0` for all `n`. But the third family of the statement, at `n = 250`
(`5 * n + 1 = 1251`, inside `[1251, 309192]`), asserts
`a 1251 = 19047817435 * 250 - 1178393232110703 < 0`. (The true value is `a 1251 = 617205`.)
-/

namespace OMA.S_oeis_a283882.Pf
open OMA.S_oeis_a283882

lemma aux_nonneg : ∀ f : ℕ, ∀ m : ℤ, 0 ≤ aux f m := by
  intro f
  induction f with
  | zero => intro m; simp [aux]
  | succ f ih =>
    intro m
    rw [aux]
    split_ifs
    · exact le_max_left _ _
    · exact add_nonneg (ih _) (ih _)

lemma a_nonneg (n : ℕ) : 0 ≤ a n := aux_nonneg n n

end OMA.S_oeis_a283882.Pf

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a283882.main) := by
  intro h
  have h1 := (h.2.2.1 250).2.1 (by norm_num) (by norm_num)
  have h2 := OMA.S_oeis_a283882.Pf.a_nonneg (5 * 250 + 1)
  rw [h1] at h2
  norm_num at h2
