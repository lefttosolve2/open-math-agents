import OMAStatements.S_oeis_a049828

-- Problem: A049828 (the Euclidean algorithm on (n, n) has remainder sum 0)
-- Credit: @dashu-code

namespace A49828

open OMA.S_oeis_a049828

lemma aux_zero (f a : ℕ) : euclAux f a 0 = 0 := by
  cases f with
  | zero => rfl
  | succ g => simp [euclAux]

end A49828

theorem OMA.solution : type_of% @OMA.S_oeis_a049828.main := by
  intro n
  cases n with
  | zero => rfl
  | succ k =>
    show OMA.S_oeis_a049828.eucl (k + 1) (k + 1) = 0
    simp only [OMA.S_oeis_a049828.eucl]
    simp only [OMA.S_oeis_a049828.euclAux]
    simp only [Nat.succ_ne_zero, if_false, Nat.mod_self, Nat.zero_add]
    exact A49828.aux_zero k (k + 1)
