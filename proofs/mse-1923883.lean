import OMAStatements.S_mse_1923883
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1923883.main := by
  have r3 : ∀ x : ZMod 3, ¬ x ^ 2 + 1 = 0 := by decide
  have r5 : (2 : ZMod 5) ^ 2 + 1 = 0 := by decide
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  constructor
  · have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 3)).natDegree = 2 := by compute_degree!
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [hdeg]
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro x
      simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      exact r3 x
  · intro hirr
    have hr : (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 5)).IsRoot 2 := by
      simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      exact r5
    have hd := Polynomial.degree_eq_one_of_irreducible_of_root hirr hr
    have hd1 := Polynomial.natDegree_eq_of_degree_eq_some (n := 1) hd
    have h2 : (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 5)).natDegree = 2 := by compute_degree!
    omega
