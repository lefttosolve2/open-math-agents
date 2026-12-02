import OMAStatements.S_arxiv_1912_10365
import Mathlib

namespace OMA.S_arxiv_1912_10365

private def zeroExp : AdicExponent 2 (2 ^ 1) (Polynomial.X : Polynomial (ZMod 2)).natDegree where
  rep := fun _ => 0
  reduced := fun n => by
    simp [modulus, Polynomial.natDegree_X]
  compatible := fun _ => by simp

private lemma not_isNeg_zeroExp (m : ℕ) : ¬ isNegativeInteger zeroExp m := by
  rintro ⟨hm, hrep⟩
  have h1 := hrep m
  have hmod : modulus 2 (2 ^ 1) (Polynomial.X : Polynomial (ZMod 2)).natDegree m = 2 ^ m := by
    simp [modulus, Polynomial.natDegree_X]
  rw [hmod, Nat.mod_eq_of_lt (Nat.lt_two_pow_self)] at h1
  exact hm.ne h1

private lemma vanishes_zeroExp3 :
    vanishes (Polynomial.X : Polynomial (ZMod 2)) (fun _ : Fin 3 => zeroExp) := by
  intro k
  refine ⟨0, fun n _ => ?_⟩
  have hlist : (List.ofFn fun _ : Fin 3 => zeroExp.rep n) = [0, 0, 0] := by
    simp [List.ofFn_succ, zeroExp]
  rw [hlist]
  have hval : integerValue (Polynomial.X : Polynomial (ZMod 2)) [0, 0, 0] = 0 := by
    simp [integerValue, Polynomial.natDegree_X, nestedSum, Finset.sum_range_succ]
  rw [hval]
  exact dvd_zero _

end OMA.S_arxiv_1912_10365

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1912_10365.main) := by
  intro H
  have h2 : Nat.Prime 2 := Nat.prime_two
  have : Fact (Nat.Prime 2) := ⟨h2⟩
  have h := H (ZMod 2) 2 1 h2 (by omega) (by simp [ZMod.card])
    (Polynomial.X : Polynomial (ZMod 2)) Polynomial.monic_X Polynomial.irreducible_X
    3 (by omega) (fun _ : Fin 3 => OMA.S_arxiv_1912_10365.zeroExp)
  rcases h.mp OMA.S_arxiv_1912_10365.vanishes_zeroExp3 with ⟨_, htz⟩ | ⟨h31, _⟩
  · rcases htz with ⟨i, m, hneg, _⟩ | ⟨i, j, mi, mj, _, hneg, _⟩
    · exact OMA.S_arxiv_1912_10365.not_isNeg_zeroExp m hneg
    · exact OMA.S_arxiv_1912_10365.not_isNeg_zeroExp mi hneg
  · omega
