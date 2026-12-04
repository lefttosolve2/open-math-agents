import OMAStatements.S_arxiv_1912_10365

/-!
Zero-exponent counterexample to the exact formal root.

Background: Qibin Shen, Zero distribution of v-adic multiple zeta values over
F_q(t), International Journal of Number Theory18(1)(2022),131-139 (refereed).
https://doi.org/10.1142/S1793042122500105 ; https://arxiv.org/abs/1912.10365
Canonical statement: @marcusbuffett, PR#125371.

The witness is F2,v=X,r=3, all exponent residues zero. The finite-sum bound
is2, so the decreasing-degree triple sum is empty. Strictly positive integer
representatives are excluded from the trivial-zero classification. This is
about the exact formal zero-exponent edge, not a claim to resolve the intended
arithmetic classification with nonzero exponents. All argument/code here is
new; no external arithmetic theorem or other target proof is assumed.
-/

namespace OwnVadic
open OMA.S_arxiv_1912_10365 Polynomial

def zeros : Fin 3 → AdicExponent 2 (2^1) (X : Polynomial (ZMod 2)).natDegree :=
  fun _ => {
    rep := fun _ => 0
    reduced := by intro n; simp [modulus]
    compatible := by intro n; simp
  }

lemma not_negative (i : Fin 3) (m : ℕ) : ¬ isNegativeInteger (zeros i) m := by
  rintro ⟨hm, hrep⟩
  have he := hrep m
  have hlt : m < 2^m := m.lt_two_pow_self
  simp [zeros, modulus, Nat.mod_eq_of_lt hlt] at he
  omega

lemma not_trivial : ¬ trivialZero zeros := by
  rintro (⟨i,m,hi,_⟩ | ⟨i,j,mi,mj,_,hi,_⟩)
  · exact not_negative i m hi
  · exact not_negative i mi hi

lemma all_vanish : vanishes (X : Polynomial (ZMod 2)) zeros := by
  intro k
  refine ⟨0, ?_⟩
  intro n hn
  change (X : Polynomial (ZMod 2))^k ∣ integerValue X [0,0,0]
  simp [integerValue, nestedSum, Finset.sum_range_succ]

end OwnVadic

open OMA.S_arxiv_1912_10365 Polynomial OwnVadic
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1912_10365.main) := by
  intro h
  have hcard : Fintype.card (ZMod 2) = 2^1 := by norm_num
  have hzero := (h (ZMod 2) 2 1 Nat.prime_two (by decide) hcard
    X monic_X irreducible_X 3 (by decide) zeros).mp all_vanish
  rcases hzero with ⟨_,ht⟩ | ⟨hr,_⟩
  · exact not_trivial ht
  · norm_num at hr
