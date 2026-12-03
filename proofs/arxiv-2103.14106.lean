import OMAStatements.S_arxiv_2103_14106

open OMA.S_arxiv_2103_14106

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_14106.main := by
  classical
  intro K _ n d hn _
  have h (k : ℕ) : hilbert K n k = (n+k-1).choose k := by
    unfold hilbert
    rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
    let S : Set (Fin n →₀ ℕ) := {f | f.degree = k}
    let e : Sym (Fin n) k ≃ S := (Sym.equivNatSum (Fin n) k).trans
      (Equiv.subtypeEquivRight fun f => by rfl)
    letI : Fintype S := Fintype.ofEquiv _ e
    change Module.finrank K (AddMonoidAlgebra.supported K K S) = _
    rw [LinearEquiv.finrank_eq (AddMonoidAlgebra.supportedEquivFinsupp (R := K) (S := K) S),
      Module.finrank_finsupp_self, ← Fintype.card_congr e, Sym.card_sym_eq_choose, Fintype.card_fin]
  refine ⟨h d,?_⟩
  convert h (d+1) using 2 <;> omega
