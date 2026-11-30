import OMAStatements.S_arxiv_2103_14106

open OMA.S_arxiv_2103_14106

private lemma hilbert_eq_choose (K : Type) [Field K] (n d : ℕ) :
    hilbert K n d = (n + d - 1).choose d := by
  classical
  let s : Set (Fin n →₀ ℕ) := {e | e.degree = d}
  let e : Sym (Fin n) d ≃ s := Sym.equivNatSum (Fin n) d
  let : Fintype s := Fintype.ofEquiv (Sym (Fin n) d) e
  unfold hilbert
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  change Module.finrank K (AddMonoidAlgebra.supported K K s) = _
  rw [(AddMonoidAlgebra.supportedEquivFinsupp (R := K) (S := K) s).finrank_eq, Module.finrank_finsupp_self,
    ← Fintype.card_congr e, Sym.card_sym_fin_eq_multichoose, Nat.multichoose_eq]

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_14106.main := by
  intro K _ n d hn _
  refine ⟨hilbert_eq_choose K n d, ?_⟩
  rw [hilbert_eq_choose]
  congr 1
  omega
