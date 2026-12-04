import OMAStatements.S_arxiv_2103_14106

open OMA.S_arxiv_2103_14106

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_14106.main := by
  intro K _ n d hn hd
  have key : ∀ e, hilbert K n e = (n + e - 1).choose e := by
    intro e
    unfold hilbert
    rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
    have hS : {f : Fin n →₀ ℕ | Finsupp.degree f = e} =
        ↑((Finset.univ : Finset (Fin n)).finsuppAntidiag e) := by
      ext f
      simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
    rw [hS, LinearEquiv.finrank_eq (AddMonoidAlgebra.supportedEquivFinsupp _), Module.finrank_finsupp_self]
    simp [Finset.card_finsuppAntidiag_nat_eq_choose]
  refine ⟨key d, ?_⟩
  rw [key]
  congr 1
  omega
