import OMAStatements.S_arxiv_2103_14106
import Mathlib

lemma OMA.hilbert_eq (K : Type) [Field K] (n d : ℕ) :
    OMA.S_arxiv_2103_14106.hilbert K n d = (n + d - 1).choose d := by
  unfold OMA.S_arxiv_2103_14106.hilbert
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported]
  have hs : {e : Fin n →₀ ℕ | e.degree = d} =
      ↑((Finset.univ : Finset (Fin n)).finsuppAntidiag d) := by
    ext e
    simp [Finsupp.degree_eq_sum]
  have h := Module.finrank_eq_nat_card_basis
    (MvPolynomial.basisRestrictSupport K {e : Fin n →₀ ℕ | e.degree = d})
  refine h.trans ?_
  rw [hs, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Finset.card_finsuppAntidiag_nat_eq_choose]
  simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_14106.main := by
  intro K _ n d hn hd
  refine ⟨OMA.hilbert_eq K n d, ?_⟩
  rw [OMA.hilbert_eq]
  have e : n + (d + 1) - 1 = n + d - 1 + 1 := by omega
  rw [e]
