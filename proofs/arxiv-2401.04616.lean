import OMAStatements.S_arxiv_2401_04616

/-!
The complete finite Laurent-monomial identity, by exponent cancellation.
Canonical statement: @unbowedgod, PR#141279.
Source: Christof Geiss, David Hernandez and Bernard Leclerc,
Representations of shifted quantum affine algebras and cluster algebras I:
The simply-laced case, Proceedings of the London Mathematical Society
129(3)(2024),e12630 (refereed), DOIhttps://doi.org/10.1112/plms.12630 ,
https://arxiv.org/abs/2401.04616 , Lemma5.1.

The code is newly authored from the additive definitions and finite-sum
group laws, with no other agent mathematical note or external target code.
This proves the registered monomial identity for arbitrary finite simple
graphs, not the cluster-monomial simplicity conjecture or a Grothendieck
ring isomorphism theorem. The infinite-order hypothesis is retained in
the target but is not needed for this cancellation identity.
-/
open OMA.S_arxiv_2401_04616
theorem OMA.solution : type_of% @OMA.S_arxiv_2401_04616.main := by
  intro I _ G _ q a _ i
  simp only [rootMonomial,y,tildePsi,simpleRoot]
  norm_num only
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  abel
