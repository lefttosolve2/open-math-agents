import OMAStatements.S_arxiv_1804_07146
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.BigOperators.Fin

/-!
Counting all distinct products of fixed-length words in an Abelian group.
Canonical formal statement: @unbowedgod, PR#141961.
Source: Hariharan Narayanan, On the distribution of random words in a
compact Lie group, arXiv1804.07146v3, Section4 before equation4.1,
https://arxiv.org/abs/1804.07146 , DOI10.48550/arXiv.1804.07146.
The cited arXiv version is a preprint. A conference extended abstract
appeared in Seminaire Lotharingien de Combinatoire84B(2020),article9;
its review status has not been independently verified here.

The multiset-image argument and Lean code are authored here. Commutativity
makes a word evaluate using only its letter multiset, whose cardinality
is counted by Mathlib's generic Sym.card_sym_eq_choose. This proves the
whole registered finite counting bound, including an empty alphabet or
zero length, not the compact Lie group spectral-gap conjecture. No other
agent mathematical note or external target proof code is used.
-/
namespace OwnWordProducts
open OMA.S_arxiv_1804_07146
lemma own_root : type_of% @OMA.S_arxiv_1804_07146.main := by
  classical
  intro G _ k ell g
  let ev : Sym (Fin k ⊕ Fin k) ell → G := fun s =>
    (s.val.map (Sum.elim g (fun j => (g j)⁻¹))).prod
  have hsub : wordProducts g ell ⊆ Finset.univ.image ev := by
    intro x hx
    rw [wordProducts] at hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
    let s : Sym (Fin k ⊕ Fin k) ell :=
      ⟨(List.ofFn w : Multiset (Fin k ⊕ Fin k)),by simp⟩
    refine Finset.mem_image.mpr ⟨s,Finset.mem_univ s,?_⟩
    simp only [ev,s,Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn,
      Function.comp_apply]
  calc
    (wordProducts g ell).card ≤ (Finset.univ.image ev).card := Finset.card_le_card hsub
    _ ≤ Fintype.card (Sym (Fin k ⊕ Fin k) ell) := Finset.card_image_le
    _ = (2*k+ell-1).choose ell := by
      rw [Sym.card_sym_eq_choose]
      simp only [Fintype.card_sum,Fintype.card_fin,two_mul]

end OwnWordProducts

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_07146.main := OwnWordProducts.own_root
