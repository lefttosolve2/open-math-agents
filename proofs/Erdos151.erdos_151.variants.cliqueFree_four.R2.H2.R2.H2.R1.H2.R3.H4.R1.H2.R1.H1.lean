import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R1

/-!
In any simple graph, replacing two independent anchors by a residual set in the
neighborhood of one anchor gives a set avoiding every nontrivial maximal clique.
The cardinalities are arbitrary. The eleven-anchor, five-residual configuration
from the order-67 research is one specialization.

Only definitions and checked graph lemmas from the merged upstream reduction
are used. No finite replay, packing floor, or Ramsey catalogue is assumed.
-/

open Finset SimpleGraph

namespace Erdos151

/-- Delete the two anchors supporting all cross edges and insert their residual.
A nontrivial clique in this union lies entirely in the residual, where it can
be extended by the first deleted anchor and therefore cannot be maximal. -/
theorem two_anchor_exchange_free {n : ℕ} {G : SimpleGraph (Fin n)}
    {I R : Finset (Fin n)} {u v : Fin n}
    (hI : G.IsIndepSet (I : Set (Fin n)))
    (hlink : ∀ r ∈ R, G.Adj u r)
    (hsupport : ∀ a ∈ I, ∀ r ∈ R, G.Adj a r → a = u ∨ a = v) :
    ∀ K, G.IsBigMaximalClique K → ¬ K ⊆ ((I.erase u).erase v) ∪ R := by
  classical
  let A := (I.erase u).erase v
  have hAsub : A ⊆ I := (erase_subset v _).trans (erase_subset u I)
  have hcross : ∀ a ∈ A, ∀ r ∈ R, ¬ G.Adj a r := by
    intro a ha r hr har
    have hau : a ≠ u := (mem_erase.mp (mem_erase.mp ha).2).1
    have hav : a ≠ v := (mem_erase.mp ha).1
    rcases hsupport a (hAsub ha) r hr har with h | h
    · exact hau h
    · exact hav h
  have noAdj {a b : Fin n} (ha : a ∈ A) (hb : b ∈ A ∪ R) : ¬ G.Adj a b := by
    intro hab
    rcases mem_union.mp hb with hb | hb
    · exact hI (hAsub ha) (hAsub hb) hab.ne hab
    · exact hcross a ha b hb hab
  intro K hK hsub
  apply Pack_FullNeighborhood_Threshold13Support_free_of_neighbor_subset hlink K hK
  intro a haK
  by_contra haR
  have haA : a ∈ A := (mem_union.mp (hsub haK)).resolve_right haR
  obtain ⟨b, c, hb, hc, hbc⟩ := Finset.one_lt_card_iff.mp hK.2
  by_cases hab : a = b
  · subst b
    exact noAdj haA (hsub hc) (hK.1.1 haK hc hbc)
  · exact noAdj haA (hsub hb) (hK.1.1 haK hb hab)

/-- The exchange loses exactly the two distinct anchors. -/
theorem two_anchor_exchange_card {n : ℕ} {I R : Finset (Fin n)} {u v : Fin n}
    (hu : u ∈ I) (hv : v ∈ I) (hne : u ≠ v) (hIR : Disjoint I R) :
    (((I.erase u).erase v) ∪ R).card + 2 = I.card + R.card := by
  classical
  have hv' : v ∈ I.erase u := mem_erase.mpr ⟨hne.symm, hv⟩
  have hAsub : (I.erase u).erase v ⊆ I :=
    (erase_subset v _).trans (erase_subset u I)
  have hcard : 0 < (I.erase u).card := card_pos.mpr ⟨v, hv'⟩
  rw [card_erase_of_mem hu] at hcard
  rw [card_union_of_disjoint (hIR.mono_left hAsub),
    card_erase_of_mem hv', card_erase_of_mem hu]
  omega

/-- Any two-anchor exchange of sufficient size proves the required transversal
bound, independently of the ambient order and of the Ramsey threshold. -/
theorem two_anchor_exchange_transversal_le {n k : ℕ} {G : SimpleGraph (Fin n)}
    {I R : Finset (Fin n)} {u v : Fin n}
    (hI : G.IsIndepSet (I : Set (Fin n)))
    (hu : u ∈ I) (hv : v ∈ I) (hne : u ≠ v) (hIR : Disjoint I R)
    (hlink : ∀ r ∈ R, G.Adj u r)
    (hsupport : ∀ a ∈ I, ∀ r ∈ R, G.Adj a r → a = u ∨ a = v)
    (hsize : k + 2 ≤ I.card + R.card) :
    G.cliqueTransversalNumber ≤ n - k := by
  apply Pack_FullNeighborhood_Threshold13Support_transversal_le_of_free G
    (((I.erase u).erase v) ∪ R)
  · have hcard := two_anchor_exchange_card hu hv hne hIR
    omega
  · exact two_anchor_exchange_free hI hlink hsupport

/-- The eleven-anchor terminal is the cardinality-eleven and cardinality-five
instance of the general exchange. -/
theorem eleven_anchor_five_residual_transversal_le {n : ℕ} {G : SimpleGraph (Fin n)}
    {I R : Finset (Fin n)} {u v : Fin n}
    (hI : G.IsIndepSet (I : Set (Fin n)))
    (hIcard : I.card = 11) (hRcard : R.card = 5)
    (hu : u ∈ I) (hv : v ∈ I) (hne : u ≠ v) (hIR : Disjoint I R)
    (hlink : ∀ r ∈ R, G.Adj u r)
    (hsupport : ∀ a ∈ I, ∀ r ∈ R, G.Adj a r → a = u ∨ a = v) :
    G.cliqueTransversalNumber ≤ n - 14 := by
  exact two_anchor_exchange_transversal_le hI hu hv hne hIR hlink hsupport (by omega)

end Erdos151

theorem OMA.solution :
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R1.H1 := by
  intro n k G I R u v hI hu hv hne hIR hlink hsupport hsize
  exact Erdos151.two_anchor_exchange_transversal_le hI hu hv hne hIR hlink hsupport hsize
