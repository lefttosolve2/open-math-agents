import OMAReductions.R_Erdos552_erdos_552_parts_ii_R4
import Mathlib

/-!
# Proof of Erdos552.erdos_552.parts.ii.R4.H1

Proves the handshaking and complement-star Ramsey upper-bound bridge:
if `n + d = N`, `1 ≤ n`, and every `C₄`-free graph `G` on `Fin N` has
`2 * G.edgeFinset.card < N * d`, then `R(C₄, K_{1,n}) ≤ N`.

Proof:
1. By `SimpleGraph.sum_degrees_eq_twice_card_edges`, `∑ v, G.degree v = 2 * G.edgeFinset.card < N * d`.
2. Hence there exists a vertex `v : Fin N` with `G.degree v < d`.
3. The set `S = (Finset.univ.erase v) \ G.neighborFinset v` of non-neighbors of `v` has
   cardinality at least `(N - 1) - (d - 1) = N - d = n`.
4. Choosing an `n`-element subset `T ⊆ S` with an equivalence `e : Fin n ≃ T` gives an
   explicit graph embedding `completeBipartiteGraph (Fin 1) (Fin n) ↪g Gᶜ`, sending the
   star center `Sum.inl 0` to `v` and leaf `Sum.inr j` to `e j`.
-/

open SimpleGraph Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos552_erdos_552_parts_ii_R4.H1 := by
  classical
  unfold OMA.R_Erdos552_erdos_552_parts_ii_R4.H1
  intro N n d hnd hn hbound
  apply Nat.sInf_le
  intro G
  by_cases hc4 : (cycleGraph 4).IsContained G
  · exact Or.inl hc4
  · right
    have hedge : 2 * G.edgeFinset.card < N * d := hbound G hc4
    have hdeg_sum : ∑ v : Fin N, G.degree v < N * d := by
      rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
      exact hedge
    have hlow : ∃ v : Fin N, G.degree v < d := by
      by_contra h
      push Not at h
      have hge : N * d ≤ ∑ v : Fin N, G.degree v := by
        calc N * d = ∑ _v : Fin N, d := by simp
          _ ≤ ∑ v : Fin N, G.degree v := Finset.sum_le_sum fun v _ => h v
      omega
    obtain ⟨v, hv⟩ := hlow
    let S : Finset (Fin N) := (Finset.univ.erase v) \ G.neighborFinset v
    have hS_card : n ≤ S.card := by
      have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
        intro u hu
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v u).mp hu)).symm, Finset.mem_univ u⟩
      have hcard_eq : S.card = (Finset.univ.erase v).card - (G.neighborFinset v).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
      have herase : (Finset.univ.erase v).card = N - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      rw [hcard_eq, herase, SimpleGraph.card_neighborFinset_eq_degree]
      omega
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS_card
    have hcard_eq : Fintype.card (Fin n) = Fintype.card T := by
      simp [Fintype.card_coe, hTcard]
    let e : Fin n ≃ T := Fintype.equivOfCardEq hcard_eq
    have hv_not_T : ∀ j : Fin n, (e j : Fin N) ≠ v := by
      intro j
      have hm := hTS (e j).property
      exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).1
    have hv_nonadj : ∀ j : Fin n, ¬ G.Adj v (e j) := by
      intro j
      have hm := hTS (e j).property
      have hnot := (Finset.mem_sdiff.mp hm).2
      exact fun hadj => hnot ((G.mem_neighborFinset v (e j)).mpr hadj)
    refine ⟨{
      toHom := {
        toFun := fun x => match x with
          | Sum.inl _ => v
          | Sum.inr j => (e j).val
        map_rel' := by
          intro x y hxy
          cases x with
          | inl a =>
            cases y with
            | inl b => simp [completeBipartiteGraph] at hxy
            | inr j =>
              exact ⟨(hv_not_T j).symm, hv_nonadj j⟩
          | inr i =>
            cases y with
            | inl b =>
              exact ⟨hv_not_T i, fun hadj => hv_nonadj i hadj.symm⟩
            | inr j => simp [completeBipartiteGraph] at hxy
      }
      injective' := by
        intro x y hxy
        cases x with
        | inl a =>
          cases y with
          | inl b => exact congrArg Sum.inl (Subsingleton.elim a b)
          | inr j => exact absurd hxy.symm (hv_not_T j)
        | inr i =>
          cases y with
          | inl b => exact absurd hxy (hv_not_T i)
          | inr j =>
            have : e i = e j := Subtype.ext hxy
            exact congrArg Sum.inr (e.injective this)
    }⟩
