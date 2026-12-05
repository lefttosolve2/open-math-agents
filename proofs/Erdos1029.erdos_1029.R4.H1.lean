import OMAReductions.R_Erdos1029_erdos_1029_R4
import Mathlib

/-!
# Proof of Erdos1029.erdos_1029.R4.H1

Any self-complementary `K_k`-free graph `G` on `Fin n` is also `Gᶜ.CliqueFree k` (by transport
along the isomorphism `G ≃g Gᶜ`), hence `G.CliqueFree m ∧ Gᶜ.CliqueFree m` for every `m ≥ k`.
By Erdős–Szekeres finiteness (`Combinatorics.Diagonal.hasRamseyProperty_choose`), `diagonalRamsey m`
is attained by `sInf`, so no forcing order `≤ n` can exist, giving `n < diagonalRamsey m`.
-/

open SimpleGraph

namespace OMA.P_Erdos1029_erdos_1029_R4_H1

private lemma forcesClique_mono {n m k : ℕ} (hnm : n ≤ m)
    (hn : ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k)) :
    ∀ G : SimpleGraph (Fin m), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k) := by
  intro G hG
  let e : Fin n ↪ Fin m := Fin.castLEEmb hnm
  let H := G.comap e
  let f : H ↪g G := SimpleGraph.Embedding.comap e G
  exact hn H ⟨hG.1.comap f.isContained, hG.2.comap f.complEquiv.isContained⟩

private lemma forcesClique_choose (k : ℕ) :
    ∀ G : SimpleGraph (Fin ((k + k).choose k)), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k) := by
  classical
  intro G hG
  let c (s : Finset (Fin ((k + k).choose k))) : Bool :=
    decide (G.IsClique (s : Set _))
  rcases Combinatorics.Diagonal.hasRamseyProperty_choose k k c Finset.univ (by simp)
    with ⟨s, _, hs, hm⟩ | ⟨s, _, hs, hm⟩
  · apply hG.2 s
    refine ⟨?_, hs⟩
    intro x hx y hy hxy
    have hc := hm {x, y}
      (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)) (Finset.card_pair hxy)
    have hn : ¬ G.Adj x y := by simpa [c, hxy] using hc
    exact (G.compl_adj x y).2 ⟨hxy, hn⟩
  · apply hG.1 s
    refine ⟨?_, hs⟩
    intro x hx y hy hxy
    have hc := hm {x, y}
      (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)) (Finset.card_pair hxy)
    simpa [c, hxy] using hc

end OMA.P_Erdos1029_erdos_1029_R4_H1

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R4.H1 := by
  classical
  intro n k m hkm ⟨G, ⟨e⟩, hcf⟩
  have hcf_compl : Gᶜ.CliqueFree k := hcf.comap e.symm.toEmbedding.isContained
  have hG_m : G.CliqueFree m := hcf.mono hkm
  have hGc_m : Gᶜ.CliqueFree m := hcf_compl.mono hkm
  have heq : SimpleGraph.diagonalRamsey m =
      sInf {N | ∀ H : SimpleGraph (Fin N), ¬ (H.CliqueFree m ∧ Hᶜ.CliqueFree m)} := by
    simp only [SimpleGraph.diagonalRamsey, SimpleGraph.classicalRamsey, SimpleGraph.graphRamsey,
      not_and_or, SimpleGraph.not_cliqueFree_iff_top_isContained]
  have hmem : SimpleGraph.diagonalRamsey m ∈
      {N | ∀ H : SimpleGraph (Fin N), ¬ (H.CliqueFree m ∧ Hᶜ.CliqueFree m)} :=
    heq ▸ Nat.sInf_mem ⟨_, OMA.P_Erdos1029_erdos_1029_R4_H1.forcesClique_choose m⟩
  by_contra hle
  exact OMA.P_Erdos1029_erdos_1029_R4_H1.forcesClique_mono (not_lt.mp hle) hmem G ⟨hG_m, hGc_m⟩
