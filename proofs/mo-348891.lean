import OMAStatements.S_mo_348891
import Mathlib

/-!
Proof of mo-348891. Distance one is adjacency. If at least `n - 1` rows are queried, every pair
of distinct vertices contains a queried vertex, so the rows decide every adjacency. If at most
`n - 2` rows are queried, two unqueried vertices `a ≠ b` exist; deleting the edge `ab` from the
complete graph keeps it connected (through a third vertex, as `n ≥ 3`) and keeps distance one
from every queried vertex to every other vertex.
-/

open OMA.S_mo_348891

theorem OMA.solution : type_of% @OMA.S_mo_348891.main := by
  classical
  refine ⟨?_, ?_⟩
  · intro n G H queried _ _ hq hagree
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    have hone : u ∈ queried ∨ v ∈ queried := by
      by_contra hc
      push_neg at hc
      have hsub : queried ⊆ (Finset.univ.erase u).erase v := by
        intro w hw
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => hc.2 (h ▸ hw), fun h => hc.1 (h ▸ hw)⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (by simp [Ne.symm huv]), Finset.card_erase_of_mem
        (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
      have hn : 2 ≤ n := by
        have h1 : 1 < Fintype.card (Fin n) := Fintype.one_lt_card_iff.2 ⟨u, v, huv⟩
        have h2 : 1 < n := by simpa using h1
        omega
      omega
    rcases hone with hu | hv
    · rw [← SimpleGraph.dist_eq_one_iff_adj, ← SimpleGraph.dist_eq_one_iff_adj, hagree u hu v]
    · rw [G.adj_comm, H.adj_comm, ← SimpleGraph.dist_eq_one_iff_adj,
        ← SimpleGraph.dist_eq_one_iff_adj, hagree v hv u]
  · intro n queried hn hq
    have hcard : 2 ≤ (Finset.univ \ queried).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hcard
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at ha hb
    let H : SimpleGraph (Fin n) := (⊤ : SimpleGraph (Fin n)).deleteEdges {s(a, b)}
    have hadj : ∀ x y, H.Adj x y ↔ x ≠ y ∧ ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
      intro x y
      simp [H, SimpleGraph.deleteEdges_adj]
    obtain ⟨c, hca, hcb⟩ : ∃ c : Fin n, c ≠ a ∧ c ≠ b := by
      by_contra hc
      push_neg at hc
      have hsub : (Finset.univ : Finset (Fin n)) ⊆ {a, b} := by
        intro w _
        by_cases hw : w = a
        · simp [hw]
        · simp [hc w hw]
      have := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at this
      have := Finset.card_le_two (a := a) (b := b)
      omega
    refine ⟨H, ?_, ?_, ?_⟩
    · haveI : Nonempty (Fin n) := ⟨a⟩
      refine SimpleGraph.Connected.mk (fun x y => ?_)
      by_cases hxy : x = y
      · subst hxy; rfl
      by_cases h : H.Adj x y
      · exact h.reachable
      · have hxy' : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
          rw [hadj] at h; push_neg at h; tauto
        have h1 : H.Adj x c := by
          rw [hadj]; rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            refine ⟨by tauto, by tauto⟩
        have h2 : H.Adj c y := by
          rw [hadj]; rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            refine ⟨by tauto, by tauto⟩
        exact h1.reachable.trans h2.reachable
    · intro hH
      have : H.Adj a b := by rw [hH]; simpa using hab
      rw [hadj] at this
      tauto
    · intro u hu v
      have hua : u ≠ a := fun h => ha (h ▸ hu)
      have hub : u ≠ b := fun h => hb (h ▸ hu)
      by_cases huv : u = v
      · subst huv; simp
      · have h1 : (⊤ : SimpleGraph (Fin n)).dist u v = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.2 (by simpa using huv)
        have h2 : H.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.2 (by
          rw [hadj]; exact ⟨huv, by tauto⟩)
        rw [h1, h2]
