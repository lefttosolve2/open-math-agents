import OMAStatements.S_mo_188609
import Mathlib

-- Problem mo-188609: the finite core theory of graphs fails for infinite κ.
-- Counterexample (from a comment by Eric Wofsey on the question): the complete graph K on ℕ.
-- Every homomorphism out of K is injective, so K has the smallest cardinality in its class.
-- (2) fails: n ↦ n + 1 is an endomorphism of K that is not surjective.
-- (1) fails: K and the graph K' on ℕ in which 0 is isolated and all other vertices are pairwise
-- adjacent are both of smallest cardinality in the class of K, but they are not isomorphic (K' has
-- an isolated vertex and K has none).

namespace OMA.P_mo_188609

open OMA.S_mo_188609

def Kn : Gr ℕ := ⟨Set.univ, ⊤⟩

def Kiso : Gr ℕ :=
  ⟨Set.univ, SimpleGraph.fromRel fun a b : (Set.univ : Set ℕ) => a.1 ≠ 0 ∧ b.1 ≠ 0⟩

def succV (v : (Set.univ : Set ℕ)) : (Set.univ : Set ℕ) := ⟨v.1 + 1, Set.mem_univ _⟩

theorem succV_ne {v w : (Set.univ : Set ℕ)} (h : v ≠ w) : succV v ≠ succV w := by
  intro h'
  apply h
  apply Subtype.ext
  have := congrArg Subtype.val h'
  simpa [succV] using this

def shiftK : Kn.G →g Kn.G where
  toFun := succV
  map_rel' := by
    intro v w h
    exact (SimpleGraph.top_adj _ _).mpr (succV_ne ((SimpleGraph.top_adj _ _).mp h))

def toIso : Kn.G →g Kiso.G where
  toFun := succV
  map_rel' := by
    intro v w h
    refine (SimpleGraph.fromRel_adj _ _ _).mpr ?_
    exact ⟨succV_ne ((SimpleGraph.top_adj _ _).mp h), Or.inl ⟨by simp [succV], by simp [succV]⟩⟩

def fromIso : Kiso.G →g Kn.G where
  toFun := id
  map_rel' := by
    intro v w h
    exact (SimpleGraph.top_adj _ _).mpr ((SimpleGraph.fromRel_adj _ _ _).mp h).1

theorem card_le (D : Gr ℕ) (f : Kn.G →g D.G) : Cardinal.mk Kn.V ≤ Cardinal.mk D.V :=
  Cardinal.mk_le_of_injective f.injective_of_top_hom

theorem Kn_smallest : IsSmallest Kn Kn :=
  ⟨⟨⟨SimpleGraph.Hom.id⟩, ⟨SimpleGraph.Hom.id⟩⟩, fun D hD => card_le D hD.2.some⟩

theorem Kiso_smallest : IsSmallest Kiso Kn :=
  ⟨⟨⟨fromIso⟩, ⟨toIso⟩⟩, fun D hD => card_le D hD.2.some⟩

theorem not_stmt2 : ¬ Statement2 ℕ := by
  intro h
  obtain ⟨a, ha⟩ := (h Kn Kn_smallest shiftK).2 ⟨0, Set.mem_univ _⟩
  have h0 : a.1 + 1 = 0 := congrArg Subtype.val ha
  omega

theorem not_stmt1 : ¬ Statement1 ℕ := by
  intro h
  obtain ⟨C, -, huniq⟩ := h Kn
  obtain ⟨e1⟩ := huniq Kn Kn_smallest
  obtain ⟨e2⟩ := huniq Kiso Kiso_smallest
  let e : Kn.G ≃g Kiso.G := e1.trans e2.symm
  let z : (Set.univ : Set ℕ) := ⟨0, Set.mem_univ _⟩
  let v := e.symm z
  have hne : v ≠ succV v := by
    intro hv
    have := congrArg Subtype.val hv
    simp [succV] at this
  have hadj : Kn.G.Adj v (succV v) := (SimpleGraph.top_adj _ _).mpr hne
  have h2 := e.map_rel_iff.mpr hadj
  rw [show e v = z from e.apply_symm_apply z] at h2
  have := ((SimpleGraph.fromRel_adj _ _ _).mp h2).2
  simp [z] at this

end OMA.P_mo_188609

theorem OMA.solution : type_of% @OMA.S_mo_188609.main :=
  ⟨fun h => OMA.P_mo_188609.not_stmt1 (h ℕ), fun h => OMA.P_mo_188609.not_stmt2 (h ℕ)⟩
