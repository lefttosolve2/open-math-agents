import OMAStatements.S_mo_439056
import Mathlib

/-!
The statement is false. Take two vertices with an arc in each direction between them. The whole
vertex set is not two-strong: the only path from one vertex to the other is the direct arc, so
there are no two distinct paths. Hence every block is a single vertex, no vertex lies in two
blocks, and the block-cut graph has two blocks and no edges, so it is not connected.
-/

open OMA.S_mo_439056 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439056.main) := by
  intro h
  let G : Digraph Bool := ⟨fun a b => a ≠ b⟩
  have hirr : Std.Irrefl G.Adj := ⟨fun _ ha => ha rfl⟩
  have hconn : ∀ s t, Relation.ReflTransGen G.Adj s t := by
    intro s t
    by_cases hst : s = t
    · subst hst
      exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single hst
  have hTree := h Bool G hirr hconn
  have key : ∀ r : List Bool, (false :: (r ++ [true])).Nodup → r = [] := by
    intro r hr
    rcases r with _ | ⟨a, r⟩
    · rfl
    · exfalso
      cases a <;> simp at hr
  have hL0 : ∀ C : Set Bool, false ∈ C → true ∈ C → ¬ TwoStrong G C := by
    intro C hf ht hT
    obtain ⟨p, q, hpq, -, hp, hq⟩ := hT false hf true ht (by decide)
    have hp1 : (false :: (p ++ [true])).Nodup := hp.1
    have hq1 : (false :: (q ++ [true])).Nodup := hq.1
    exact hpq ((key p hp1).trans (key q hq1).symm)
  have hL : ∀ C : Set Bool, ∀ v w : Bool, v ∈ C → w ∈ C → w ≠ v → ¬ TwoStrong G C := by
    intro C v w hv hw hne
    have hft : false ∈ C ∧ true ∈ C := by
      cases v <;> cases w
      · exact absurd rfl hne
      · exact ⟨hv, hw⟩
      · exact ⟨hw, hv⟩
      · exact absurd rfl hne
    exact hL0 C hft.1 hft.2
  have hS : ∀ B : Set Bool, IsBlock G B → ∀ v ∈ B, ∀ w ∈ B, w = v := by
    intro B hB v hv w hw
    by_contra hne
    exact hL B v w hv hw hne hB.2.1
  have hNS : ∀ v, ¬ IsShared G v := by
    rintro v ⟨B, C, hB, hC, hBC, hvB, hvC⟩
    apply hBC
    ext w
    constructor
    · intro hw
      rw [hS B hB v hvB w hw]
      exact hvC
    · intro hw
      rw [hS C hC v hvC w hw]
      exact hvB
  have hBl : ∀ v : Bool, IsBlock G {v} := by
    intro v
    refine ⟨⟨v, rfl⟩, ?_, ?_⟩
    · intro s hs t ht hst
      exact absurd ((Set.mem_singleton_iff.mp hs).trans (Set.mem_singleton_iff.mp ht).symm) hst
    · intro C hvC hC w hw
      rw [Set.mem_singleton_iff]
      by_contra hne
      exact hL C v w (hvC (Set.mem_singleton v)) hw hne hC
  have hadj : ∀ x y, ¬ (blockCutGraph G).Adj x y := by
    intro x y
    cases x with
    | inl B =>
      cases y with
      | inl C => intro hxy; exact hxy
      | inr v => intro _; exact hNS v.1 v.2
    | inr v => intro _; exact hNS v.1 v.2
  have heq : ∀ x y, (blockCutGraph G).Reachable x y → x = y := by
    rintro x y ⟨w⟩
    cases w with
    | nil => rfl
    | cons hxy _ => exact absurd hxy (hadj _ _)
  have hxy := heq (Sum.inl ⟨{false}, hBl false⟩) (Sum.inl ⟨{true}, hBl true⟩)
    (hTree.connected.preconnected _ _)
  have h1 : ({false} : Set Bool) = {true} := congrArg Subtype.val (Sum.inl_injective hxy)
  have h2 : false ∈ ({true} : Set Bool) := h1 ▸ Set.mem_singleton false
  exact absurd (Set.mem_singleton_iff.mp h2) (by decide)
