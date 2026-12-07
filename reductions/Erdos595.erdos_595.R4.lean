import FormalConjectures.ErdosProblems.«595»
import Mathlib

/-!
# Countable edge-coloring Ramsey-arrow reduction for Erdős Problem 595

Reduces Erdős–Hajnal Problem 595 (existence of an infinite `K₄`-free graph that is
not a countable union of triangle-free graphs) directly to the Ramsey arrow formulation
`G → (K₃)^2_{ℵ₀}` with no `Infinite V` hypothesis and no `⨆ i, H i` decomposition:
- `H1`: Countable edge-coloring equivalence and automatic infiniteness — for any
  graph `G : SimpleGraph V` (in any universe `Type u`), if every countable edge coloring
  `c : Sym2 V → ℕ` produces a monochromatic triangle in `G`, then `Infinite V` holds
  automatically and `¬ IsCountableUnionOfTriangleFree G`. (Provable: a finite vertex
  set has finitely many edges, which can be colored injectively by `ℕ` with no
  monochromatic triangle.)
- `H2`: Open Erdős–Hajnal Ramsey-arrow core — existence of a `K₄`-free graph
  `G : SimpleGraph V` (`V : Type`) such that every `c : Sym2 V → ℕ` yields a
  monochromatic triangle in `G`.
-/

namespace OMA.R_Erdos595_erdos_595_R4

open SimpleGraph

/-- Countable edge-coloring Ramsey-arrow equivalence and automatic infiniteness (provable). -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V),
    (∀ c : Sym2 V → ℕ, ∃ u v w : V,
      G.Adj u v ∧ G.Adj v w ∧ G.Adj u w ∧
      c s(u, v) = c s(v, w) ∧ c s(u, v) = c s(u, w)) →
    Infinite V ∧ ¬ Erdos595.IsCountableUnionOfTriangleFree G

/-- Open Erdős–Hajnal Ramsey-arrow core `∃ G, K₄ ⊈ G ∧ G → (K₃)^2_{ℵ₀}`. -/
def H2 : Prop :=
  ∃ (V : Type) (G : SimpleGraph V), G.CliqueFree 4 ∧
    ∀ c : Sym2 V → ℕ, ∃ u v w : V,
      G.Adj u v ∧ G.Adj v w ∧ G.Adj u w ∧
      c s(u, v) = c s(v, w) ∧ c s(u, v) = c s(u, w)

theorem main : H1 → H2 → type_of% @Erdos595.erdos_595 := by
  classical
  intro h1 h2
  obtain ⟨V, G, hcf4, harrow⟩ := h2
  obtain ⟨hinf, hnot⟩ := h1 V G harrow
  let G' : SimpleGraph (ULift V) := SimpleGraph.comap ULift.down G
  have hinf' : Infinite (ULift V) := Equiv.infinite_iff Equiv.ulift |>.mpr hinf
  have hcf4' : G'.CliqueFree 4 := by
    intro s hs
    have himg : G.IsNClique 4 (s.image ULift.down) := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
        have hab : a ≠ b := fun h => hxy (congrArg ULift.down h)
        exact hs.1 ha hb hab
      · rw [Finset.card_image_of_injective _ ULift.down_injective]
        exact hs.2
    exact hcf4 _ himg
  have hnot' : ¬ Erdos595.IsCountableUnionOfTriangleFree G' := by
    rintro ⟨H, hHtf, hGeq⟩
    apply hnot
    refine ⟨fun i => SimpleGraph.comap ULift.up (H i), ?_, ?_⟩
    · intro i s hs
      have himg : (H i).IsNClique 3 (s.image ULift.up) := by
        refine ⟨?_, ?_⟩
        · intro x hx y hy hxy
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
          have hab : a ≠ b := fun h => hxy (congrArg ULift.up h)
          exact hs.1 ha hb hab
        · rw [Finset.card_image_of_injective _ ULift.up_injective]
          exact hs.2
      exact hHtf i _ himg
    · ext x y
      have h1' : G'.Adj (ULift.up x) (ULift.up y) ↔ (⨆ i, H i).Adj (ULift.up x) (ULift.up y) := by
        rw [hGeq]
      simpa only [G', SimpleGraph.comap_adj, SimpleGraph.iSup_adj] using h1'
  exact ⟨ULift V, hinf', G', hcf4', hnot'⟩

end OMA.R_Erdos595_erdos_595_R4
