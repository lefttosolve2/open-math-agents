import OMAStatements.S_mo_507140
import Mathlib

/-!
# Disproof for MathOverflow 507140: Equivariant stable framing alone does not force equivariant embedding

We refute `OMA.S_mo_507140.main` using the `M = G` example noted in the question itself:
let `G = M = Multiplicative (ZMod 2)` as a `0`-dimensional compact Hausdorff smooth `G`-manifold
acting on itself by left multiplication, and take `V = W = ℝ` with the trivial `G`-representations.
Since `T_x M` is `0`-dimensional, `T_M ⊕ W ≅ V` holds equivariantly, whereas any equivariant map
`M → V × ℝ^n` is `G`-invariant and hence constant on the nontrivial `G`-orbit, contradicting
injectivity of a smooth embedding.
-/

namespace OMA.P_mo_507140

open Manifold
open scoped ContDiff Manifold

open OMA.S_mo_507140

private lemma disproof_body : ¬ (type_of% @OMA.S_mo_507140.main) := by
  intro hmain
  let G : Type := Multiplicative (ZMod 2)
  let M : Type := Multiplicative (ZMod 2)
  let _ : TopologicalSpace M := ⊥
  have _ : DiscreteTopology M := ⟨rfl⟩
  have _ : T2Space M := inferInstance
  have _ : CompactSpace M := Finite.compactSpace
  let mkChart (m : M) : OpenPartialHomeomorph M (E 0) :=
    { toFun := fun _ => 0
      invFun := fun _ => m
      source := {m}
      target := Set.univ
      map_source' := fun _ _ => Set.mem_univ _
      map_target' := fun _ _ => Set.mem_singleton m
      left_inv' := fun x hx => (Set.mem_singleton_iff.mp hx).symm
      right_inv' := fun y _ => Subsingleton.elim 0 y
      open_source := isOpen_discrete {m}
      open_target := isOpen_univ
      continuousOn_toFun := continuous_of_discreteTopology.continuousOn
      continuousOn_invFun := continuous_const.continuousOn }
  let _ : ChartedSpace (E 0) M :=
    { atlas := Set.range mkChart
      chartAt := mkChart
      mem_chart_source := fun m => Set.mem_singleton m
      chart_mem_atlas := fun m => Set.mem_range_self m }
  have _ : HasGroupoid M (contDiffGroupoid ∞ 𝓘(ℝ, E 0)) :=
    { compatible := by
        intro e₁ e₂ _ _
        refine ⟨?_, ?_⟩ <;>
          exact (contDiffOn_const (c := (0 : E 0))).congr fun u _ => Subsingleton.elim _ 0 }
  have _ : IsManifold 𝓘(ℝ, E 0) ∞ M := ⟨⟩
  have hSmooth : SmoothAction G 0 M := by
    intro g
    rw [contMDiff_iff]
    refine ⟨continuous_of_discreteTopology, fun x y => ?_⟩
    exact (contDiffOn_const (c := (0 : E 0))).congr fun u _ => Subsingleton.elim _ 0
  let framing : EquivStableFraming G 0 M ℝ ℝ 1 1 :=
    { e := fun _ =>
        { toFun := fun p => p.2
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun r => (0, r)
          left_inv := fun p => Prod.ext (Subsingleton.elim (α := E 0) 0 p.1) rfl
          right_inv := fun _ => rfl
          continuous_toFun := continuous_snd
          continuous_invFun := continuous_const.prodMk continuous_id }
      smooth := contMDiff_snd
      equivariant := fun _ _ _ _ => rfl }
  obtain ⟨n, f, hEmb, hEquiv⟩ :=
    hmain G 0 M hSmooth ℝ ℝ 1 1 ⟨framing⟩
  let g : G := Multiplicative.ofAdd (1 : ZMod 2)
  let x : M := 1
  have hfx : f (g • x) = f x := by
    simpa using hEquiv g x
  have hgx : g • x = x := hEmb.isEmbedding.injective hfx
  change Multiplicative.ofAdd (1 : ZMod 2) * 1 = 1 at hgx
  simp at hgx

end OMA.P_mo_507140

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507140.main) :=
  OMA.P_mo_507140.disproof_body
