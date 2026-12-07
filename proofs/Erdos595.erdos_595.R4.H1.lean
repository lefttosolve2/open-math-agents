import OMAReductions.R_Erdos595_erdos_595_R4
import Mathlib

/-!
# Proof of Erdos595.erdos_595.R4.H1

Proves that any graph `G : SimpleGraph V` satisfying the `ℵ₀`-color triangle Ramsey arrow
`∀ c : Sym2 V → ℕ, ∃ u v w, G.Adj u v ∧ G.Adj v w ∧ G.Adj u w ∧ c s(u, v) = c s(v, w) ∧ c s(u, v) = c s(u, w)`
must have `Infinite V` and `¬ Erdos595.IsCountableUnionOfTriangleFree G`:

1. **Automatic infiniteness**: If `V` were finite (`Finite V`), then `Sym2 V` would be finite,
   hence admits an injection `c : Sym2 V → ℕ` (`Fintype.equivFin (Sym2 V)`). Applying the arrow
   property to `c` produces a triangle `u, v, w` with `c s(u, v) = c s(v, w)`, whence
   `s(u, v) = s(v, w)` by injectivity, forcing `u = w` (since `u ≠ v`), contradicting `G.Adj u w`.
2. **Non-decomposability into countably many triangle-free graphs**: If `G = ⨆ i, H i` with
   each `H i` triangle-free, define `c : Sym2 V → ℕ` by picking for each `e ∈ G.edgeSet` an
   index `i` with `e ∈ (H i).edgeSet` (`Classical.choose`). The arrow property yields a
   monochromatic triangle `u, v, w` of color `i₀`, so all three edges lie in `H i₀`, forming a
   3-clique `{u, v, w}` in `H i₀` and contradicting `(H i₀).CliqueFree 3`.
-/

open SimpleGraph Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos595_erdos_595_R4.H1 := by
  classical
  unfold OMA.R_Erdos595_erdos_595_R4.H1
  intro V G harrow
  constructor
  · -- Part 1: Automatic infiniteness via injective edge coloring on finite `Sym2 V`.
    rw [← not_finite_iff_infinite]
    intro hfin
    haveI : Fintype V := Fintype.ofFinite V
    let e : Sym2 V ≃ Fin (Fintype.card (Sym2 V)) := Fintype.equivFin (Sym2 V)
    let c : Sym2 V → ℕ := fun x => (e x).val
    have hc_inj : Function.Injective c := fun a b h => e.injective (Fin.ext h)
    obtain ⟨u, v, w, huv, hvw, huw, hcol1, _⟩ := harrow c
    have hsym : s(u, v) = s(v, w) := hc_inj hcol1
    rcases Sym2.eq_iff.mp hsym with ⟨huv', hvw'⟩ | ⟨huw', _⟩
    · exact G.ne_of_adj huv huv'
    · exact G.ne_of_adj huw huw'
  · -- Part 2: `¬ IsCountableUnionOfTriangleFree G`.
    rintro ⟨H, hHtf, hGeq⟩
    have hcover : ∀ e : Sym2 V, e ∈ G.edgeSet → ∃ i : ℕ, e ∈ (H i).edgeSet := by
      intro e he
      rcases e with ⟨x, y⟩
      rw [hGeq, SimpleGraph.mem_edgeSet, SimpleGraph.iSup_adj] at he
      exact he
    let c : Sym2 V → ℕ := fun e =>
      if h : e ∈ G.edgeSet then (hcover e h).choose else 0
    have hc_mem : ∀ {x y : V}, G.Adj x y → (H (c s(x, y))).Adj x y := by
      intro x y hxy
      have he : s(x, y) ∈ G.edgeSet := hxy
      have hspec := (hcover s(x, y) he).choose_spec
      have hceq : c s(x, y) = (hcover s(x, y) he).choose := dif_pos he
      rw [hceq]
      exact hspec
    obtain ⟨u, v, w, huv, hvw, huw, hcol1, hcol2⟩ := harrow c
    let i₀ : ℕ := c s(u, v)
    have h1 : (H i₀).Adj u v := hc_mem huv
    have h2 : (H i₀).Adj v w := by dsimp only [i₀]; rw [hcol1]; exact hc_mem hvw
    have h3 : (H i₀).Adj u w := by dsimp only [i₀]; rw [hcol2]; exact hc_mem huw
    have hcl : (H i₀).IsNClique 3 ({u, v, w} : Finset V) := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact h1
        · exact h3
        · exact h1.symm
        · exact absurd rfl hxy
        · exact h2
        · exact h3.symm
        · exact h2.symm
        · exact absurd rfl hxy
      · rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj huv, G.ne_of_adj huw]),
          Finset.card_insert_of_notMem (by simp [G.ne_of_adj hvw]), Finset.card_singleton]
    exact hHtf i₀ _ hcl
