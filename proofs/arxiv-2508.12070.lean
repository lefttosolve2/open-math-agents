import OMAStatements.S_arxiv_2508_12070
import Mathlib

/-! Proof. Take `H` in the family with a proper `(p + 2)`-colouring `χ` and merge the colours
`p` and `p + 1` into the last slot. The edges of `H` inside that slot join colour `p` to colour
`p + 1`, so the graph `M0` they form is bipartite and admits the decomposition. The vertex type is
finite, so some edge-minimal admissible `M ≤ M0` exists, and it is bipartite as a subgraph of
`M0`. -/

open OMA.S_arxiv_2508_12070 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2508_12070.main := by
  intro V _ family p ⟨H, hH, ⟨χ⟩⟩
  -- merge the colours p and p+1
  let c : V → Fin (p + 1) := fun v => ⟨min (χ v).val p, by omega⟩
  let M0 : SimpleGraph V := SimpleGraph.fromRel fun x y => H.Adj x y ∧ c x = c y
  have h0 : AdmitsDecomposition family p M0 := by
    refine ⟨H, hH, c, fun x y hxy hc => ⟨?_, ?_⟩⟩
    · have hne : χ x ≠ χ y := χ.valid hxy
      have : (χ x).val ≠ (χ y).val := fun h => hne (Fin.ext h)
      have hx := (χ x).isLt; have hy := (χ y).isLt
      simp only [c, Fin.mk.injEq] at hc ⊢
      omega
    · exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨H.ne_of_adj hxy, Or.inl ⟨hxy, hc⟩⟩
  have hbip : M0.IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk (fun v => if (χ v).val = p then (0 : Fin 2) else 1) ?_⟩
    intro x y hxy
    rw [SimpleGraph.fromRel_adj] at hxy
    obtain ⟨hne', hr⟩ := hxy
    have key : ∀ a b : V, H.Adj a b → c a = c b → ((χ a).val = p ↔ ¬ (χ b).val = p) := by
      intro a b hab hc
      have hne : χ a ≠ χ b := χ.valid hab
      have : (χ a).val ≠ (χ b).val := fun h => hne (Fin.ext h)
      have ha := (χ a).isLt; have hb := (χ b).isLt
      simp only [c, Fin.mk.injEq] at hc
      omega
    rcases hr with ⟨hab, hc⟩ | ⟨hab, hc⟩
    · have := key x y hab hc
      by_cases hx : (χ x).val = p <;> simp_all
    · have := key y x hab hc
      by_cases hx : (χ y).val = p <;> simp_all
  have hfin : (Set.univ : Set (SimpleGraph V)).Finite := Set.finite_univ
  obtain ⟨M, hM0, hmin⟩ :=
    (hfin.subset (Set.subset_univ {G | AdmitsDecomposition family p G})).exists_le_minimal h0
  refine ⟨M, ⟨hmin.1, fun G hG hle => hmin.2 hG hle⟩, ?_⟩
  exact hbip.mono_left hM0
