import OMAStatements.S_mo_327769
import Mathlib.Tactic.Basic

open Matrix Finset
open scoped Matrix
open OMA.S_mo_327769

namespace TotalGraphMatrices

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj] [Fintype G.edgeSet]

private theorem incidence_eq (u : V) (e : G.edgeSet) :
    incidence G u e = G.incMatrix ℝ u e.val := by
  classical
  simp [incidence, SimpleGraph.incMatrix_apply', SimpleGraph.incidenceSet, e.prop]

private theorem vertexGram :
    incidence G * (incidence G)ᵀ = G.degMatrix ℝ + G.adjMatrix ℝ := by
  classical
  have hGram : incidence G * (incidence G)ᵀ = G.incMatrix ℝ * (G.incMatrix ℝ)ᵀ := by
    ext u v
    simp only [Matrix.mul_apply, Matrix.transpose_apply, incidence_eq]
    let f (e : Sym2 V) := G.incMatrix ℝ u e * G.incMatrix ℝ v e
    have hsplit := Fintype.sum_subtype_add_sum_subtype (fun e : Sym2 V => e ∈ G.edgeSet) f
    have hfi : (Subtype.fintype (fun e : Sym2 V => e ∈ G.edgeSet)) =
        (inferInstance : Fintype G.edgeSet) := Subsingleton.elim _ _
    rw [hfi] at hsplit
    have hzero : (∑ e : {e // e ∉ G.edgeSet}, f e.val) = 0 := by
      apply Finset.sum_eq_zero
      intro e _
      exact mul_eq_zero.mpr (.inl (G.incMatrix_of_notMem_incidenceSet (fun h => e.prop h.1)))
    simpa only [f, hzero, add_zero] using hsplit
  rw [hGram, G.incMatrix_mul_transpose]
  ext u v
  by_cases huv : u = v
  · subst v
    simp [SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]
  · simp [huv, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]

private theorem edgeGram :
    (incidence G)ᵀ * incidence G = lineMatrix G + 2 • (1 : Matrix G.edgeSet G.edgeSet ℝ) := by
  classical
  ext e f
  let T := Finset.univ.filter (fun v : V => v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V))
  have hc : ((incidence G)ᵀ * incidence G) e f = (T.card : ℝ) := by
    calc
      ((incidence G)ᵀ * incidence G) e f =
          (∑ v : V, if v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) then (1 : ℝ) else 0) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, incidence]
        apply Finset.sum_congr rfl
        intro v _
        by_cases h₁ : v ∈ (e : Sym2 V) <;> by_cases h₂ : v ∈ (f : Sym2 V) <;>
          simp [h₁,h₂]
      _ = (T.card : ℝ) := by simp [T, Finset.sum_boole]
  rw [hc]
  by_cases hef : e = f
  · subst f
    have hT : T = e.val.toFinset := by
      ext v
      simp [T, Sym2.mem_toFinset]
    rw [hT, Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet e.prop)]
    simp [lineMatrix, SimpleGraph.adjMatrix_apply, Matrix.ofNat_apply]
  · have hdiag : (2 • (1 : Matrix G.edgeSet G.edgeSet ℝ)) e f = 0 := by
      simp [Matrix.one_apply, hef]
    rw [Matrix.add_apply, hdiag, add_zero]
    by_cases ha : G.lineGraph.Adj e f
    · obtain ⟨v,hve,hvf⟩ := (SimpleGraph.lineGraph_adj_iff_exists.mp ha).2
      have hT : T = {v} := by
        ext w
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hw
          by_contra h
          have he' := (Sym2.mem_and_mem_iff h).1 ⟨hw.1,hve⟩
          have hf' := (Sym2.mem_and_mem_iff h).1 ⟨hw.2,hvf⟩
          exact hef (Subtype.ext (he'.trans hf'.symm))
        · rintro rfl
          exact ⟨hve,hvf⟩
      rw [hT, Finset.card_singleton]
      simp [lineMatrix, SimpleGraph.adjMatrix_apply, ha]
    · have hT : T = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        exact ha (SimpleGraph.lineGraph_adj_iff_exists.mpr
          ⟨hef,v,(Finset.mem_filter.mp hv).2⟩)
      rw [hT, Finset.card_empty]
      simp [lineMatrix, SimpleGraph.adjMatrix_apply, ha]

private theorem adjacency :
    totalMatrix G = Matrix.fromBlocks (G.adjMatrix ℝ) (incidence G) (incidence G)ᵀ
      ((incidence G)ᵀ * incidence G - 2 • (1 : Matrix G.edgeSet G.edgeSet ℝ)) := by
  classical
  rw [edgeGram G, add_sub_cancel_right]
  have hh (x y : V ⊕ G.edgeSet) : totalMatrix G x y = if totalAdj G x y then 1 else 0 := rfl
  ext x y
  rw [hh]
  cases x <;> cases y <;> simp [totalAdj, incidence, lineMatrix, SimpleGraph.adjMatrix_apply] <;>
    split_ifs <;> simp_all

private noncomputable def endpoint (e : G.edgeSet) : V := e.val.out.1

private theorem sameEdge {u v : V} {e : G.edgeSet} {x : V → ℝ}
    (hu : u ∈ e.val) (hv : v ∈ e.val)
    (hx : ∀ a b, G.Adj a b → x a = x b) : x u = x v := by
  by_cases huv : u = v
  · rw [huv]
  · apply hx
    have heq := (Sym2.mem_and_mem_iff huv).mp ⟨hu,hv⟩
    have hm : s(u,v) ∈ G.edgeSet := heq ▸ e.prop
    simpa only [SimpleGraph.mem_edgeSet] using hm

private theorem lapKernel :
    Module.finrank ℝ (totalLaplacian G).mulVecLin.ker =
      Module.finrank ℝ (G.lapMatrix ℝ).mulVecLin.ker := by
  classical
  let KG := (G.lapMatrix ℝ).mulVecLin.ker
  let KT := (totalLaplacian G).mulVecLin.ker
  have hg {x : V → ℝ} : x ∈ KG ↔ ∀ a b, G.Adj a b → x a = x b := by
    change (G.lapMatrix ℝ).mulVecLin x = 0 ↔ _
    exact G.lapMatrix_mulVec_eq_zero_iff_forall_adj
  have ht {x : (V ⊕ G.edgeSet) → ℝ} :
      x ∈ KT ↔ ∀ a b, (totalGraph G).Adj a b → x a = x b := by
    change (totalLaplacian G) *ᵥ x = 0 ↔ _
    unfold totalLaplacian
    let _ : DecidableEq V := fun a b => Classical.propDecidable (a = b)
    exact (totalGraph G).lapMatrix_mulVec_eq_zero_iff_forall_adj
  let restriction (x : KT) : KG :=
    ⟨fun v => x.val (.inl v), hg.mpr (fun a b h => ht.mp x.prop (.inl a) (.inl b) h)⟩
  let extension (x : KG) : (V ⊕ G.edgeSet) → ℝ :=
    Sum.elim x.val (fun e => x.val (endpoint G e))
  have hext (x : KG) : extension x ∈ KT := by
    apply ht.mpr
    intro a b h
    cases a with
    | inl u =>
      cases b with
      | inl v => exact hg.mp x.prop u v h
      | inr e => exact sameEdge G h (Sym2.out_fst_mem e.val) (hg.mp x.prop)
    | inr e =>
      cases b with
      | inl v => exact sameEdge G (Sym2.out_fst_mem e.val) h (hg.mp x.prop)
      | inr f =>
        obtain ⟨v,hve,hvf⟩ := (SimpleGraph.lineGraph_adj_iff_exists.mp h).2
        exact (sameEdge G (Sym2.out_fst_mem e.val) hve (hg.mp x.prop)).trans
          (sameEdge G hvf (Sym2.out_fst_mem f.val) (hg.mp x.prop))
  let E : KT ≃ₗ[ℝ] KG :=
    { toFun := restriction
      invFun := fun x => ⟨extension x, hext x⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext a
        cases a with
        | inl v => rfl
        | inr e =>
          exact ht.mp x.prop (.inl (endpoint G e)) (.inr e) (Sym2.out_fst_mem e.val)
      right_inv := by intro x; rfl
      map_add' := by intro x y; rfl
      map_smul' := by intro a x; rfl }
  exact E.finrank_eq

private theorem lapRank :
    (totalLaplacian G).rank = (G.lapMatrix ℝ).rank + Fintype.card G.edgeSet := by
  classical
  let nullity := Module.finrank ℝ (G.lapMatrix ℝ).mulVecLin.ker
  have htotal := LinearMap.finrank_range_add_finrank_ker (totalLaplacian G).mulVecLin
  have horiginal := LinearMap.finrank_range_add_finrank_ker (G.lapMatrix ℝ).mulVecLin
  change (totalLaplacian G).rank + _ = _ at htotal
  change (G.lapMatrix ℝ).rank + nullity = _ at horiginal
  rw [lapKernel G, Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at htotal
  rw [Module.finrank_fintype_fun_eq_card] at horiginal
  apply Nat.add_right_cancel (m := nullity)
  exact htotal.trans (by rw [← horiginal]; ac_rfl)

end TotalGraphMatrices

theorem OMA.solution : type_of% @OMA.S_mo_327769.main := by
  intro V _ _ G _ _
  exact ⟨TotalGraphMatrices.vertexGram G, TotalGraphMatrices.edgeGram G,
    TotalGraphMatrices.adjacency G, TotalGraphMatrices.lapRank G⟩

