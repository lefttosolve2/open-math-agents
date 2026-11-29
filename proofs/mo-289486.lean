import OMAStatements.S_mo_289486
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith

/-!
# Nullity of a graph with a pendant edge

We prove that removing a degree-1 vertex `v` and its unique neighbor `u` from a finite simple graph
`G` preserves the nullity (kernel dimension) of its real adjacency matrix. We construct an explicit
`ℝ`-linear equivalence between the kernels of the adjacency matrices of `G` and `G \ {v, u}`.
-/

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_289486.main := by
  intro V _ _ G _ v u hvu
  let W := {w : V // w ≠ v ∧ w ≠ u}
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  let A₂ : Matrix W W ℝ := A.submatrix Subtype.val Subtype.val
  have hadj_iff : ∀ w : V, G.Adj v w ↔ w = u := by
    intro w
    rw [← SimpleGraph.mem_neighborFinset, hvu, Finset.mem_singleton]
  have hadj : G.Adj v u := (hadj_iff u).2 rfl
  have hne : v ≠ u := G.ne_of_adj hadj
  have hadj_symm : ∀ w : V, G.Adj w v ↔ w = u := fun w => by
    rw [G.adj_comm, hadj_iff]
  have hsum_split : ∀ f : V → ℝ, ∑ j : V, f j = f v + f u + ∑ w : W, f w.1 := by
    intro f
    have h1 : ∑ j : V, f j = f v + ∑ j ∈ Finset.univ.erase v, f j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    have hu_mem : u ∈ Finset.univ.erase v :=
      Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ u⟩
    have h2 : ∑ j ∈ Finset.univ.erase v, f j =
        f u + ∑ j ∈ (Finset.univ.erase v).erase u, f j := by
      rw [← Finset.add_sum_erase _ _ hu_mem]
    have h3 : ∑ j ∈ (Finset.univ.erase v).erase u, f j = ∑ w : W, f w.1 := by
      refine Finset.sum_bij
        (fun j hj => ⟨j, (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1,
          (Finset.mem_erase.1 hj).1⟩) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ h; exact congrArg Subtype.val h
      · intro w _
        exact ⟨w.1, Finset.mem_erase.2 ⟨w.2.2, Finset.mem_erase.2 ⟨w.2.1, Finset.mem_univ _⟩⟩, rfl⟩
      · intro j _; rfl
    rw [h1, h2, h3, ← add_assoc]
  have hrow_v : ∀ x : V → ℝ, (A *ᵥ x) v = x u := by
    intro x
    rw [Matrix.mulVec, dotProduct, hsum_split]
    have hvv : A v v = 0 := by simp [A, SimpleGraph.adjMatrix_apply]
    have hvu_e : A v u = 1 := by simp [A, SimpleGraph.adjMatrix_apply, hadj]
    have hvw : ∀ w : W, A v w.1 = 0 := fun w => by
      simp [A, SimpleGraph.adjMatrix_apply, hadj_iff, w.2.2]
    simp [hvv, hvu_e, hvw]
  have hrow_u : ∀ x : V → ℝ, (A *ᵥ x) u = x v + ∑ w : W, A u w.1 * x w.1 := by
    intro x
    rw [Matrix.mulVec, dotProduct, hsum_split]
    have huv : A u v = 1 := by simp [A, SimpleGraph.adjMatrix_apply, hadj.symm]
    have huu : A u u = 0 := by simp [A, SimpleGraph.adjMatrix_apply]
    simp [huv, huu]
  have hrow_w : ∀ (x : V → ℝ) (w : W),
      (A *ᵥ x) w.1 = A w.1 u * x u + (A₂ *ᵥ (fun z : W => x z.1)) w := by
    intro x w
    rw [Matrix.mulVec, dotProduct, hsum_split]
    have hwv : A w.1 v = 0 := by
      simp [A, SimpleGraph.adjMatrix_apply, hadj_symm, w.2.2]
    simp [hwv, A₂, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  let e : LinearMap.ker (Matrix.toLin' A) ≃ₗ[ℝ] LinearMap.ker (Matrix.toLin' A₂) :=
    { toFun := fun x =>
        ⟨fun w : W => x.1 w.1, by
          rw [LinearMap.mem_ker, Matrix.toLin'_apply]
          have hx : A *ᵥ x.1 = 0 := by
            simpa only [LinearMap.mem_ker, Matrix.toLin'_apply] using x.2
          have hxu : x.1 u = 0 := by
            have := congrFun hx v
            rwa [hrow_v, Pi.zero_apply] at this
          ext w
          have hw := congrFun hx w.1
          rw [hrow_w, hxu, mul_zero, zero_add] at hw
          exact hw⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y =>
        ⟨fun z =>
          if hz : z = v then - ∑ w : W, A u w.1 * y.1 w
          else if hz' : z = u then 0
          else y.1 ⟨z, hz, hz'⟩, by
          rw [LinearMap.mem_ker, Matrix.toLin'_apply]
          have hy : A₂ *ᵥ y.1 = 0 := by
            simpa only [LinearMap.mem_ker, Matrix.toLin'_apply] using y.2
          let f : V → ℝ := fun z =>
            if hz : z = v then - ∑ w : W, A u w.1 * y.1 w
            else if hz' : z = u then 0
            else y.1 ⟨z, hz, hz'⟩
          have hfv : f v = - ∑ w : W, A u w.1 * y.1 w := by simp [f]
          have hfu : f u = 0 := by simp [f, hne.symm]
          have hfw : ∀ w : W, f w.1 = y.1 w := fun w => by simp [f, w.2.1, w.2.2]
          change A *ᵥ f = 0
          ext z
          rw [Pi.zero_apply]
          by_cases hzv : z = v
          · subst hzv; rw [hrow_v, hfu]
          · by_cases hzu : z = u
            · subst hzu
              rw [hrow_u, hfv]
              simp [hfw]
            · let w : W := ⟨z, hzv, hzu⟩
              change (A *ᵥ f) w.1 = 0
              rw [hrow_w, hfu, mul_zero, zero_add]
              have hfun : (fun z : W => f z.1) = y.1 := funext hfw
              rw [hfun]
              exact congrFun hy w⟩
      left_inv := fun x => by
        apply Subtype.ext
        ext z
        have hx : A *ᵥ x.1 = 0 := by
          simpa only [LinearMap.mem_ker, Matrix.toLin'_apply] using x.2
        by_cases hzv : z = v
        · subst hzv
          simp only [↓reduceDIte]
          have hxu_row := congrFun hx u
          rw [hrow_u, Pi.zero_apply] at hxu_row
          linarith
        · by_cases hzu : z = u
          · subst hzu
            simp only [hzv, ↓reduceDIte]
            have hxv_row := congrFun hx v
            rw [hrow_v, Pi.zero_apply] at hxv_row
            exact hxv_row.symm
          · simp [hzv, hzu]
      right_inv := fun y => by
        apply Subtype.ext
        ext w
        simp [w.2.1, w.2.2] }
  exact e.finrank_eq
