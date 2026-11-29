import OMAStatements.S_mo_247416
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA.S_mo_247416

open Matrix

private def unitRow {V R : Type} [DecidableEq V] [Zero R] [One R] (v : V) : V → R :=
  fun j => if j = v then 1 else 0

private def cross {V R : Type} [DecidableEq V] [Zero R] [One R]
    (A : Matrix V V R) (u v : V) : Matrix V V R :=
  (A.updateRow u (unitRow v)).updateRow v (unitRow u)

private theorem expansion {V R : Type} [Fintype V] [DecidableEq V] [CommRing R]
    (A : Matrix V V R) (u v : V) (x : R) (h : u ≠ v) :
    (marked A u v x).det = A.det + x * (A.updateRow u (unitRow v)).det +
      x * (A.updateRow v (unitRow u)).det + x ^ 2 * (cross A u v).det := by
  let B := A.updateRow u (A u + x • unitRow v)
  let C := A.updateRow v (unitRow u)
  have hm : marked A u v x = B.updateRow v (A v + x • unitRow u) := by
    ext i j
    by_cases hi : i = u
    · subst i
      by_cases hj : j = v <;>
        simp [marked, B, updateRow_apply, h, Ne.symm h, unitRow, hj, smul_eq_mul]
    · by_cases hv : i = v
      · subst i
        by_cases hj : j = u <;>
          simp [marked, B, updateRow_apply, h, Ne.symm h, unitRow, hj, smul_eq_mul]
      · simp [marked, B, updateRow_apply, hi, hv]
  have hb : B.updateRow v (A v) = B := by
    have hv : B v = A v := updateRow_ne h.symm
    rw [← hv, updateRow_eq_self]
  have hc : C.updateRow u (A u) = C := by
    have hu : C u = A u := updateRow_ne h
    rw [← hu, updateRow_eq_self]
  have hcross : C.updateRow u (unitRow v) = cross A u v := by
    exact updateRow_comm A h.symm _ _
  have hv : B.updateRow v (unitRow u) = C.updateRow u (A u + x • unitRow v) := by
    exact updateRow_comm A h _ _
  have hBd : B.det = A.det + x * (A.updateRow u (unitRow v)).det := by
    rw [show B = A.updateRow u (A u + x • unitRow v) from rfl,
      det_updateRow_add, updateRow_eq_self, det_updateRow_smul]
  rw [hm, det_updateRow_add, hb, det_updateRow_smul, hBd, hv,
    det_updateRow_add, hc, det_updateRow_smul, hcross]
  ring

private theorem cross_det {V R : Type} [Fintype V] [DecidableEq V] [CommRing R]
    (A : Matrix V V R) (u v : V) (h : u ≠ v) :
    (cross A u v).det = -minor A u v := by
  let p : V → Prop := fun i => i = u ∨ i = v
  let a : {i // p i} := ⟨u, Or.inl rfl⟩
  let b : {i // p i} := ⟨v, Or.inr rfl⟩
  let τ := Equiv.swap a b
  have hab : a ≠ b := fun hab => h (congrArg Subtype.val hab)
  have hz : ∀ i, p i → ∀ j, ¬p j → cross A u v i j = 0 := by
    intro i hi j hj
    change i = u ∨ i = v at hi
    have hju : j ≠ u := fun e => hj (Or.inl e)
    have hjv : j ≠ v := fun e => hj (Or.inr e)
    rcases hi with rfl | rfl
    · simp [cross, updateRow_apply, h, unitRow, hjv]
    · simp [cross, updateRow_apply, unitRow, hju]
  have hpair (i : {i // p i}) : i = a ∨ i = b := by
    rcases i.property with hi | hi
    · exact Or.inl (Subtype.ext hi)
    · exact Or.inr (Subtype.ext hi)
  have hblock : (cross A u v).toSquareBlockProp p =
      (1 : Matrix {i // p i} {i // p i} R).submatrix id τ := by
    ext i j
    rcases hpair i with rfl | rfl <;> rcases hpair j with rfl | rfl <;>
      simp [Matrix.toSquareBlockProp, Matrix.toBlock, cross, updateRow_apply, unitRow,
        τ, a, b, h, h.symm, Matrix.one_apply]
  have hcomplement : (cross A u v).toSquareBlockProp (fun i => ¬p i) =
      A.toSquareBlockProp (fun i => ¬p i) := by
    ext i j
    have hiu : i.val ≠ u := fun e => i.property (Or.inl e)
    have hiv : i.val ≠ v := fun e => i.property (Or.inr e)
    simp [Matrix.toSquareBlockProp, Matrix.toBlock, cross, updateRow_apply, hiu, hiv]
  rw [twoBlockTriangular_det' _ p hz, hblock, hcomplement, det_permute',
    det_one, Equiv.Perm.sign_swap hab]
  simp [minor, p]

private theorem marked_det {V R : Type} [Fintype V] [DecidableEq V] [CommRing R]
    (A : Matrix V V R) (u v : V) (x : R) (h : u ≠ v) :
    (marked A u v x).det = A.det +
      x * ((marked A u v 1).det - A.det + minor A u v) - x ^ 2 * minor A u v := by
  rw [expansion A u v x h, expansion A u v 1 h, cross_det A u v h]
  ring

private def sampleEdges : Finset (Fin 6 × Fin 6) :=
  {(0, 4), (1, 4), (0, 5), (2, 5), (3, 5)}

private def sampleGraph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun i j => (i, j) ∈ sampleEdges

private instance : DecidableRel sampleGraph.Adj := by
  intro i j
  unfold sampleGraph
  infer_instance

private theorem sampleConnected : sampleGraph.Connected := by
  refine (sampleGraph.connected_iff_exists_forall_reachable).mpr ⟨0, ?_⟩
  have adj (i j : Fin 6) (h : sampleGraph.Adj i j) : sampleGraph.Reachable i j := h.reachable
  intro i
  fin_cases i
  · rfl
  · exact (adj 0 4 (by decide)).trans (adj 4 1 (by decide))
  · exact (adj 0 5 (by decide)).trans (adj 5 2 (by decide))
  · exact (adj 0 5 (by decide)).trans (adj 5 3 (by decide))
  · exact adj 0 4 (by decide)
  · exact adj 0 5 (by decide)

private theorem sampleDifferent (σ : sampleGraph ≃g sampleGraph) :
    σ 2 ≠ 0 ∧ σ 2 ≠ 4 := by
  have leaf (j : Fin 6) : sampleGraph.Adj 2 j → j = 5 := by
    fin_cases j <;> decide
  have noPair (z a b : Fin 6) (ha : sampleGraph.Adj z a) (hb : sampleGraph.Adj z b)
      (hab : a ≠ b) (h : σ 2 = z) : False := by
    have hz : σ.symm z = 2 := by rw [← h]; exact σ.symm_apply_apply _
    have ha' := σ.symm.toHom.map_adj ha
    have hb' := σ.symm.toHom.map_adj hb
    change sampleGraph.Adj (σ.symm z) (σ.symm a) at ha'
    change sampleGraph.Adj (σ.symm z) (σ.symm b) at hb'
    rw [hz] at ha' hb'
    exact hab (σ.symm.injective ((leaf _ ha').trans (leaf _ hb').symm))
  exact ⟨noPair 0 4 5 (by decide) (by decide) (by decide),
    noPair 4 0 1 (by decide) (by decide) (by decide)⟩

private theorem sampleMat25 {R : Type} [CommRing R] (t x : R) :
    marked (charMatrix sampleGraph t) 2 5 x =
      !![t, 0, 0, 0, -1, -1;
         0, t, 0, 0, -1, 0;
         0, 0, t, 0, 0, -1 + x;
         0, 0, 0, t, 0, -1;
         -1, -1, 0, 0, t, 0;
         -1, 0, -1 + x, -1, 0, t] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [marked, charMatrix, sampleGraph, sampleEdges,
    SimpleGraph.fromRel, Matrix.of_apply]

private theorem sampleMat04 {R : Type} [CommRing R] (t x : R) :
    marked (charMatrix sampleGraph t) 0 4 x =
       !![t, 0, 0, 0, -1 + x, -1;
          0, t, 0, 0, -1, 0;
          0, 0, t, 0, 0, -1;
          0, 0, 0, t, 0, -1;
          -1 + x, -1, 0, 0, t, 0;
          -1, 0, -1, -1, 0, t] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [marked, charMatrix, sampleGraph, sampleEdges,
    SimpleGraph.fromRel, Matrix.of_apply]

set_option maxHeartbeats 1600000 in
private theorem sampleSame (R : Type) [CommRing R] (t x : R) :
    (marked (charMatrix sampleGraph t) 2 5 x).det =
    (marked (charMatrix sampleGraph t) 0 4 x).det := by
  rw [sampleMat25, sampleMat04]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Matrix.submatrix_apply, Fin.succAbove]
  ring

end OMA.S_mo_247416

open OMA.S_mo_247416 in
theorem OMA.solution : type_of% @OMA.S_mo_247416.main :=
  ⟨fun _ _ _ _ _ A u v x h => marked_det A u v x h,
    sampleGraph, sampleConnected, by decide, by decide, sampleSame, sampleDifferent⟩
