import OMAStatements.S_mo_255281

/-! Independent incidence-kernel / symmetric-circulation equivalence.
Source: Delio Mugnolo, MO255281; formalization @marcusbuffett PR140531.
Mathlib incidence ingredients: Gabriel Moise, Yaël Dillies, Kyle Miller; Sym2: Kyle Miller.
-/

open scoped Matrix BigOperators

namespace D8Incidence

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

lemma row_sum (a : Sym2 V → ℝ) (hz : ∀ e ∉ G.edgeSet, a e = 0) (i : V) :
    (G.incMatrix ℝ *ᵥ a) i = ∑ j, a s(i, j) := by
  classical
  letI : Fintype (G.incidenceSet i) := Subtype.fintype (fun e => e ∈ G.incidenceSet i)
  letI : Fintype (G.neighborSet i) := Subtype.fintype (fun j => j ∈ G.neighborSet i)
  calc
    (G.incMatrix ℝ *ᵥ a) i = ∑ e, G.incMatrix ℝ i e * a e := rfl
    _ = ∑ e : G.incidenceSet i, a e := by
      apply Finset.sum_congr_set (G.incidenceSet i)
      · intro e he
        simp [G.incMatrix_apply', he]
      · intro e he
        simp [G.incMatrix_apply', he]
    _ = ∑ j : G.neighborSet i, a s(i, j) := by
      exact (Equiv.sum_comp (G.incidenceSetEquivNeighborSet i).symm
        (fun e : G.incidenceSet i => a e)).symm
    _ = ∑ j, a s(i, j) := by
      symm
      apply Finset.sum_congr_set (G.neighborSet i)
      · intro j _
        rfl
      · intro j hj
        apply hz
        simpa using hj

abbrev Ker := {a : Sym2 V → ℝ // (∀ e ∉ G.edgeSet, a e = 0) ∧ G.incMatrix ℝ *ᵥ a = 0}

abbrev Circ := {b : V → V → ℝ // (∀ i j, b i j = b j i) ∧
  (∀ i j, ¬ G.Adj i j → b i j = 0) ∧
  (∀ i, ∑ j, b i j = 0) ∧ (∀ j, ∑ i, b i j = 0)}

noncomputable def forward (a : Ker G) : Circ G := by
  refine ⟨fun i j => a.val s(i,j), ?_, ?_, ?_, ?_⟩
  · intro i j
    exact congrArg a.val Sym2.eq_swap
  · intro i j hij
    apply a.property.1
    simpa using hij
  · intro i
    rw [← row_sum G a.val a.property.1 i]
    exact congrFun a.property.2 i
  · intro j
    have hsym : (∑ i, a.val s(i,j)) = ∑ i, a.val s(j,i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Sym2.eq_swap]
    rw [hsym, ← row_sum G a.val a.property.1 j]
    exact congrFun a.property.2 j

noncomputable def backward (b : Circ G) : Ker G := by
  let a : Sym2 V → ℝ := Sym2.lift ⟨b.val, b.property.1⟩
  have hz : ∀ e ∉ G.edgeSet, a e = 0 := by
    intro e
    refine Sym2.ind ?_ e
    intro i j hij
    exact b.property.2.1 i j (by simpa using hij)
  refine ⟨a, hz, ?_⟩
  funext i
  rw [row_sum G a hz i]
  exact b.property.2.2.1 i

noncomputable def equiv : Ker G ≃ Circ G where
  toFun := forward G
  invFun := backward G
  left_inv a := by
    apply Subtype.ext
    funext e
    refine Sym2.ind ?_ e
    intro i j
    rfl
  right_inv b := by
    apply Subtype.ext
    funext i j
    rfl

end D8Incidence

theorem OMA.solution : type_of% @OMA.S_mo_255281.main := by
  intro V _ _ G _
  exact ⟨D8Incidence.equiv G, fun _ _ _ => rfl⟩
