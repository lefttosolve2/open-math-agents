import OMAStatements.S_mo_65118
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_65118.main := by
  intro V _ _ G _ n u v
  let s := G.finsetWalkLength n u v
  let p := s.filter (fun w => w.IsPath)
  let q := s.filter (fun w => ¬ w.IsPath)
  have hu : p ∪ q = s := by
    ext w
    by_cases h : w.IsPath <;> simp [p, q, h]
  have hd : Disjoint p q := by
    refine Finset.disjoint_left.2 ?_
    intro w hp hq
    exact (Finset.mem_filter.1 hq).2 (Finset.mem_filter.1 hp).2
  constructor
  · rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
    have e : {w : G.Walk u v // w.length = n} ≃ ↥s :=
      { toFun := fun w => ⟨w.1, SimpleGraph.mem_finsetWalkLength_iff.2 w.2⟩
        invFun := fun w => ⟨w.1, SimpleGraph.mem_finsetWalkLength_iff.1 w.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hc := Fintype.card_congr e
    rw [Fintype.card_coe] at hc
    change Fintype.card {w : G.Walk u v // w.length = n} = p.card + q.card
    rw [hc, ← Finset.card_union_of_disjoint hd, hu]
  · let e : {w : G.Walk u v // w.IsPath ∧ w.length = n} ≃ ↥p :=
      { toFun := fun w =>
          ⟨w.1, Finset.mem_filter.2 ⟨SimpleGraph.mem_finsetWalkLength_iff.2 w.2.2, w.2.1⟩⟩
        invFun := fun w =>
          ⟨w.1, (Finset.mem_filter.1 w.2).2,
            SimpleGraph.mem_finsetWalkLength_iff.1 (Finset.mem_filter.1 w.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hc := Fintype.card_congr e
    rw [Fintype.card_coe] at hc
    exact hc.symm
