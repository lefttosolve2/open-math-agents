import OMAStatements.S_mo_133378

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_133378

theorem OMA.solution : type_of% @OMA.S_mo_133378.main := by
  intro k _
  refine ⟨k, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  intro M N _ _
  classical
  let b := Module.finBasis k (Ext M N 0)
  refine ⟨Module.finrank k (Ext M N 0), fun _ => 0, b, ?_⟩
  intro U hg hcomp n
  rw [eq_top_iff]
  intro x _
  cases n with
  | zero =>
    rw [← b.sum_repr x]
    apply AddSubgroup.sum_mem
    intro i _
    simpa using hcomp 0 0 (b.repr x i • Ext.mk₀ (𝟙 M)) (b i) (hg i)
  | succ n =>
    rw [Ext.eq_zero_of_projective x]
    exact (U (n + 1)).zero_mem
