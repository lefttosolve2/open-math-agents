import OMAStatements.S_mo_489088
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_489088.main := by
  intro A E _ _ _ _ _ _ _ _ P Q hP hQ D Dadj hadj a ha
  refine ⟨?_, ?_⟩
  · intro x h
    set z := D ⟨a • (x : E), h⟩ - a • D x with hz
    have hzQ : ∀ y : Q, inner A z (y : E) = 0 := by
      intro y
      rw [hz, CStarModule.inner_sub_left, CStarModule.inner_op_smul_left, hadj, hadj,
        CStarModule.inner_op_smul_left, sub_self]
    have hzall : ∀ y : E, inner A z y = 0 := by
      have hcont : Continuous (fun y : E => inner A z y) :=
        CStarModule.continuous_inner.comp (Continuous.prodMk continuous_const continuous_id)
      have hclosed : IsClosed {y : E | inner A z y = 0} := isClosed_eq hcont continuous_const
      intro y
      have hsub : closure (Q : Set E) ⊆ {y | inner A z y = 0} :=
        hclosed.closure_subset_iff.mpr (fun y hy => hzQ ⟨y, hy⟩)
      exact hsub (hQ y)
    exact sub_eq_zero.mp ((CStarModule.inner_self).mp (hzall z))
  · intro L
    refine ⟨
      { toFun := fun x => D ⟨L a x.val, x.property.1⟩ - L a (D ⟨x.val, x.property.2⟩)
        map_add' := ?_
        map_smul' := ?_ }, fun x => rfl, ?_⟩
    · intro x y
      have e1 : (⟨L a (x + y).val, (x + y).property.1⟩ : P) =
          ⟨L a x.val, x.property.1⟩ + ⟨L a y.val, y.property.1⟩ := Subtype.ext (by simp)
      have e2 : (⟨(x + y).val, (x + y).property.2⟩ : P) =
          ⟨x.val, x.property.2⟩ + ⟨y.val, y.property.2⟩ := Subtype.ext (by simp)
      beta_reduce
      rw [e1, e2, map_add, map_add, map_add]
      abel
    · intro c x
      have e1 : (⟨L a (c • x).val, (c • x).property.1⟩ : P) =
          c • (⟨L a x.val, x.property.1⟩ : P) := Subtype.ext (by simp)
      have e2 : (⟨(c • x).val, (c • x).property.2⟩ : P) =
          c • (⟨x.val, x.property.2⟩ : P) := Subtype.ext (by simp)
      beta_reduce; rw [RingHom.id_apply]
      rw [e1, e2, map_smul, map_smul, map_smul, smul_sub]
    · intro C' hC'
      ext x
      rw [hC']
      rfl
