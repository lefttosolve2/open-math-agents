import OMAStatements.S_mo_408227

open OMA.S_mo_408227 Set

namespace OMA.X_mo_408227

private theorem absorbClosure {R : Type*} [Ring R] {B : Set R}
    (h : ∀ r b : R, b ∈ B → r*b ∈ B ∧ b*r ∈ B)
    (r x : R) (hx : x ∈ AddSubgroup.closure B) :
    r*x ∈ AddSubgroup.closure B ∧ x*r ∈ AddSubgroup.closure B := by
  constructor
  · exact (AddSubgroup.closure_le ((AddSubgroup.closure B).comap (AddMonoidHom.mulLeft r))).mpr
      (fun b hb => AddSubgroup.subset_closure ((h r b hb).1)) hx
  · exact (AddSubgroup.closure_le ((AddSubgroup.closure B).comap (AddMonoidHom.mulRight r))).mpr
      (fun b hb => AddSubgroup.subset_closure ((h r b hb).2)) hx

end OMA.X_mo_408227

open OMA.X_mo_408227 in
theorem OMA.solution : type_of% @OMA.S_mo_408227.main := by
  constructor
  · intro R _ B
    refine ⟨?_,absorbClosure⟩
    constructor
    · intro h
      refine ⟨B,Set.Subset.antisymm ?_ ?_⟩
      · intro b hb
        exact mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨hb,⟨1,1,by simp⟩⟩⟩
      · intro x hx
        obtain ⟨b,hb⟩ := mem_iUnion.mp hx
        obtain ⟨hm,r,s,rfl⟩ := mem_iUnion.mp hb
        exact (h s _ ((h r b hm).1)).2
    · rintro ⟨C,rfl⟩ r x hx
      obtain ⟨b,hb⟩ := mem_iUnion.mp hx
      obtain ⟨hm,u,v,rfl⟩ := mem_iUnion.mp hb
      constructor
      · exact mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨hm,⟨r*u,v,by simp [mul_assoc]⟩⟩⟩
      · exact mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨hm,⟨u,v*r,by simp [mul_assoc]⟩⟩⟩
  · constructor
    · intro K R _ _ _ B h
      let S : Submodule K R :=
        { AddSubgroup.closure B with
          smul_mem' := fun k x hx => by
            rw [Algebra.smul_def]
            exact (absorbClosure h _ x hx).1 }
      refine Set.Subset.antisymm (show Submodule.span K B ≤ S from Submodule.span_le.mpr AddSubgroup.subset_closure) ?_
      exact (AddSubgroup.closure_le (Submodule.span K B).toAddSubgroup).mpr Submodule.subset_span
    · let B : Set (ℚ × ℚ) := {q | q.1=0 ∨ q.2=0}
      refine ⟨B,?_,?_,?_⟩
      · rintro r b (hb|hb) <;> simp [B,hb]
      · apply top_unique
        intro x _
        have h₁ : (x.1,0) ∈ Submodule.span ℚ B := Submodule.subset_span (Or.inr rfl)
        have h₂ : (0,x.2) ∈ Submodule.span ℚ B := Submodule.subset_span (Or.inl rfl)
        simpa using (Submodule.span ℚ B).add_mem h₁ h₂
      · intro he
        have h : (1,1) ∈ B := he ▸ mem_univ _
        norm_num [B] at h
