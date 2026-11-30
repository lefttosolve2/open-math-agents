import OMAStatements.S_mo_408227

open OMA.S_mo_408227

private theorem mul_mem_closure {R : Type*} [Ring R] {B : Set R}
    (h : ∀ r b : R, b ∈ B → r * b ∈ B ∧ b * r ∈ B)
    (r x : R) (hx : x ∈ AddSubgroup.closure B) :
    r * x ∈ AddSubgroup.closure B ∧ x * r ∈ AddSubgroup.closure B := by
  induction hx using AddSubgroup.closure_induction with
  | mem y hy => exact ⟨AddSubgroup.subset_closure (h r y hy).1,
      AddSubgroup.subset_closure (h r y hy).2⟩
  | zero => simp
  | add y z _ _ hy hz =>
    simpa only [mul_add, add_mul] using
      And.intro (add_mem hy.1 hz.1) (add_mem hy.2 hz.2)
  | neg y _ hy =>
    simpa only [mul_neg, neg_mul] using And.intro (neg_mem hy.1) (neg_mem hy.2)

theorem OMA.solution : type_of% @OMA.S_mo_408227.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ B
    constructor
    · constructor
      · intro h
        refine ⟨B, Set.ext fun x => ?_⟩
        simp only [Set.mem_iUnion, multiples, Set.mem_ofPred_eq]
        constructor
        · intro hx
          exact ⟨x, hx, 1, 1, by simp⟩
        · rintro ⟨b, hb, r, s, rfl⟩
          exact (h s _ (h r b hb).1).2
      · rintro ⟨C, rfl⟩ r b
        simp only [Set.mem_iUnion, multiples, Set.mem_ofPred_eq]
        rintro ⟨c, hc, u, v, rfl⟩
        exact ⟨⟨c, hc, r * u, v, by simp [mul_assoc]⟩,
          ⟨c, hc, u, v * r, by simp [mul_assoc]⟩⟩
    · intro h
      exact mul_mem_closure h
  · intro K R _ _ _ B h
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx
      change x ∈ AddSubgroup.closure B
      refine Submodule.span_induction (fun y hy => AddSubgroup.subset_closure hy)
        (zero_mem _) (fun _ _ _ _ hy hz => add_mem hy hz) ?_ hx
      intro a y _ hy
      rw [Algebra.smul_def]
      exact (mul_mem_closure h (algebraMap K R a) y hy).1
    · have hle : AddSubgroup.closure B ≤ (Submodule.span K B).toAddSubgroup := by
        rw [AddSubgroup.closure_le]
        exact Submodule.subset_span
      exact hle
  · let B : Set (ℚ × ℚ) := {x | x.1 = 0 ∨ x.2 = 0}
    refine ⟨B, ?_, top_unique ?_, ?_⟩
    · rintro r b (h | h)
      · exact ⟨Or.inl (by simp [h]), Or.inl (by simp [h])⟩
      · exact ⟨Or.inr (by simp [h]), Or.inr (by simp [h])⟩
    · rintro ⟨x, y⟩ _
      have hx : (x, 0) ∈ Submodule.span ℚ B := Submodule.subset_span (Or.inr rfl)
      have hy : (0, y) ∈ Submodule.span ℚ B := Submodule.subset_span (Or.inl rfl)
      simpa using add_mem hx hy
    · intro h
      have hm : ((1, 1) : ℚ × ℚ) ∈ B := h ▸ Set.mem_univ _
      rcases hm with hh | hh <;> exact one_ne_zero hh
