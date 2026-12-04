import OMAStatements.S_mo_408227

namespace OMA.P_mo_408227

open OMA.S_mo_408227

theorem solution :
    (∀ (R : Type) [Ring R] (B : Set R),
      ((∀ r b : R, b ∈ B → r * b ∈ B ∧ b * r ∈ B) ↔
        ∃ C : Set R, B = ⋃ b ∈ C, multiples b) ∧
      ((∀ r b : R, b ∈ B → r * b ∈ B ∧ b * r ∈ B) →
        ∀ r x : R, x ∈ AddSubgroup.closure B →
          r * x ∈ AddSubgroup.closure B ∧ x * r ∈ AddSubgroup.closure B)) ∧
    (∀ (K R : Type) [Field K] [Ring R] [Algebra K R] (B : Set R),
      (∀ r b : R, b ∈ B → r * b ∈ B ∧ b * r ∈ B) →
      (Submodule.span K B : Set R) = ↑(AddSubgroup.closure B)) ∧
    (∃ B : Set (ℚ × ℚ),
      (∀ r b : ℚ × ℚ, b ∈ B → r * b ∈ B ∧ b * r ∈ B) ∧
      Submodule.span ℚ B = ⊤ ∧ B ≠ Set.univ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ B
    constructor
    · constructor
      · intro habs
        refine ⟨B, ?_⟩
        ext x
        simp only [Set.mem_iUnion, multiples, Set.mem_setOf_eq]
        constructor
        · intro hx
          exact ⟨x, hx, 1, 1, by simp⟩
        · rintro ⟨b, hb, r, s, rfl⟩
          exact (habs s (r * b) (habs r b hb).1).2
      · rintro ⟨C, rfl⟩ r b hb
        simp only [Set.mem_iUnion, multiples, Set.mem_setOf_eq] at hb ⊢
        rcases hb with ⟨c, hc, u, v, rfl⟩
        exact ⟨⟨c, hc, r * u, v, by simp only [mul_assoc]⟩,
          ⟨c, hc, u, v * r, by rw [mul_assoc]⟩⟩
    · intro habs r x hx
      refine AddSubgroup.closure_induction
        (p := fun y _ => r * y ∈ AddSubgroup.closure B ∧ y * r ∈ AddSubgroup.closure B)
        ?_ ?_ ?_ ?_ hx
      · intro b hb
        exact ⟨AddSubgroup.subset_closure (habs r b hb).1,
          AddSubgroup.subset_closure (habs r b hb).2⟩
      · simp
      · intro y z _ _ ihy ihz
        rw [mul_add, add_mul]
        exact ⟨add_mem ihy.1 ihz.1, add_mem ihy.2 ihz.2⟩
      · intro y _ ihy
        rw [mul_neg, neg_mul]
        exact ⟨neg_mem ihy.1, neg_mem ihy.2⟩
  · intro K R _ _ _ B habs
    have hsmul : ∀ (c : K) (x : R), x ∈ AddSubgroup.closure B → c • x ∈ AddSubgroup.closure B := by
      intro c x hx
      rw [Algebra.smul_def]
      refine AddSubgroup.closure_induction
        (p := fun y _ => algebraMap K R c * y ∈ AddSubgroup.closure B)
        ?_ ?_ ?_ ?_ hx
      · intro b hb
        exact AddSubgroup.subset_closure (habs (algebraMap K R c) b hb).1
      · simp
      · intro y z _ _ ihy ihz
        rw [mul_add]
        exact add_mem ihy ihz
      · intro y _ ihy
        rw [mul_neg]
        exact neg_mem ihy
    let M : Submodule K R :=
      { carrier := AddSubgroup.closure B
        add_mem' := fun ha hb => add_mem ha hb
        zero_mem' := zero_mem _
        smul_mem' := fun c _ hx => hsmul c _ hx }
    apply Set.Subset.antisymm
    · have hle : Submodule.span K B ≤ M :=
        Submodule.span_le.mpr AddSubgroup.subset_closure
      exact hle
    · have hle : AddSubgroup.closure B ≤ (Submodule.span K B).toAddSubgroup :=
        (AddSubgroup.closure_le _).mpr Submodule.subset_span
      exact hle
  · let B : Set (ℚ × ℚ) := {p | p.1 = 0 ∨ p.2 = 0}
    refine ⟨B, ?_, ?_, ?_⟩
    · rintro ⟨r1, r2⟩ ⟨b1, b2⟩ (hb1 | hb2)
      · dsimp only [B, Set.mem_setOf_eq] at hb1 ⊢
        exact ⟨Or.inl (by simp [hb1]), Or.inl (by simp [hb1])⟩
      · dsimp only [B, Set.mem_setOf_eq] at hb2 ⊢
        exact ⟨Or.inr (by simp [hb2]), Or.inr (by simp [hb2])⟩
    · rw [eq_top_iff]
      rintro ⟨x, y⟩ _
      have h1 : (x, (0 : ℚ)) ∈ Submodule.span ℚ B :=
        Submodule.subset_span (Or.inr rfl)
      have h2 : ((0 : ℚ), y) ∈ Submodule.span ℚ B :=
        Submodule.subset_span (Or.inl rfl)
      have heq : (x, y) = (x, (0 : ℚ)) + ((0 : ℚ), y) := by ext <;> simp
      rw [heq]
      exact add_mem h1 h2
    · intro huniv
      have h11 : ((1 : ℚ), (1 : ℚ)) ∈ B := by rw [huniv]; trivial
      rcases h11 with h | h <;> norm_num at h

end OMA.P_mo_408227

theorem OMA.solution : type_of% @OMA.S_mo_408227.main := OMA.P_mo_408227.solution
