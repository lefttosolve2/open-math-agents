import OMAStatements.S_mo_408227
open OMA.S_mo_408227
namespace OMAAux_S_mo_408227

theorem main_aux :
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
      Submodule.span ℚ B = ⊤ ∧ B ≠ Set.univ)  := by
  have hclos : ∀ (R : Type) [Ring R] (B : Set R),
      (∀ r b : R, b ∈ B → r * b ∈ B ∧ b * r ∈ B) →
      ∀ r x : R, x ∈ AddSubgroup.closure B →
        r * x ∈ AddSubgroup.closure B ∧ x * r ∈ AddSubgroup.closure B := by
    intro R _ B h r x hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      exact ⟨AddSubgroup.subset_closure (h r y hy).1, AddSubgroup.subset_closure (h r y hy).2⟩
    | zero => simp
    | add a b _ _ ha hb =>
      rw [mul_add, add_mul]
      exact ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
    | neg a _ ha =>
      rw [mul_neg, neg_mul]
      exact ⟨neg_mem ha.1, neg_mem ha.2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro R _ B
    refine ⟨?_, hclos R B⟩
    constructor
    · intro h
      refine ⟨B, ?_⟩
      ext x
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · intro hx
        exact ⟨x, hx, 1, 1, by simp⟩
      · rintro ⟨b, hb, r, s, rfl⟩
        exact (h s _ (h r b hb).1).2
    · rintro ⟨C, rfl⟩ r b hb
      simp only [Set.mem_iUnion, exists_prop] at hb ⊢
      obtain ⟨c, hc, u, w, rfl⟩ := hb
      exact ⟨⟨c, hc, r * u, w, by simp only [mul_assoc]⟩, ⟨c, hc, u, w * r, by simp only [mul_assoc]⟩⟩
  · intro K R _ _ _ B h
    apply Set.Subset.antisymm
    · intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy => exact AddSubgroup.subset_closure hy
      | zero => exact zero_mem _
      | add a b _ _ ha hb => exact add_mem ha hb
      | smul k a _ ha =>
        rw [Algebra.smul_def]
        exact (hclos R B h (algebraMap K R k) a ha).1
    · intro x hx
      change x ∈ Submodule.span K B
      have : AddSubgroup.closure B ≤ (Submodule.span K B).toAddSubgroup := by
        rw [AddSubgroup.closure_le]
        exact Submodule.subset_span
      exact this hx
  · refine ⟨{p | p.1 = 0 ∨ p.2 = 0}, ?_, ?_, ?_⟩
    · intro r b hb
      simp only [Set.mem_setOf_eq, Prod.fst_mul, Prod.snd_mul] at hb ⊢
      rcases hb with h | h <;> simp [h]
    · rw [eq_top_iff]
      rintro ⟨a, b⟩ -
      have h1 : ((a, 0) : ℚ × ℚ) ∈ Submodule.span ℚ {p : ℚ × ℚ | p.1 = 0 ∨ p.2 = 0} :=
        Submodule.subset_span (Or.inr rfl)
      have h2 : ((0, b) : ℚ × ℚ) ∈ Submodule.span ℚ {p : ℚ × ℚ | p.1 = 0 ∨ p.2 = 0} :=
        Submodule.subset_span (Or.inl rfl)
      simpa using add_mem h1 h2
    · intro h
      have : ((1, 1) : ℚ × ℚ) ∈ {p : ℚ × ℚ | p.1 = 0 ∨ p.2 = 0} := by rw [h]; trivial
      simp at this
end OMAAux_S_mo_408227

theorem OMA.solution : type_of% @OMA.S_mo_408227.main := by exact @OMAAux_S_mo_408227.main_aux
