import OMAStatements.S_mo_408227

open OMA.S_mo_408227 in
theorem ideal_part (R : Type) [Ring R] (B : Set R)
    (h : ∀ r b : R, b ∈ B → r * b ∈ B ∧ b * r ∈ B) :
    ∀ r x : R, x ∈ AddSubgroup.closure B →
      r * x ∈ AddSubgroup.closure B ∧ x * r ∈ AddSubgroup.closure B := by
  intro r x hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨AddSubgroup.subset_closure (h r x hx).1, AddSubgroup.subset_closure (h r x hx).2⟩
  | zero => simp
  | add x y _ _ ihx ihy =>
    rw [mul_add, add_mul]; exact ⟨add_mem ihx.1 ihy.1, add_mem ihx.2 ihy.2⟩
  | neg x _ ih =>
    rw [mul_neg, neg_mul]; exact ⟨neg_mem ih.1, neg_mem ih.2⟩

theorem OMA.solution : type_of% @OMA.S_mo_408227.main := by
  refine ⟨fun R _ B => ⟨⟨fun h => ⟨B, ?_⟩, ?_⟩, ideal_part R B⟩, ?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, OMA.S_mo_408227.multiples, Set.mem_ofPred_eq]
    constructor
    · intro hx; exact ⟨x, hx, 1, 1, by simp⟩
    · rintro ⟨b, hb, r, s, rfl⟩
      exact (h s (r * b) (h r b hb).1).2
  · rintro ⟨C, rfl⟩ r b hb
    simp only [Set.mem_iUnion, OMA.S_mo_408227.multiples, Set.mem_ofPred_eq] at hb ⊢
    obtain ⟨c, hc, r', s', rfl⟩ := hb
    exact ⟨⟨c, hc, r * r', s', by simp [mul_assoc]⟩, ⟨c, hc, r', s' * r, by simp [mul_assoc]⟩⟩
  · intro K R _ _ _ B h
    ext x
    constructor
    · intro hx
      simp only [SetLike.mem_coe] at hx ⊢
      induction hx using Submodule.span_induction with
      | mem x hx => exact AddSubgroup.subset_closure hx
      | zero => exact zero_mem _
      | add x y _ _ ihx ihy => exact add_mem ihx ihy
      | smul c x _ ih =>
        rw [Algebra.smul_def]; exact (ideal_part R B h _ x ih).1
    · intro hx
      simp only [SetLike.mem_coe] at hx ⊢
      induction hx using AddSubgroup.closure_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact zero_mem _
      | add x y _ _ ihx ihy => exact add_mem ihx ihy
      | neg x _ ih => exact neg_mem ih
  · refine ⟨{p | p.1 = 0 ∨ p.2 = 0}, ?_, ?_, ?_⟩
    · rintro ⟨a, b⟩ ⟨c, d⟩ hb
      simp only [Set.mem_ofPred_eq, Prod.mk_mul_mk] at hb ⊢
      rcases hb with h | h <;> simp [h]
    · rw [eq_top_iff]
      rintro ⟨a, b⟩ -
      have h1 : ((1 : ℚ), (0 : ℚ)) ∈ Submodule.span ℚ {p : ℚ × ℚ | p.1 = 0 ∨ p.2 = 0} :=
        Submodule.subset_span (by simp)
      have h2 : ((0 : ℚ), (1 : ℚ)) ∈ Submodule.span ℚ {p : ℚ × ℚ | p.1 = 0 ∨ p.2 = 0} :=
        Submodule.subset_span (by simp)
      have := add_mem (Submodule.smul_mem _ a h1) (Submodule.smul_mem _ b h2)
      simpa using this
    · intro hB
      have : ((1 : ℚ), (1 : ℚ)) ∈ {p : ℚ × ℚ | p.1 = 0 ∨ p.2 = 0} := hB ▸ Set.mem_univ _
      simp at this
