import OMAStatements.S_mo_468146
import Mathlib

namespace OMA.S_mo_468146.Sol

open OMA.S_mo_468146

variable {α : Type*} [DecidableEq α]

lemma mem_columns {S T : Finset α} : T ∈ columns S ↔ T.Nonempty ∧ T ⊆ S := by
  unfold columns
  rw [Finset.mem_erase, Finset.mem_powerset, Finset.nonempty_iff_ne_empty]

lemma sum_ite_mem_cols {β : Type*} [AddCommMonoid β] {S : Finset α} {P : Finset (Finset α)}
    (hP : ∀ T ∈ P, T ∈ columns S) (v : Finset α → β) :
    (∑ T ∈ columns S, if T ∈ P then v T else 0) = ∑ T ∈ P, v T := by
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (fun T hT => hP T hT)]

lemma card_eq_one_iff_existsUnique {β : Type*} (Q : Finset β) :
    Q.card = 1 ↔ ∃! T, T ∈ Q := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, Finset.mem_singleton_self a, fun y hy => Finset.mem_singleton.mp hy⟩
  · rintro ⟨a, ha, huniq⟩
    exact ⟨a, Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun y hy => huniq y hy⟩⟩

lemma forward {S : Finset α} {g : ℕ} {z : Finset α → ℝ} {D : ℝ} {P : Finset (Finset α)}
    (h : PartitionOK S g z D P) : BinaryOK S g z D (fun T => decide (T ∈ P)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hP : ∀ T ∈ P, T ∈ columns S := fun T hT => mem_columns.mpr (h1 T hT)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T hT
    exact hP T (by simpa using hT)
  · intro a ha
    simp only [decide_eq_true_eq]
    have key : (∑ T ∈ columns S, if T ∈ P ∧ a ∈ T then (1 : ℕ) else 0)
        = (P.filter (fun T => a ∈ T)).card := by
      rw [Finset.card_filter, ← sum_ite_mem_cols hP]
      apply Finset.sum_congr rfl
      intro T _
      by_cases hT : T ∈ P <;> simp [hT]
    rw [key, card_eq_one_iff_existsUnique]
    obtain ⟨T, ⟨hT1, hT2⟩, huniq⟩ := h2 a ha
    refine ⟨T, Finset.mem_filter.mpr ⟨hT1, hT2⟩, ?_⟩
    intro y hy
    rw [Finset.mem_filter] at hy
    exact huniq y hy
  · simp only [decide_eq_true_eq]
    rw [sum_ite_mem_cols hP, Finset.sum_const, smul_eq_mul, mul_one]
    exact h3
  · simp only [decide_eq_true_eq]
    rw [sum_ite_mem_cols hP]
    exact h4

lemma backward {S : Finset α} {g : ℕ} {z : Finset α → ℝ} {D : ℝ} {x : Finset α → Bool}
    (h : BinaryOK S g z D x) :
    PartitionOK S g z D ((columns S).filter (fun T => x T = true)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T hT
    exact mem_columns.mp (Finset.mem_filter.mp hT).1
  · intro a ha
    have h := h2 a ha
    rw [← Finset.card_filter, card_eq_one_iff_existsUnique] at h
    obtain ⟨T, hT, huniq⟩ := h
    rw [Finset.mem_filter] at hT
    refine ⟨T, ⟨Finset.mem_filter.mpr ⟨hT.1, hT.2.1⟩, hT.2.2⟩, ?_⟩
    rintro y ⟨hy1, hy2⟩
    rw [Finset.mem_filter] at hy1
    exact huniq y (Finset.mem_filter.mpr ⟨hy1.1, hy1.2, hy2⟩)
  · rw [Finset.card_filter]
    exact h3
  · rw [Finset.sum_filter]
    exact h4

end OMA.S_mo_468146.Sol

open OMA.S_mo_468146 OMA.S_mo_468146.Sol

theorem OMA.solution : type_of% @OMA.S_mo_468146.main := by
  intro α _ S g z u D
  refine ⟨⟨fun P => ⟨fun T => decide (T ∈ P.val), forward P.property⟩,
    fun x => ⟨(columns S).filter (fun T => x.val T = true), backward x.property⟩,
    ?_, ?_⟩, ?_⟩
  · intro P
    apply Subtype.ext
    ext T
    simp only [Finset.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨mem_columns.mpr (P.property.1 T h), h⟩
  · intro x
    apply Subtype.ext
    funext T
    show decide (T ∈ (columns S).filter (fun T => x.val T = true)) = x.val T
    by_cases h : x.val T = true
    · simp [h, x.property.1 T h]
    · simp [h]
  · intro P
    have hP : ∀ T ∈ P.val, T ∈ columns S :=
      fun T hT => mem_columns.mpr (P.property.1 T hT)
    refine ⟨fun T => by simp, ?_, ?_⟩
    · show (∑ T ∈ columns S, if decide (T ∈ P.val) = true then z T else 0) = _
      simp only [decide_eq_true_eq]
      exact sum_ite_mem_cols hP z
    · show (∑ T ∈ columns S, if decide (T ∈ P.val) = true then u T else 0) = _
      simp only [decide_eq_true_eq]
      exact sum_ite_mem_cols hP u
