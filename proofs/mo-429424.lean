import OMAStatements.S_mo_429424
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429424.main := by
  intro S T
  refine ⟨⟨fun p => ⟨(p.val.1, p.val.1*p.val.2+1), p.2.1, p.2.2.2, ?_⟩,
    fun q => ⟨(q.val.1, (q.val.2 - 1)/q.val.1), q.2.1, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro h
    have := p.2.2.1
    apply this
    have h2 : p.val.1 * p.val.2 = 0 := by linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 p.2.1
    · exact h3
  · have h1 := q.2.1
    have h3 := q.2.2.2
    exact div_ne_zero (sub_ne_zero.mpr h3) h1
  · have h1 := q.2.1
    have h2 := q.2.2.1
    simp only
    rw [mul_div_cancel₀ _ h1]
    simpa using h2
  · intro p
    apply Subtype.ext
    simp only
    ext
    · rfl
    · simp only
      have h1 := p.2.1
      field_simp
      ring
  · intro q
    apply Subtype.ext
    simp only
    ext
    · rfl
    · simp only
      have h1 := q.2.1
      rw [mul_div_cancel₀ _ h1]
      ring
  · intro p; rfl

