import OMAStatements.S_mo_429424
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429424.main := by
  intro S T
  refine ⟨{ toFun := fun p => ⟨(p.val.1, p.val.1*p.val.2+1), p.2.1, p.2.2.2, ?_⟩
            invFun := fun q => ⟨(q.val.1, (q.val.2 - 1)/q.val.1), q.2.1, ?_, ?_⟩
            left_inv := ?_, right_inv := ?_ }, fun p => rfl⟩
  · intro h
    have : p.val.1 * p.val.2 = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact p.2.1 h'
    · exact p.2.2.1 h'
  · have h1 := q.2.1; have h3 := q.2.2.2
    intro h
    rcases div_eq_zero_iff.mp h with h' | h'
    · exact h3 (by linear_combination h')
    · exact h1 h'
  · have h1 := q.2.1
    show q.val.1 * ((q.val.2 - 1)/q.val.1) + 1 ≠ 0
    rw [mul_div_cancel₀ _ h1]; simpa using q.2.2.1
  · intro p
    apply Subtype.ext
    have h1 := p.2.1
    simp only
    ext
    · rfl
    · simp only
      field_simp
      ring
  · intro q
    apply Subtype.ext
    have h1 := q.2.1
    ext
    · rfl
    · simp only
      field_simp
      ring
