import OMAStatements.S_mo_429424
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429424.main := by
  show ∃ e : {p : ℂ × ℂ // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1*p.2+1 ≠ 0} ≃
      {p : ℂ × ℂ // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1},
      ∀ p : {p : ℂ × ℂ // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1*p.2+1 ≠ 0},
        (e p).val = (p.val.1, p.val.1*p.val.2+1)
  refine ⟨⟨fun p => ⟨(p.1.1, p.1.1*p.1.2+1), p.2.1, p.2.2.2, ?_⟩,
    fun q => ⟨(q.1.1, (q.1.2-1)/q.1.1), q.2.1, ?_, ?_⟩, ?_, ?_⟩, fun p => rfl⟩
  · intro h
    have h' : p.1.1 * p.1.2 + 1 = 1 := h
    exact mul_ne_zero p.2.1 p.2.2.1 (by linear_combination h')
  · exact div_ne_zero (sub_ne_zero.mpr q.2.2.2) q.2.1
  · have hx : q.1.1 ≠ 0 := q.2.1
    have h : q.1.1 * ((q.1.2-1)/q.1.1) + 1 = q.1.2 := by
      field_simp
      ring
    show q.1.1 * ((q.1.2-1)/q.1.1) + 1 ≠ 0
    rw [h]
    exact q.2.2.1
  · rintro ⟨⟨x, y⟩, hx, hy, hxy⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · show (x*y+1-1)/x = y
      have hx' : x ≠ 0 := hx
      field_simp
      ring
  · rintro ⟨⟨x, z⟩, hx, hz, hz1⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · show x*((z-1)/x)+1 = z
      have hx' : x ≠ 0 := hx
      field_simp
      ring
