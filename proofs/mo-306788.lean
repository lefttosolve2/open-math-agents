import OMAStatements.S_mo_306788
import Mathlib

/-!
Every element of a quotient is a class `mk r`. The diagonal sends `mk r` to `(mk r, mk r)` and the
difference sends `(mk r, mk s)` to `mk (r - s)`. Injectivity is `r ∈ A ∧ r ∈ B → r ∈ A ⊓ B`;
surjectivity takes `(mk r, 0)`; for exactness, if `r - s = a + b` with `a ∈ A`, `b ∈ B`, then
`(mk r, mk s)` is the diagonal image of `mk (r - a)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_306788.main := by
  intro X I J U A B diagonal difference
  have hd : ∀ r, diagonal (Ideal.Quotient.mk (A ⊓ B) r) =
      (Ideal.Quotient.mk A r, Ideal.Quotient.mk B r) := fun _ => rfl
  have hf : ∀ r s, difference (Ideal.Quotient.mk A r, Ideal.Quotient.mk B s) =
      Ideal.Quotient.mk (A ⊔ B) (r - s) := by
    intro r s
    show Ideal.Quotient.mk (A ⊔ B) r + -Ideal.Quotient.mk (A ⊔ B) s = _
    rw [← sub_eq_add_neg, ← map_sub]
  refine ⟨?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hd, Prod.mk_eq_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_inf.mpr hx)
  · intro y
    obtain ⟨y1, y2⟩ := y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y1
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y2
    rw [hf, Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro h
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h
      refine ⟨Ideal.Quotient.mk _ (r - a), ?_⟩
      rw [hd, Prod.mk.injEq, Ideal.Quotient.eq, Ideal.Quotient.eq]
      have e : r - a - s = b := by linear_combination -hab
      rw [sub_sub_cancel_left, e]
      exact ⟨A.neg_mem ha, hb⟩
    · rintro ⟨x, hx⟩
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [hd, Prod.mk.injEq, Ideal.Quotient.eq, Ideal.Quotient.eq] at hx
      have e : r - s = -(t - r) + (t - s) := by ring
      rw [e]
      exact add_mem (Ideal.mem_sup_left (A.neg_mem hx.1)) (Ideal.mem_sup_right hx.2)
  · intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨(Ideal.Quotient.mk A r, Ideal.Quotient.mk B 0), by rw [hf, sub_zero]⟩
