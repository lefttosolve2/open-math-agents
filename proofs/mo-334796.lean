import OMAStatements.S_mo_334796
import Mathlib
open OMA.S_mo_334796
theorem OMA.solution : type_of% @OMA.S_mo_334796.main := by
  intro F _ n _ c hc i s k t hk ht
  have bound (m : ℕ) : c s ≤ c (s+m)+m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h := (hc (s+m)).2
      rw [add_assoc] at h
      rw [Nat.cast_succ]
      omega
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨j,a,b,l,hl,rfl⟩
    apply Submodule.subset_span
    have h := bound b.val
    rw [b.property.1] at h
    have ha := a.property.2.2
    exact ⟨⟨l, by omega⟩, rfl⟩
  · apply Submodule.span_le.mpr
    rintro v ⟨⟨l,hl⟩,rfl⟩
    apply Submodule.subset_span
    refine ⟨s, ⟨l.val,l.property.1, lt_of_lt_of_le l.property.2.1 ht.2, hl⟩, ⟨0, by simp, by omega, by simpa using ht.2⟩, l, by simp, rfl⟩
