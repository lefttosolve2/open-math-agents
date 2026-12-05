import OMAStatements.S_mo_381732

namespace OMA.P_mo_381732

open OMA.S_mo_381732

theorem solution : type_of% @OMA.S_mo_381732.main := by
  intro n hn
  constructor
  · intro x y hx hy
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hy i)
  · let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hne : i0 ≠ i1 := by
      intro h
      have := congr_arg Fin.val h
      simp [i0, i1] at this
    refine ⟨Pi.single i0 1, Pi.single i1 1, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; by_cases h : i = i0 <;> simp [Pi.single_apply, h]
    · intro i; by_cases h : i = i1 <;> simp [Pi.single_apply, h]
    · unfold dot
      simp [Pi.single_apply]
    · unfold dot
      simp [Pi.single_apply]
    · unfold dot
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h : i = i0
      · subst h; simp [Pi.single_apply, hne]
      · simp [Pi.single_apply, h]


end OMA.P_mo_381732

theorem OMA.solution : type_of% @OMA.S_mo_381732.main :=
  OMA.P_mo_381732.solution
