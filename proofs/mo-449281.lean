import OMAStatements.S_mo_449281
import Mathlib
open OMA.S_mo_449281
private def f {n} : Quad n → Quad n := fun (a,b,c,d) =>
  if a = c then (a,b,d,c) else (a,c,d,b)
private def g {n} : Quad n → Quad n := fun (a,b,c,d) =>
  if a = d then (a,b,d,c) else (a,d,b,c)
theorem OMA.solution : type_of% @OMA.S_mo_449281.main := by
  intro n hn
  apply Finset.sum_bij' (fun q _ => f q) (fun q _ => g q)
  · rintro ⟨a,b,c,d⟩ h
    simp [nested] at h
    by_cases e : a = c <;> simp [f, tableaux, e, *] at * <;> omega
  · rintro ⟨a,b,c,d⟩ h
    simp [tableaux] at h
    by_cases e : a = d <;> simp [g, nested, e, *] at * <;> omega
  · rintro ⟨a,b,c,d⟩ h
    simp [nested] at h
    have ne : a ≠ b := ne_of_lt h.1
    by_cases e : a = c <;> simp [g,f,e,ne]
  · rintro ⟨a,b,c,d⟩ h
    simp [tableaux] at h
    have ne : a ≠ b := ne_of_lt h.1
    by_cases e : a = d <;> simp [f,g,e,ne]
  · rintro ⟨a,b,c,d⟩ h
    by_cases e : a = c <;> simp [mon,f,e] <;> ring
