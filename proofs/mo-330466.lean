import OMAStatements.S_mo_330466
import Mathlib

open Function
open OMA.S_mo_330466


theorem OMA.solution : type_of% @OMA.S_mo_330466.main := by
  intro V I G C hd hc
  constructor
  · intro h i j u v hu hv huv
    by_cases hij : i = j
    · subst hij; exact ⟨fun _ => rfl, fun _ => hc i hu hv huv⟩
    · exact ⟨fun ha => (h i j hij u hu v hv ha).elim, fun e => (hij e).elim⟩
  · intro h i j hij u hu v hv ha
    have huv : u ≠ v := by
      rintro rfl
      exact Set.disjoint_left.mp (hd hij) hu hv
    exact hij ((h i j u v hu hv huv).mp ha)
