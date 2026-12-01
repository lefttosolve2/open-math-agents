import OMAStatements.S_mo_357536
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_357536.main := by
  intro n v w
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with h | h
    · subst x
      have ha : v + w ∈ Submodule.span (ZMod 2) ({v + w, w} : Set (Fin n → ZMod 2)) := Submodule.subset_span (by simp)
      have hb : w ∈ Submodule.span (ZMod 2) ({v + w, w} : Set (Fin n → ZMod 2)) := Submodule.subset_span (by simp)
      simpa using Submodule.sub_mem _ ha hb
    · have e : x = w := h
      subst x
      exact Submodule.subset_span (by simp)
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with h | h
    · subst x
      exact Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    · have e : x = w := h
      subst x
      exact Submodule.subset_span (by simp)