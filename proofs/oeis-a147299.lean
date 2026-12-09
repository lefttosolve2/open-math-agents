import OMAStatements.S_oeis_a147299
import Mathlib

open OMA.S_oeis_a147299
theorem OMA.solution : type_of% @OMA.S_oeis_a147299.main := by
  intro n hn
  have hne : (Finset.Ioo 0 n).Nonempty := ⟨1, by simp; omega⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup _ hne (radAt n)
  refine ⟨⟨m, by simpa using hm, ?_⟩, ?_⟩
  · unfold a
    exact hmax.symm
  · rintro _ ⟨k, hk, rfl⟩
    unfold a
    exact Finset.le_sup (f := radAt n) (by simpa using hk)
