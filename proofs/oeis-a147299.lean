import OMAStatements.S_oeis_a147299
import Mathlib

/-!
For `n ≥ 2` the index set `{1, ..., n - 1}` is nonempty, so the supremum of the finitely many
values `radAt n m` is attained at some `m`, and it bounds every value from above.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a147299.main := by
  intro n hn
  have hne : (Finset.Ioo 0 n).Nonempty := ⟨1, Finset.mem_Ioo.mpr ⟨Nat.one_pos, by omega⟩⟩
  constructor
  · obtain ⟨m, hm, hma⟩ :=
      Finset.exists_mem_eq_sup (Finset.Ioo 0 n) hne (OMA.S_oeis_a147299.radAt n)
    exact ⟨m, Finset.mem_Ioo.mp hm, hma.symm⟩
  · rintro _ ⟨m, hm, rfl⟩
    exact Finset.le_sup (f := OMA.S_oeis_a147299.radAt n)
      (Finset.mem_Ioo.mpr (Set.mem_Ioo.mp hm))
