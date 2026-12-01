import OMAStatements.S_oeis_a053510

/-!
A finite check of the 99 listed digits.
-/

open OMA.S_oeis_a053510

theorem OMA.solution : type_of% @OMA.S_oeis_a053510.main := by
  have h : ∀ n ∈ Finset.Icc 1 99, a n < 10 := by decide +kernel
  intro n h1 h2
  exact h n (Finset.mem_Icc.mpr ⟨h1, h2⟩)
