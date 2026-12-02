import OMAStatements.S_mo_267905

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_267905.main := by
  intro A a b c d ha hb hc hd
  have hmem : ∀ p q r s : ℤ, p ∈ A → q ∈ A → r ∈ A → s ∈ A →
      p + q - (r + s) ∈ (A + A) - (A + A) := by
    intro p q r s hp hq hr hs
    exact Finset.sub_mem_sub (Finset.add_mem_add hp hq) (Finset.add_mem_add hr hs)
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · convert hmem a a a a ha ha ha ha using 1; ring
  · convert hmem a a b a ha ha hb ha using 1; ring
  · convert hmem c a d a hc ha hd ha using 1; ring
  · convert hmem a c b d ha hc hb hd using 1; ring
