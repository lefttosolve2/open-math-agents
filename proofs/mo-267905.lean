import OMAStatements.S_mo_267905

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_267905.main := by
  intro A a b c d ha hb hc hd x hx
  have hmem : ∀ p q r s, p ∈ A → q ∈ A → r ∈ A → s ∈ A →
      (p + q) - (r + s) ∈ (A + A) - (A + A) := fun p q r s hp hq hr hs =>
    Finset.sub_mem_sub (Finset.add_mem_add hp hq) (Finset.add_mem_add hr hs)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h := hmem a a a a ha ha ha ha
    rwa [show a + a - (a + a) = 0 by ring] at h
  · have h := hmem a c b c ha hc hb hc
    rwa [show a + c - (b + c) = a - b by ring] at h
  · have h := hmem c a d a hc ha hd ha
    rwa [show c + a - (d + a) = c - d by ring] at h
  · have h := hmem a c b d ha hc hb hd
    rwa [show a + c - (b + d) = a + c - b - d by ring] at h
