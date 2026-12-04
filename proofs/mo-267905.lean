import OMAStatements.S_mo_267905

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_267905.main := by
  intro A a b c d ha hb hc hd x hx
  have difference_mem (u v : ℤ) (hu : u ∈ A) (hv : v ∈ A) :
      (u + v) - (b + d) ∈ (A + A) - (A + A) :=
    Finset.sub_mem_sub (Finset.add_mem_add hu hv) (Finset.add_mem_add hb hd)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · simpa only [sub_self] using difference_mem b d hb hd
  · convert difference_mem a d ha hd using 1
    ring
  · convert difference_mem b c hb hc using 1
    ring
  · convert difference_mem a c ha hc using 1
    ring
