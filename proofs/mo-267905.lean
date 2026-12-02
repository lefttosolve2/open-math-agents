import OMAStatements.S_mo_267905

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_267905.main := by
  intro A a b c d ha hb hc hd x hx
  have haa : a + a ∈ A + A := Finset.add_mem_add ha ha
  have hab : a + b ∈ A + A := Finset.add_mem_add ha hb
  have hbb : b + b ∈ A + A := Finset.add_mem_add hb hb
  have hcd : c + d ∈ A + A := Finset.add_mem_add hc hd
  have hdd : d + d ∈ A + A := Finset.add_mem_add hd hd
  have hac : a + c ∈ A + A := Finset.add_mem_add ha hc
  have hbd : b + d ∈ A + A := Finset.add_mem_add hb hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · simpa using Finset.sub_mem_sub haa haa
  · simpa using Finset.sub_mem_sub hab hbb
  · simpa using Finset.sub_mem_sub hcd hdd
  · have : a + c - (b + d) = a + c - b - d := by ring
    rw [← this]
    exact Finset.sub_mem_sub hac hbd
