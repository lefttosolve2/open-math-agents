import OMAReductions.R_DiophantineTuple_rational_7_tuple_R1

theorem OMA.solution : OMA.R_DiophantineTuple_rational_7_tuple_R1.H1 := by
  classical
  intro a x ha hx hxne hdistinct hax hxx
  let s := Finset.univ.image x
  have inj : Function.Injective x := fun i j eqn => by
    by_contra h
    exact hdistinct i j h eqn
  have ha_out : a ∉ s := by
    rintro ha_mem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha_mem
    exact hxne i hi
  refine ⟨insert a s, ⟨?_, ?_⟩, ?_⟩
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ha
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact hx i
  · intro y hy z hz hne
    rcases Finset.mem_insert.mp hy with rfl | hy
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · exact (hne rfl).elim
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
        exact hax j
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_insert.mp hz with rfl | hz
      · simpa only [mul_comm z] using hax i
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact hxx i j hij
        · exact (hne rfl).elim
        · simpa only [mul_comm (x j)] using hxx j i hji
  · rw [Finset.card_insert_of_notMem ha_out, show s.card = 6 by
      simp [s, Finset.card_image_of_injective _ inj]]
