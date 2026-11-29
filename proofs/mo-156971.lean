import OMAStatements.S_mo_156971

open OMA.S_mo_156971 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156971.main) := by
  intro h
  let X : Finset (Finset (Fin 4)) := {{0,1,2},{0,1,3},{0,2,3},{1,2,3}}
  have hli : LinearIndependent (ZMod 2) (fun s : X => indicator (s : Finset (Fin 4))) := by
    rw [Fintype.linearIndependent_iff]
    have : ∀ g : X → ZMod 2, ∑ s : X, g s • indicator (s : Finset (Fin 4)) = 0 → ∀ s, g s = 0 := by
      decide +kernel
    exact this
  obtain ⟨n, x, hX, hch⟩ := (h 4 X).2 hli
  have hcard : X.card = 4 := by decide
  have hn : 4 ≤ n := by
    have h1 : X.card ≤ n := by
      rw [hX]
      exact (Finset.card_image_le).trans (by simp)
    omega
  have hmem : x 0 ∈ X := by
    rw [hX]
    exact Finset.mem_image.2 ⟨0, by simp; omega, rfl⟩
  have h3 : (x 0).card = 3 := by
    have : ∀ s ∈ X, s.card = 3 := by decide
    exact this _ hmem
  have c1 : (Finset.range 1).sup x ⊂ (Finset.range 2).sup x := hch 1 (by omega)
  have c2 : (Finset.range 2).sup x ⊂ (Finset.range 3).sup x := hch 2 (by omega)
  have e1 : (Finset.range 1).sup x = x 0 := by simp
  rw [e1] at c1
  have d1 := Finset.card_lt_card c1
  have d2 := Finset.card_lt_card c2
  have d3 := Finset.card_le_univ ((Finset.range 3).sup x)
  simp only [Fintype.card_fin] at d3
  omega
