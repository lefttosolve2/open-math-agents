import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R3_H2_R1

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R1.H2.R3.H2.R1.H1
-- Credit: @Kaarssteun

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R3_H2_R1.H1 := by
  intro S T hT
  classical
  have hinj : Set.InjOn (fun t : S × S × S => (t.1, t.2.1)) (T : Set (S × S × S)) := by
    intro t ht u hu htu
    apply hT ht hu
    have htu' : (t.1, t.2.1) = (u.1, u.2.1) := htu
    obtain ⟨h1, h2⟩ := Prod.mk.inj htu'
    simp only [h1, h2]
  have h := Finset.card_le_card_of_injOn (s := T) (t := (Finset.univ : Finset (S × S)))
    (fun t : S × S × S => (t.1, t.2.1)) (fun _ _ => Finset.mem_univ _) hinj
  simpa [Finset.card_univ, Fintype.card_prod, pow_two] using h
