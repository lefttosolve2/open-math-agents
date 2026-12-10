import OMAStatements.S_oeis_a036492

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a036492.main) := by
  intro h
  have hn : 35 ∣ Fintype.card (Nat.Partition 4) :=
    h 1 0 0 4 (by decide) (by decide)
  have hb := Fintype.card_le_of_surjective
    (Nat.Partition.ofComposition 4) (Nat.Partition.ofComposition_surj (n := 4))
  rw [composition_card] at hb
  have hp : 0 < Fintype.card (Nat.Partition 4) :=
    Fintype.card_pos_iff.mpr ⟨Nat.Partition.indiscrete 4⟩
  have hl := Nat.le_of_dvd hp hn
  norm_num at hb
  omega
