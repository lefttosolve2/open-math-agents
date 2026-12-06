import OMAReductions.R_mo_496898_R1

theorem OMA.solution : OMA.R_mo_496898_R1.H2 := by
  intro p hp
  have hp2 : 2 ≤ p := hp.two_le
  let S : Finset ℕ := insert 0 ((Finset.range (p - 2)).image (fun m => (m + 2).factorial % p))
  have hS : S.card < (Finset.range p).card := by
    rw [Finset.card_range]
    calc S.card ≤ ((Finset.range (p - 2)).image (fun m => (m + 2).factorial % p)).card + 1 :=
          Finset.card_insert_le 0 _
      _ ≤ (Finset.range (p - 2)).card + 1 :=
          Nat.add_le_add_right Finset.card_image_le 1
      _ = p - 2 + 1 := by rw [Finset.card_range]
      _ < p := by omega
  obtain ⟨c, hc, hcS⟩ := Finset.exists_mem_notMem_of_card_lt_card hS
  refine ⟨⟨c, Finset.mem_range.mp hc⟩, fun n hn => hcS ?_⟩
  have hn' : (n + 2).factorial % p = c := hn
  rw [← hn']
  by_cases hnp : n < p - 2
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hnp, rfl⟩)
  · have hdvd : p ∣ (n + 2).factorial := Nat.dvd_factorial hp.pos (by omega)
    rw [Nat.mod_eq_zero_of_dvd hdvd]
    exact Finset.mem_insert_self _ _
