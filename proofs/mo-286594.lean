import OMAStatements.S_mo_286594

namespace OMA.P_mo_286594
open OMA.S_mo_286594

theorem solution : ∀ n : ℕ, ∀ s : Finset (Finset (Fin n)), 2 ^ n < 2 * s.card →
    ∃ a ∈ s, ∃ b ∈ s, ∀ i, (i ∈ a ↔ i ∉ b) := by
  intro n s hcard
  let compl : Finset (Fin n) → Finset (Fin n) := fun a => Finset.univ \ a
  have hinj : Function.Injective compl := by
    intro a b hab
    ext i
    have hi : i ∈ Finset.univ \ a ↔ i ∈ Finset.univ \ b := by
      show i ∈ compl a ↔ i ∈ compl b
      rw [hab]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
    exact not_iff_not.mp hi
  let t : Finset (Finset (Fin n)) := s.image compl
  have htcard : t.card = s.card := Finset.card_image_of_injective s hinj
  have hunion : (s ∪ t).card ≤ 2 ^ n := by
    calc (s ∪ t).card ≤ (Finset.univ : Finset (Finset (Fin n))).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ n := by simp
  have hnonempty : (s ∩ t).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hadd := Finset.card_union_add_card_inter s t
    rw [hemp, Finset.card_empty, add_zero, htcard] at hadd
    omega
  obtain ⟨b, hb⟩ := hnonempty
  rw [Finset.mem_inter] at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb.2
  refine ⟨a, ha, compl a, hb.1, fun i => ?_⟩
  simp [compl]

end OMA.P_mo_286594

theorem OMA.solution : type_of% @OMA.S_mo_286594.main := OMA.P_mo_286594.solution
