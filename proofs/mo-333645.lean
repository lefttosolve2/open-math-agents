import OMAStatements.S_mo_333645
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_333645.main := by
  intro G _ _ _ T p ε ⟨a, ha⟩ hp h1 hT
  obtain ⟨C, hC, hm⟩ := (Finset.univ.filter fun C : Finset G => ∀ c ∈ C, ∀ d ∈ C, c ≠ d → Disjoint (T.image (c + ·)) (T.image (d + ·))).exists_max_image Finset.card ⟨∅, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC hm
  have hx (x : G) : ∃ c ∈ C, ∃ a ∈ T, ∃ b ∈ T, c + a - b = x := by
    by_contra h
    have hn : x ∉ C := fun hx => h ⟨x, hx, a, ha, a, ha, by abel⟩
    have D (d) (hd : d ∈ C) : Disjoint (T.image (x + ·)) (T.image (d + ·)) := by
      simp only [Finset.disjoint_left, Finset.mem_image]
      rintro _ ⟨b, hb, rfl⟩ ⟨a, ha, e⟩
      exact h ⟨d, hd, a, ha, b, hb, by rw [e]; abel⟩
    have := hm (insert x C) ?_
    · simp [hn] at this
    simp only [Finset.mem_insert]
    rintro c (rfl | hc) d (rfl | hd) hcd
    exacts [(hcd rfl).elim, D d hd, (D c hc).symm, hC c hc d hd hcd]
  refine ⟨C, hC, ?_, fun c _ => ?_⟩
  · have := (Finset.card_le_card fun x (_ : x ∈ Finset.univ) => by obtain ⟨c, hc, a, ha, b, hb, rfl⟩ := hx x; exact Finset.mem_image.2 ⟨(c, a, b), by simp [*]⟩).trans (Finset.card_image_le (s := C ×ˢ T ×ˢ T) (f := fun v => v.1 + v.2.1 - v.2.2))
    simpa [pow_two, mul_assoc] using this
  have := Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T) p
  simp_all [Finset.filter_mem_eq_inter]
  linarith
