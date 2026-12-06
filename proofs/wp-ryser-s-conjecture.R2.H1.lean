import OMAReductions.R_wp_ryser_s_conjecture_R2
import Mathlib

namespace WpRyserR2H1

open scoped Classical

private theorem solve_H1 : OMA.R_wp_ryser_s_conjecture_R2.H1 := by
  intro r hr V _ _ part H hH_card hpart
  rcases H.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · exact ⟨∅, by simp, ∅, Finset.Subset.refl _, by simp, by simp⟩
  · let pick : {e // e ∈ H} → V := fun e =>
      Classical.choose (hpart e.1 e.2 ⟨0, by omega⟩).exists
    have hpick_mem : ∀ e : {e // e ∈ H}, pick e ∈ e.1 := fun e =>
      (Classical.choose_spec (hpart e.1 e.2 ⟨0, by omega⟩).exists).1
    let T : Finset V := H.attach.image pick
    refine ⟨T, ?_, {e₀}, Finset.singleton_subset_iff.mpr he₀, ?_, ?_⟩
    · intro e he
      refine ⟨pick ⟨e, he⟩, Finset.mem_inter.mpr ⟨hpick_mem ⟨e, he⟩, ?_⟩⟩
      exact Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_attach H ⟨e, he⟩, rfl⟩
    · intro e he f hf hef
      rw [Finset.mem_singleton] at he hf
      exact absurd (he.trans hf.symm) hef
    · rw [Finset.card_singleton, mul_one]
      calc T.card ≤ H.attach.card := Finset.card_image_le
        _ = H.card := Finset.card_attach
        _ ≤ r - 1 := hH_card

end WpRyserR2H1

theorem OMA.solution : OMA.R_wp_ryser_s_conjecture_R2.H1 :=
  WpRyserR2H1.solve_H1
