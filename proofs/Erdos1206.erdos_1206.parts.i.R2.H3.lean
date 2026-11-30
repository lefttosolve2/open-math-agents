import OMAReductions.R_Erdos1206_erdos_1206_parts_i_R2
import Mathlib

/-!
The bridge from a collision-free set `A` of bases to a Sidon set of cubes: take the image of `A`
under cubing. Cubing is injective on the naturals, so the image has the same cardinality, and a
coincidence of two sums of cubes in the image is a cube-sum collision in `A`.
-/

theorem OMA.solution : OMA.R_Erdos1206_erdos_1206_parts_i_R2.H3 := by
  rintro ⟨c, hc, h⟩
  refine ⟨c, hc, h.mono ?_⟩
  rintro N ⟨A, hAN, hA, hcard⟩
  refine ⟨A.image (fun n => n ^ 3), Finset.image_subset_image hAN, ?_, ?_⟩
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hi₁ hj₁ hi₂ hj₂
    obtain ⟨a, ha, rfl⟩ := hi₁
    obtain ⟨c₀, hc₀, rfl⟩ := hj₁
    obtain ⟨b, hb, rfl⟩ := hi₂
    obtain ⟨d, hd, rfl⟩ := hj₂
    rcases hA a ha b hb c₀ hc₀ d hd hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
    · exact Or.inr ⟨by rw [h1], by rw [h2]⟩
  · rw [Finset.card_image_of_injective _ (Nat.pow_left_injective (by norm_num : (3 : ℕ) ≠ 0))]
    exact hcard
