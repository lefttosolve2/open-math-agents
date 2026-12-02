import OMAStatements.S_mo_265118
import Mathlib

namespace OMA.W215_265118

theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

theorem exists_d {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i j : Fin n)
    (c0 : C) (h0 : c0.val i = 1) (c : C) (hc : c.val i ≠ c.val j) :
    ∃ d : C, d.val i = 1 ∧ d.val j = 0 := by
  rcases zmod2_cases (c.val i) with h1 | h1 <;> rcases zmod2_cases (c.val j) with h2 | h2
  · exact absurd (h1.trans h2.symm) hc
  · rcases zmod2_cases (c0.val j) with h3 | h3
    · exact ⟨c0, h0, h3⟩
    · refine ⟨c0 + c, ?_, ?_⟩
      · simp [h0, h1]
      · simp only [Submodule.coe_add, Pi.add_apply, h3, h2]; rfl
  · exact ⟨c, h1, h2⟩
  · exact absurd (h1.trans h2.symm) hc

end OMA.W215_265118

open OMA.W215_265118 in
theorem OMA.solution : type_of% @OMA.S_mo_265118.main := by
  intro n C i
  constructor
  · rintro ⟨T, hT, h⟩
    have hi := congrFun h i
    simp only [Pi.single_eq_same] at hi
    have hall : ∀ c ∈ T, c.val i = 1 := by
      intro c hc
      rcases zmod2_cases (c.val i) with h1 | h1
      · rw [Finset.prod_eq_zero hc h1] at hi
        exact absurd hi (by decide)
      · exact h1
    obtain ⟨c, hc⟩ := hT
    refine ⟨⟨c, hall c hc⟩, ?_⟩
    intro j hj
    have hjv := congrFun h j
    simp only [Pi.single_eq_of_ne hj] at hjv
    obtain ⟨d, hd, hd0⟩ := Finset.prod_eq_zero_iff.mp hjv
    refine ⟨d, ?_⟩
    rw [hall d hd, hd0]
    decide
  · rintro ⟨⟨c0, h0⟩, hj⟩
    have key : ∀ j, ∃ d : C, d.val i = 1 ∧ (j ≠ i → d.val j = 0) := by
      intro j
      by_cases hji : j = i
      · exact ⟨c0, h0, fun h => absurd hji h⟩
      · obtain ⟨c, hc⟩ := hj j hji
        obtain ⟨d, hd1, hd2⟩ := exists_d C i j c0 h0 c hc
        exact ⟨d, hd1, fun _ => hd2⟩
    choose D hD1 hD2 using key
    refine ⟨Finset.univ.image D, ⟨D i, Finset.mem_image_of_mem D (Finset.mem_univ i)⟩, ?_⟩
    funext k
    by_cases hk : k = i
    · subst hk
      simp only [Pi.single_eq_same]
      apply Finset.prod_eq_one
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact hD1 j
    · simp only [Pi.single_eq_of_ne hk]
      exact Finset.prod_eq_zero (Finset.mem_image_of_mem D (Finset.mem_univ k)) (hD2 k hk)

