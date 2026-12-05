import OMAStatements.S_arxiv_1904_00702
import Mathlib
open Polynomial

theorem OMA.aux (z : ℂ) (hz : z ≠ 0) : ∀ (n : ℕ) (F : ℂ[X]), F.natDegree = n → F ≠ 0 →
    F.rootMultiplicity z + 1 ≤ F.support.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F hn hF
    by_cases h0 : F.coeff 0 = 0
    · obtain ⟨G, rfl⟩ : ∃ G : ℂ[X], F = G * X := by
        refine ⟨F.divX, ?_⟩
        have h := F.divX_mul_X_add
        rw [h0, C_0, add_zero] at h
        exact h.symm
      have hG : G ≠ 0 := left_ne_zero_of_mul hF
      have hdeg : G.natDegree < n := by
        rw [← hn, natDegree_mul_X hG]; omega
      have hsupp : (G * X).support = G.support.image (· + 1) := by
        ext m
        cases m with
        | zero => simp
        | succ m => simp [coeff_mul_X]
      have hcard : (G * X).support.card = G.support.card := by
        rw [hsupp, Finset.card_image_of_injective _ (add_left_injective 1)]
      have hX : rootMultiplicity z (X : ℂ[X]) = 0 :=
        rootMultiplicity_eq_zero (by simpa [IsRoot] using hz)
      rw [rootMultiplicity_mul hF, hX, add_zero, hcard]
      exact ih _ hdeg G rfl hG
    · by_cases hd : derivative F = 0
      · have hnd : F.natDegree = 0 := derivative_eq_zero.1 hd
        have hroot : ¬ IsRoot F z := by
          rw [eq_C_of_natDegree_eq_zero hnd]
          simpa [IsRoot] using h0
        rw [rootMultiplicity_eq_zero hroot]
        exact Finset.card_pos.2 (nonempty_support_iff.2 hF)
      · have hnd : F.natDegree ≠ 0 := by
          intro h
          apply hd
          rw [eq_C_of_natDegree_eq_zero h, derivative_C]
        have hlt : (derivative F).natDegree < n := hn ▸ natDegree_derivative_lt hnd
        have hIH := ih _ hlt (derivative F) rfl hd
        have hsupp : F.support.erase 0 = (derivative F).support.image (· + 1) := by
          ext m
          cases m with
          | zero => simp
          | succ m =>
            have h := mem_support_derivative (p := F) (n := m)
            rw [mem_support_iff, mem_support_iff] at h
            simpa using h.symm
        have hcard : F.support.card = (derivative F).support.card + 1 := by
          have h1 := Finset.card_erase_of_mem (mem_support_iff.2 h0)
          rw [hsupp, Finset.card_image_of_injective _ (add_left_injective 1)] at h1
          have := Finset.card_pos.2 (nonempty_support_iff.2 hF)
          omega
        have hsub := rootMultiplicity_sub_one_le_derivative_rootMultiplicity F z
        omega

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_00702.main := by
  intro F z hF hz _
  have := OMA.aux z hz _ F rfl hF
  omega
