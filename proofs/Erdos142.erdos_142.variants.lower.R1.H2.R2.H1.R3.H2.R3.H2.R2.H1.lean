import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H2_R2
import Mathlib


namespace OMA.BehrendMaster

open Erdos142 Filter Real

theorem behrend_r3 : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
    (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ))) ≤ (Erdos142.r 3 N : ℝ) := by
  refine ⟨4, by norm_num, Filter.Eventually.of_forall (fun N => ?_)⟩
  have h1 : (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (N : ℝ))) ≤ (rothNumberNat N : ℝ) :=
    Behrend.roth_lower_bound
  have h2 : rothNumberNat N ≤ Erdos142.r 3 N := by
    obtain ⟨S, hS, hcard, hfree⟩ := rothNumberNat_spec N
    let S' : Finset ℕ := S.image (· + 1)
    have hS'_sub : S' ⊆ Finset.Icc 1 N := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have hxN : x < N := Finset.mem_range.mp (hS hx)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hS'_card : S'.card = rothNumberNat N := by
      rw [Finset.card_image_of_injective S (fun _ _ h => by omega), hcard]
    have hS'_free : (S' : Set ℕ).IsAPOfLengthFree (3 : ℕ∞) := by
      rintro T hT ⟨a, d, hTcard, hTeq⟩
      rw [ENat.card_coe_set_eq] at hTcard
      by_contra hnot
      have hd0 : d ≠ 0 := by
        intro hd
        have hTsub : T ⊆ {a} := by
          intro x hx
          rw [hTeq] at hx
          obtain ⟨i, _, rfl⟩ := hx
          simp [hd]
        have hle1 : T.encard ≤ 1 := (Set.encard_le_encard hTsub).trans (by simp)
        rw [hTcard] at hle1
        have : (3 : ℕ) ≤ 1 := by exact_mod_cast hle1
        omega
      have hmem : ∀ i : ℕ, i < 3 → a + i * d ∈ S' := by
        intro i hi
        have hm : a + i * d ∈ T := by rw [hTeq]; exact ⟨i, by exact_mod_cast hi, by simp⟩
        exact Finset.mem_coe.mp (hT hm)
      obtain ⟨x0, hx0, h0⟩ := Finset.mem_image.mp (hmem 0 (by omega))
      obtain ⟨x1, hx1, h1'⟩ := Finset.mem_image.mp (hmem 1 (by omega))
      obtain ⟨x2, hx2, h2'⟩ := Finset.mem_image.mp (hmem 2 (by omega))
      have heq : x0 + x2 = x1 + x1 := by omega
      have hx01 : x0 = x1 := hfree hx0 hx1 hx2 heq
      omega
    rw [← hS'_card]
    unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
    refine le_csSup ?_ ⟨S', hS'_sub, hS'_free, rfl⟩
    refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    simpa using Finset.card_le_card hU
  exact h1.trans (by exact_mod_cast h2)

end OMA.BehrendMaster


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H2_R2.H1 := OMA.BehrendMaster.behrend_r3
