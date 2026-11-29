import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R2.H1.R3.H2

Credit: @DPS0340
-/

namespace W16P_Erdos101_R3H2R3H2R3H3R2H1R3H2

open EuclideanGeometry Finset
open scoped BigOperators Classical

theorem sol : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3.H2 := by
  intro U Δ v w hΔ hvw
  symm
  refine Finset.card_bij (fun u _ => ({v, w, u} : Finset ℝ²)) ?_ ?_ ?_
  · intro u hu
    obtain ⟨_, _, _, hmem⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hmem, by simp, by simp⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    obtain ⟨_, h1v, h1w, _⟩ := Finset.mem_filter.mp hu₁
    obtain ⟨_, h2v, h2w, _⟩ := Finset.mem_filter.mp hu₂
    have hmem : u₁ ∈ ({v, w, u₂} : Finset ℝ²) := by
      rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact absurd rfl h1v
    · exact absurd rfl h1w
    · rfl
  · intro s hs
    obtain ⟨hsΔ, hvs, hws⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsU, hs3⟩ := Finset.mem_powersetCard.mp (hΔ hsΔ)
    let r := (s.erase v).erase w
    have hr_card : r.card = 1 := by
      have hw_er : w ∈ s.erase v := Finset.mem_erase.mpr ⟨hvw.symm, hws⟩
      rw [Finset.card_erase_of_mem hw_er, Finset.card_erase_of_mem hvs, hs3]
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hr_card
    have hu_mem : u ∈ r := by rw [hu_eq]; exact Finset.mem_singleton_self u
    have h1 := Finset.mem_erase.mp hu_mem
    have h2 := Finset.mem_erase.mp h1.2
    have huw : u ≠ w := h1.1
    have huv : u ≠ v := h2.1
    have hus : u ∈ s := h2.2
    have hs_eq : ({v, w, u} : Finset ℝ²) = s := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl) <;> assumption
      · intro hxs
        by_cases hxv : x = v
        · left; exact hxv
        · by_cases hxw : x = w
          · right; left; exact hxw
          · right; right
            have hxr : x ∈ r := Finset.mem_erase.mpr ⟨hxw, Finset.mem_erase.mpr ⟨hxv, hxs⟩⟩
            rw [hu_eq] at hxr
            exact Finset.mem_singleton.mp hxr
    refine ⟨u, Finset.mem_filter.mpr ⟨hsU hus, huv, huw, hs_eq.symm ▸ hsΔ⟩, hs_eq⟩

end W16P_Erdos101_R3H2R3H2R3H3R2H1R3H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3.H2 :=
  W16P_Erdos101_R3H2R3H2R3H3R2H1R3H2.sol
