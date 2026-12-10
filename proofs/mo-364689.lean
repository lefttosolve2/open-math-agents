import OMAStatements.S_mo_364689
import Mathlib

namespace OMAH364689
open OMA.S_mo_364689
open scoped Classical

theorem mem_iff {G : Type*} [Group G] [Fintype G] (x y c : G) :
    c ∈ cosetCut x y ↔ Commute c x ∧ c * (x⁻¹ * y⁻¹ * x * y ^ 2) * c⁻¹ = y := by
  unfold cosetCut
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have e3 : c * x⁻¹ = x⁻¹ * c := h1.inv_right.eq
    have e2 : c * y⁻¹ * (x * y) = x * y * (c * y⁻¹) := h2.eq
    calc c * (x⁻¹ * y⁻¹ * x * y ^ 2) * c⁻¹ = c * x⁻¹ * y⁻¹ * x * (y * y) * c⁻¹ := by rw [pow_two]; group
      _ = x⁻¹ * c * y⁻¹ * x * (y * y) * c⁻¹ := by rw [e3]
      _ = x⁻¹ * (c * y⁻¹ * (x * y)) * y * c⁻¹ := by group
      _ = x⁻¹ * (x * y * (c * y⁻¹)) * y * c⁻¹ := by rw [e2]
      _ = y := by group
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have e3 : c * x⁻¹ = x⁻¹ * c := h1.inv_right.eq
    have k : x⁻¹ * (c * y⁻¹ * (x * y)) * y * c⁻¹ = y := by
      calc x⁻¹ * (c * y⁻¹ * (x * y)) * y * c⁻¹ = x⁻¹ * c * y⁻¹ * x * (y * y) * c⁻¹ := by group
        _ = c * x⁻¹ * y⁻¹ * x * (y * y) * c⁻¹ := by rw [← e3]
        _ = c * (x⁻¹ * y⁻¹ * x * y ^ 2) * c⁻¹ := by rw [pow_two]; group
        _ = y := h2
    show c * y⁻¹ * (x * y) = x * y * (c * y⁻¹)
    calc c * y⁻¹ * (x * y) = x * (x⁻¹ * (c * y⁻¹ * (x * y)) * y * c⁻¹) * (c * y⁻¹) := by group
      _ = x * y * (c * y⁻¹) := by rw [k]

end OMAH364689

open scoped Classical in
open OMA.S_mo_364689 OMAH364689 in
theorem OMA.solution : type_of% @OMA.S_mo_364689.main := by
  intro G _ _ x y
  split_ifs with h
  · obtain ⟨c0, hc0x, hc0⟩ := h
    symm
    refine Finset.card_bij (fun d _ => d * c0) ?_ ?_ ?_
    · intro d hd
      unfold common at hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      rw [mem_iff]
      refine ⟨hd.1.mul_left hc0x, ?_⟩
      have : d * c0 * (x⁻¹ * y⁻¹ * x * y ^ 2) * (d * c0)⁻¹ = d * (c0 * (x⁻¹ * y⁻¹ * x * y ^ 2) * c0⁻¹) * d⁻¹ := by group
      rw [this, hc0, hd.2.eq, mul_inv_cancel_right]
    · intro a _ b _ hab; exact mul_right_cancel hab
    · intro c hc
      rw [mem_iff] at hc
      refine ⟨c * c0⁻¹, ?_, by group⟩
      unfold common
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hc.1.mul_left hc0x.inv_left, ?_⟩
      have h1 : c0⁻¹ * y * c0 = x⁻¹ * y⁻¹ * x * y ^ 2 := by
        calc c0⁻¹ * y * c0 = c0⁻¹ * (c0 * (x⁻¹ * y⁻¹ * x * y ^ 2) * c0⁻¹) * c0 := by rw [hc0]
          _ = x⁻¹ * y⁻¹ * x * y ^ 2 := by group
      show c * c0⁻¹ * y = y * (c * c0⁻¹)
      calc c * c0⁻¹ * y = c * (c0⁻¹ * y * c0) * c⁻¹ * (c * c0⁻¹) := by group
        _ = y * (c * c0⁻¹) := by rw [h1, hc.2]
  · push Not at h
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro c hc
    rw [mem_iff] at hc
    exact h c hc.1 hc.2
