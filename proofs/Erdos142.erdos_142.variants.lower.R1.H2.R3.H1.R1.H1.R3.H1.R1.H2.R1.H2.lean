import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H2_R1
import Mathlib

-- Credit: @DPS0340

namespace OMA.Proof_Erdos142_Up77982_H2

open Finset
open scoped Classical

theorem solution_aux :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H2_R1.H2 := by
  intro k N p hk hp h2Np S hS hfree
  rintro ⟨a, d, hd0, hmem⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hex : ∀ i : ℕ, ∃ x : ℕ, i < k → x ∈ S ∧ (x : ZMod p) = a + (i : ZMod p) * d := by
    intro i
    by_cases hi : i < k
    · obtain ⟨x, hxS, hxeq⟩ := Finset.mem_image.mp (hmem i hi)
      exact ⟨x, fun _ => ⟨hxS, hxeq⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose x hx using hex
  have hxS : ∀ i < k, x i ∈ S := fun i hi => (hx i hi).1
  have hxmod : ∀ i < k, (x i : ZMod p) = a + (i : ZMod p) * d := fun i hi => (hx i hi).2
  have hxle : ∀ i < k, x i ≤ N := fun i hi => (Finset.mem_Icc.mp (hS (hxS i hi))).2
  have hx01_ne : x 0 ≠ x 1 := by
    intro h01
    have hm0 := hxmod 0 (by omega)
    have hm1 := hxmod 1 (by omega)
    rw [h01] at hm0
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at hm0 hm1
    have : d = 0 := by linear_combination hm1.symm.trans hm0
    exact hd0 this
  rcases lt_or_gt_of_ne hx01_ne with hlt | hgt
  · let D : ℕ := x 1 - x 0
    have hD_pos : 0 < D := by dsimp only [D]; omega
    have hD_le : D ≤ N := by have := hxle 1 (by omega); dsimp only [D]; omega
    have hD_mod : (D : ZMod p) = d := by
      have h1 : x 0 + D = x 1 := by dsimp only [D]; omega
      have hc : ((x 0 + D : ℕ) : ZMod p) = (x 1 : ZMod p) := by rw [h1]
      push_cast at hc
      rw [hxmod 0 (by omega), hxmod 1 (by omega)] at hc
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at hc
      linear_combination hc
    have hstep : ∀ i : ℕ, i + 1 < k → x (i + 1) = x i + D := by
      intro i hi
      have hcast : ((x (i + 1) : ℕ) : ZMod p) = ((x i + D : ℕ) : ZMod p) := by
        push_cast
        rw [hxmod (i + 1) hi, hxmod i (by omega), hD_mod]
        push_cast; ring
      have hv := congrArg ZMod.val hcast
      have hl1 : x (i + 1) < p := lt_of_le_of_lt (hxle (i + 1) hi) (by omega)
      have hl2 : x i + D < p := by have := hxle i (by omega); omega
      rwa [ZMod.val_natCast_of_lt hl1, ZMod.val_natCast_of_lt hl2] at hv
    have hrec : ∀ i : ℕ, i < k → x i = x 0 + i * D := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        rw [hstep i hi, ih (by omega)]
        ring
    exact hfree ⟨x 0, D, hD_pos, fun i hi => by rw [← hrec i hi]; exact hxS i hi⟩
  · let D : ℕ := x 0 - x 1
    have hD_pos : 0 < D := by dsimp only [D]; omega
    have hD_le : D ≤ N := by have := hxle 0 (by omega); dsimp only [D]; omega
    have hD_mod : (D : ZMod p) = -d := by
      have h1 : x 1 + D = x 0 := by dsimp only [D]; omega
      have hc : ((x 1 + D : ℕ) : ZMod p) = (x 0 : ZMod p) := by rw [h1]
      push_cast at hc
      rw [hxmod 0 (by omega), hxmod 1 (by omega)] at hc
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at hc
      linear_combination hc
    have hstep : ∀ i : ℕ, i + 1 < k → x (i + 1) + D = x i := by
      intro i hi
      have hcast : ((x (i + 1) + D : ℕ) : ZMod p) = ((x i : ℕ) : ZMod p) := by
        push_cast
        rw [hxmod (i + 1) hi, hxmod i (by omega), hD_mod]
        push_cast; ring
      have hv := congrArg ZMod.val hcast
      have hl1 : x (i + 1) + D < p := by have := hxle (i + 1) hi; omega
      have hl2 : x i < p := lt_of_le_of_lt (hxle i (by omega)) (by omega)
      rwa [ZMod.val_natCast_of_lt hl1, ZMod.val_natCast_of_lt hl2] at hv
    have hrec : ∀ j : ℕ, j < k → x (k - 1 - j) = x (k - 1) + j * D := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have h1 : (k - 1 - (j + 1)) + 1 = k - 1 - j := by omega
        have hs := hstep (k - 1 - (j + 1)) (by omega)
        rw [h1] at hs
        have h2 := ih (by omega)
        rw [← hs, h2]
        ring
    exact hfree ⟨x (k - 1), D, hD_pos, fun j hj => by
      rw [← hrec j hj]
      exact hxS (k - 1 - j) (by omega)⟩

end OMA.Proof_Erdos142_Up77982_H2

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H2_R1.H2 :=
  OMA.Proof_Erdos142_Up77982_H2.solution_aux
