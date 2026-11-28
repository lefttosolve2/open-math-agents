import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3
import Mathlib.Combinatorics.Additive.Energy

/-! Cauchy–Schwarz for the additive energy of a finite sumset. -/

open Finset
open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3.H2 := by
  intro N A small
  let S := (A ×ˢ A).image (fun p => p.1+p.2)
  let E := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun p => p.1.1+p.1.2=p.2.1+p.2.2)
  change S.card^2 ≤ N*A.card at small
  change A.card^7 ≤ N*E.card^2
  have hadd : A+A = S := by
    ext x
    simp only [S, mem_add, mem_image, Prod.exists, mem_product]
    constructor
    · rintro ⟨a,ha,b,hb,h⟩
      exact ⟨a,b,⟨ha,hb⟩,h⟩
    · rintro ⟨a,b,⟨ha,hb⟩,h⟩
      exact ⟨a,ha,b,hb,h⟩
  have energy : A.card^4 ≤ S.card*E.card := by
    have h := le_card_add_mul_addEnergy A A
    rw [hadd, addEnergy_eq_card_filter] at h
    calc
      A.card^4 = A.card^2*A.card^2 := by ring
      _ ≤ _ := h
  by_cases hz : A.card = 0
  · simp [hz]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hz)
  calc
    A.card^7*A.card = (A.card^4)^2 := by ring
    _ ≤ (S.card*E.card)^2 := Nat.pow_le_pow_left energy 2
    _ = S.card^2*E.card^2 := by ring
    _ ≤ (N*A.card)*E.card^2 := Nat.mul_le_mul_right _ small
    _ = (N*E.card^2)*A.card := by ring
