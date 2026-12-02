import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H1_R1

open Finset
open scoped BigOperators

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H1_R1.H1 := by
  intro p _hp G B hG
  by_contra! hlt
  have hne : (Finset.univ : Finset (Fin (5 - 1) → ZMod p)).Nonempty :=
    ⟨fun _ => 0, Finset.mem_univ _⟩
  have hsum :
      ∑ h : Fin (5 - 1) → ZMod p, ∑ x : ZMod p, G x h <
        ∑ _h : Fin (5 - 1) → ZMod p, B * (p : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hne (fun h _ => hlt h)
  rw [Finset.sum_comm] at hsum
  have hcard :
      ∑ _h : Fin (5 - 1) → ZMod p, B * (p : ℝ) = B * (p : ℝ) ^ 5 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    ring
  linarith
