import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H1_R1_H2_R2
open Finset

/-! Proof of `Erdos142.erdos_142.variants.lower.R31.H1.R1.H2.R2.H1`. -/

namespace OMA.P_Erdos142_erdos_142_variants_lower_R31_H1_R1_H2_R2_H1

open Filter

private theorem main_proof :
    ∀ (N r : ℕ), 0 < r → ∀ c : ℕ → Fin r, ∃ t : Fin r,
      N ≤ ((Icc 1 N).filter fun x => c x = t).card * r := by
  intro N r hr c
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · exact ⟨⟨0, hr⟩, by simp⟩
  · by_contra h
    push Not at h
    have hne : (univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, mem_univ _⟩
    have hsum : ∑ t : Fin r, ((Icc 1 N).filter fun x => c x = t).card = N := by
      have h1 := card_eq_sum_card_fiberwise (s := Icc 1 N)
        (t := (univ : Finset (Fin r))) (f := c) (fun _ _ => mem_univ _)
      rw [Nat.card_Icc] at h1
      omega
    have hlt : ∑ t : Fin r, ((Icc 1 N).filter fun x => c x = t).card * r <
        ∑ _t : Fin r, N :=
      sum_lt_sum_of_nonempty hne (fun t _ => h t)
    rw [← sum_mul, hsum, sum_const, card_univ, Fintype.card_fin,
        smul_eq_mul, mul_comm] at hlt
    omega

end OMA.P_Erdos142_erdos_142_variants_lower_R31_H1_R1_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R1_H2_R2.H1 :=
  OMA.P_Erdos142_erdos_142_variants_lower_R31_H1_R1_H2_R2_H1.main_proof
