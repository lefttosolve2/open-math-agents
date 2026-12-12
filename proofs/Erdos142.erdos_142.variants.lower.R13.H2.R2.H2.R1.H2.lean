import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H2_R2_H2_R1
open Finset

/-! Proof of `Erdos142.erdos_142.variants.lower.R13.H2.R2.H2.R1.H2`. -/

namespace OMA.P_Erdos142_erdos_142_variants_lower_R13_H2_R2_H2_R1_H2

open Filter

private theorem main_proof :
    ∀ (N m : ℕ) (col : ℕ → Fin m), ∃ c : Fin m,
      N ≤ m * ((Icc 1 N).filter (fun x => col x = c)).card := by
  intro N m col
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Fin.elim0 (col 0)
  · rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · exact ⟨⟨0, hm⟩, by simp⟩
    · by_contra h
      push Not at h
      have hne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, mem_univ _⟩
      have hsum : ∑ c : Fin m, ((Icc 1 N).filter (fun x => col x = c)).card = N := by
        have h1 := card_eq_sum_card_fiberwise (s := Icc 1 N)
          (t := (univ : Finset (Fin m))) (f := col) (fun _ _ => mem_univ _)
        rw [Nat.card_Icc] at h1
        omega
      have hlt : ∑ c : Fin m, m * ((Icc 1 N).filter (fun x => col x = c)).card <
          ∑ _c : Fin m, N :=
        sum_lt_sum_of_nonempty hne (fun c _ => h c)
      rw [← mul_sum, hsum, sum_const, card_univ, Fintype.card_fin,
          smul_eq_mul] at hlt
      omega

end OMA.P_Erdos142_erdos_142_variants_lower_R13_H2_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R2_H2_R1.H2 :=
  OMA.P_Erdos142_erdos_142_variants_lower_R13_H2_R2_H2_R1_H2.main_proof
