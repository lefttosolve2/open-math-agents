import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R2

open Finset

private theorem last_block_is_progression (m : ℕ) :
    ((Icc (m + 1) (m + 4) : Finset ℕ) : Set ℕ).IsAPOfLength 4 := by
  refine ⟨m + 1, 1, ?_, ?_⟩
  · simp [Nat.card_Icc]
  · ext x
    simp only [Finset.mem_coe, mem_Icc, Set.mem_ofPred_eq, nsmul_eq_mul, Nat.cast_id, mul_one]
    constructor
    · intro hx
      refine ⟨x - (m + 1), ?_, by omega⟩
      exact_mod_cast (show x - (m + 1) < 4 by omega)
    · rintro ⟨i, hi, rfl⟩
      have hi' : i < 4 := by exact_mod_cast hi
      omega

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R2.H2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro S hS hfree
    by_cases hsmall : N < 4
    · have hcard : S.card ≤ N := by simpa [Nat.card_Icc] using card_le_card hS
      omega
    · let m := N - 4
      have hm : m < N := by dsimp [m]; omega
      have hN : N = m + 4 := by dsimp [m]; omega
      let B := Icc (m + 1) (m + 4)
      let T := S ∩ Icc 1 m
      let U := S ∩ B
      have hT : 4 * T.card ≤ 3 * (m + 3) :=
        ih m hm T inter_subset_right (fun V hV hAP =>
          hfree V (fun x hx => (mem_inter.mp (hV hx)).1) hAP)
      have hB : B.card = 4 := by simp [B, Nat.card_Icc]
      have hU : U.card ≤ 3 := by
        by_contra! hlarge
        have heq : U = B :=
          eq_of_subset_of_card_le inter_subset_right (by omega)
        have hsub : (B : Set ℕ) ⊆ S := fun x hx =>
          (mem_inter.mp (heq.symm ▸ hx)).1
        have hbad := hfree (B : Set ℕ) hsub (last_block_is_progression m)
        norm_num at hbad
      have cover : S ⊆ T ∪ U := by
        intro x hx
        obtain ⟨lo, hi⟩ := mem_Icc.mp (hS hx)
        simp only [T, U, B, mem_union, mem_inter, mem_Icc, hx, true_and]
        omega
      have := (card_le_card cover).trans (card_union_le T U)
      omega
