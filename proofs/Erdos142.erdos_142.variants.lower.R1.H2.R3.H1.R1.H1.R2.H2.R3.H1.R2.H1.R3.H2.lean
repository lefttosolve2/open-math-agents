import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R3.H2 := by
  intro N A hN hA
  refine ⟨fun t ht => ?_, ?_⟩
  · have h4 : 4 * (N / 4) ≤ N := Nat.mul_div_le N 4
    have : t * (N / 4) + (N / 4) ≤ 4 * (N / 4) := by
      have : (t + 1) * (N / 4) ≤ 4 * (N / 4) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have : 0 < N / 4 := by omega
    omega
  · set q := N / 4 with hq
    have h4 : 4 * q ≤ N := Nat.mul_div_le N 4
    have h4' : N < 4 * q + 4 := by omega
    have split := Finset.card_filter_add_card_filter_not (s := A) (fun x => x < 4 * q)
    have hB : (A.filter (fun x => ¬ x < 4 * q)).card ≤ 3 := by
      have : A.filter (fun x => ¬ x < 4 * q) ⊆ Finset.Ico (4 * q) N := by
        intro x hx
        simp only [Finset.mem_filter] at hx
        have := hA hx.1
        simp only [Finset.mem_range] at this
        simp only [Finset.mem_Ico]; omega
      have := Finset.card_le_card this
      simp only [Nat.card_Ico] at this
      omega
    have hS : A.filter (fun x => x < 4 * q) ⊆ (Finset.range 4).biUnion
        (fun t => ((Finset.range q).filter (fun i => t * q + i * 1 ∈ A)).image (fun i => t * q + i * 1)) := by
      intro x hx
      simp only [Finset.mem_filter] at hx
      have hqpos : 0 < q := by omega
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_filter]
      refine ⟨x / q, ?_, x % q, ⟨Nat.mod_lt _ hqpos, ?_⟩, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul hqpos).2 (by linarith [hx.2])
      · have := Nat.div_add_mod x q
        rw [mul_one, mul_comm]; rw [this]; exact hx.1
      · have := Nat.div_add_mod x q
        rw [mul_one, mul_comm]; exact this
    have := (Finset.card_le_card hS).trans Finset.card_biUnion_le
    have h2 : ∑ t ∈ Finset.range 4, (((Finset.range q).filter (fun i => t * q + i * 1 ∈ A)).image (fun i => t * q + i * 1)).card ≤ ∑ t ∈ Finset.range 4, ((Finset.range q).filter (fun i => t * q + i * 1 ∈ A)).card :=
      Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    omega
