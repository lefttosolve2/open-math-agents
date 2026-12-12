import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H3_R3_H2_R1

-- Reused by lts-wiki: OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R3_H2_R1.H2 states the same proposition as OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R3_H2_R2.H2,
-- solved in proofs/Erdos142.erdos_142.variants.lower.R40.H3.R3.H2.R2.H2.lean (LTS c09ffbc). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos142.erdos_142.variants.lower.R40.H3.R3.H2.R2.H2.lean (via LTS Wiki)

/-! A largest color class contains at least the average share of the interval. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R3_H2_R1.H2 := by
  intro N q c
  let count (t : Fin q) := ((Finset.Icc 1 N).filter (fun x => c x = t)).card
  obtain ⟨t, _, ht⟩ := Finset.exists_max_image Finset.univ count
    ⟨c 0, Finset.mem_univ _⟩
  refine ⟨t, ?_⟩
  calc
    N = (Finset.Icc 1 N).card := by simp
    _ = ∑ u : Fin q, count u :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _u : Fin q, count t := Finset.sum_le_sum ht
    _ = q * count t := by simp
