import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R3_H2_R1

-- Related counting lemma (via LTS Wiki):
-- https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H1.R1.lean#L430-L445
open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R3_H2_R1.H1 := by
  intro N q c
  letI : Nonempty (Fin q) := ⟨c 0⟩
  let fiber := fun t => (Icc 1 N).filter (fun x => c x = t)
  obtain ⟨t, _, largest⟩ := exists_max_image univ (fun i => (fiber i).card) univ_nonempty
  refine ⟨t, fiber t, filter_subset _ _, ?_, fun _ hx => (mem_filter.mp hx).2⟩
  calc
    N = ∑ i : Fin q, (fiber i).card := by
      simpa [fiber, Nat.card_Icc] using
        (card_eq_sum_card_fiberwise (s := Icc 1 N) (t := univ) (f := c)
          (fun _ _ => mem_univ _))
    _ ≤ ∑ _i : Fin q, (fiber t).card := sum_le_sum largest
    _ = q * (fiber t).card := by simp
