import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R3_H2_R1.H1 := by
  intro N q c
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    exact Fin.elim0 (c 0)
  · obtain ⟨t₀, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin q))
      (fun t => ((Finset.Icc 1 N).filter (fun x => c x = t)).card) ⟨⟨0, hq⟩, Finset.mem_univ _⟩
    refine ⟨t₀, (Finset.Icc 1 N).filter (fun x => c x = t₀), Finset.filter_subset _ _, ?_,
      fun x hx => (Finset.mem_filter.mp hx).2⟩
    have hsum : N = ∑ t : Fin q, ((Finset.Icc 1 N).filter (fun x => c x = t)).card := by
      simpa using Finset.card_eq_sum_card_fiberwise (s := Finset.Icc 1 N) (f := c)
        (t := (Finset.univ : Finset (Fin q))) (fun x _ => Finset.mem_univ (c x))
    have hle : ∑ t : Fin q, ((Finset.Icc 1 N).filter (fun x => c x = t)).card
        ≤ q * ((Finset.Icc 1 N).filter (fun x => c x = t₀)).card := by
      calc ∑ t : Fin q, ((Finset.Icc 1 N).filter (fun x => c x = t)).card
          ≤ ∑ _t : Fin q, ((Finset.Icc 1 N).filter (fun x => c x = t₀)).card :=
            Finset.sum_le_sum (fun t _ => hmax t (Finset.mem_univ t))
        _ = q * ((Finset.Icc 1 N).filter (fun x => c x = t₀)).card := by
            simp [Finset.sum_const, Finset.card_univ]
    omega
