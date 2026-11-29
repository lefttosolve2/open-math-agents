import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R2_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R2_H2_R2_H2_R1.H1 := by
  intro N q hN f
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    exact Fin.elim0 (f 0)
  · obtain ⟨t₀, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin q))
      (fun t => ((Finset.range N).filter (fun x => f x = t)).card) ⟨⟨0, hq⟩, Finset.mem_univ _⟩
    refine ⟨t₀, (Finset.range N).filter (fun x => f x = t₀), Finset.filter_subset _ _,
      fun x hx => (Finset.mem_filter.mp hx).2, ?_⟩
    have hsum : N = ∑ t : Fin q, ((Finset.range N).filter (fun x => f x = t)).card := by
      simpa using Finset.card_eq_sum_card_fiberwise (s := Finset.range N) (f := f)
        (t := (Finset.univ : Finset (Fin q))) (fun x _ => Finset.mem_univ (f x))
    have hle : ∑ t : Fin q, ((Finset.range N).filter (fun x => f x = t)).card
        ≤ q * ((Finset.range N).filter (fun x => f x = t₀)).card := by
      calc ∑ t : Fin q, ((Finset.range N).filter (fun x => f x = t)).card
          ≤ ∑ _t : Fin q, ((Finset.range N).filter (fun x => f x = t₀)).card :=
            Finset.sum_le_sum (fun t _ => hmax t (Finset.mem_univ t))
        _ = q * ((Finset.range N).filter (fun x => f x = t₀)).card := by
            simp [Finset.sum_const, Finset.card_univ]
    omega
