import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R2_H2_R1.H1 := by
  intro L r f
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    exact Fin.elim0 (f 0)
  · obtain ⟨t₀, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin r))
      (fun t => ((Finset.Icc 1 L).filter (fun x => f x = t)).card) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    refine ⟨t₀, ?_⟩
    have hsum : L = ∑ t : Fin r, ((Finset.Icc 1 L).filter (fun x => f x = t)).card := by
      simpa using Finset.card_eq_sum_card_fiberwise (s := Finset.Icc 1 L) (f := f)
        (t := (Finset.univ : Finset (Fin r))) (fun x _ => Finset.mem_univ (f x))
    have hle : ∑ t : Fin r, ((Finset.Icc 1 L).filter (fun x => f x = t)).card
        ≤ r * ((Finset.Icc 1 L).filter (fun x => f x = t₀)).card := by
      calc ∑ t : Fin r, ((Finset.Icc 1 L).filter (fun x => f x = t)).card
          ≤ ∑ _t : Fin r, ((Finset.Icc 1 L).filter (fun x => f x = t₀)).card :=
            Finset.sum_le_sum (fun t _ => hmax t (Finset.mem_univ t))
        _ = r * ((Finset.Icc 1 L).filter (fun x => f x = t₀)).card := by
            simp [Finset.sum_const, Finset.card_univ]
    omega
