import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H1_R1_H1_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R1_H1_R2_H1_R1.H2 := by
  intro r hr A c
  obtain ⟨t₀, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin r))
    (fun t => (A.filter (fun x => c x = t)).card) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  refine ⟨t₀, ?_⟩
  have hsum : A.card = ∑ t : Fin r, (A.filter (fun x => c x = t)).card := by
    simpa using Finset.card_eq_sum_card_fiberwise (s := A) (f := c)
      (t := (Finset.univ : Finset (Fin r))) (fun x _ => Finset.mem_univ (c x))
  have hle : ∑ t : Fin r, (A.filter (fun x => c x = t)).card
      ≤ r * (A.filter (fun x => c x = t₀)).card := by
    calc ∑ t : Fin r, (A.filter (fun x => c x = t)).card
        ≤ ∑ _t : Fin r, (A.filter (fun x => c x = t₀)).card :=
          Finset.sum_le_sum (fun t _ => hmax t (Finset.mem_univ t))
      _ = r * (A.filter (fun x => c x = t₀)).card := by
          simp [Finset.sum_const, Finset.card_univ]
  omega
