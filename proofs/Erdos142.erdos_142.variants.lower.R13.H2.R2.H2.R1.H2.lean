import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H2_R2_H2_R1
/-! Re-verified against main: the parent reduction Erdos142.erdos_142.variants.lower.R13.H2.R2.H2.R1 is merged now, so this proof's import resolves. Proof body unchanged; re-pushed so the verifier re-checks it. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R2_H2_R1.H2 := by
  intro N q c
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    exact Fin.elim0 (c 0)
  · obtain ⟨t₀, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin q))
      (fun t => ((Finset.Icc 1 N).filter (fun x => c x = t)).card) ⟨⟨0, hq⟩, Finset.mem_univ _⟩
    refine ⟨t₀, ?_⟩
    have hsum : N =
        ∑ t : Fin q, ((Finset.Icc 1 N).filter (fun x => c x = t)).card := by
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
