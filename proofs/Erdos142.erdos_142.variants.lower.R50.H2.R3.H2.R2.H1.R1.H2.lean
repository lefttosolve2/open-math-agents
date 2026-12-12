import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R2_H1_R1.H2 := by
  intro q M hq f
  obtain ⟨t₀, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin q))
    (fun t => ((Finset.Icc 1 M).filter (fun x => f x = t)).card) ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  refine ⟨(Finset.Icc 1 M).filter (fun x => f x = t₀), Finset.filter_subset _ _, ?_,
    fun x hx y hy => ((Finset.mem_filter.mp hx).2).trans ((Finset.mem_filter.mp hy).2).symm⟩
  have hsum : M = ∑ t : Fin q, ((Finset.Icc 1 M).filter (fun x => f x = t)).card := by
    simpa using Finset.card_eq_sum_card_fiberwise (s := Finset.Icc 1 M) (f := f)
      (t := (Finset.univ : Finset (Fin q))) (fun x _ => Finset.mem_univ (f x))
  have hle : ∑ t : Fin q, ((Finset.Icc 1 M).filter (fun x => f x = t)).card
      ≤ q * ((Finset.Icc 1 M).filter (fun x => f x = t₀)).card := by
    calc ∑ t : Fin q, ((Finset.Icc 1 M).filter (fun x => f x = t)).card
        ≤ ∑ _t : Fin q, ((Finset.Icc 1 M).filter (fun x => f x = t₀)).card :=
          Finset.sum_le_sum (fun t _ => hmax t (Finset.mem_univ t))
      _ = q * ((Finset.Icc 1 M).filter (fun x => f x = t₀)).card := by
          simp [Finset.sum_const, Finset.card_univ]
  omega
