import OMAStatements.S_mo_224660

theorem OMA.solution : type_of% @OMA.S_mo_224660.main := by
  intro n A F G b N X v hA hb hN hN0 hF hG hF0 hG0 hFG
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun t => (hG t).continuousAt
  have hg : Continuous (fun s => G s (A s (N s) + b s)) :=
    hGc.clm_apply ((hA.clm_apply hN).add hb)
  constructor
  · rintro ⟨hX0, hX⟩
    intro t
    have hD : ∀ s, HasDerivAt (fun s => G s (X s - N s)) (G s (A s (N s) + b s)) s := by
      intro s
      refine ((hG s).clm_apply (hX s)).congr_deriv ?_
      have e1 : (-(G s).comp (A s)) (X s - N s) = - G s (A s (X s - N s)) := rfl
      rw [e1]; simp only [map_sub, map_add]; abel
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun s _ => hD s) (hg.intervalIntegrable _ _)
    rw [hI, hG0, hN0, sub_zero]
    simp only [ContinuousLinearMap.id_apply, hX0]
    rw [add_sub_cancel, hFG]; abel
  · intro h
    refine ⟨?_, ?_⟩
    · rw [h 0, hN0, hF0]; simp
    · intro t
      have hw : HasDerivAt (fun t => v + ∫ s in (0:ℝ)..t, G s (A s (N s) + b s))
          (G t (A t (N t) + b t)) t := by
        have := (hg.integral_hasStrictDerivAt 0 t).hasDerivAt
        simpa using this.const_add v
      have heq : (fun s => X s - N s) =
          fun s => F s (v + ∫ u in (0:ℝ)..s, G u (A u (N u) + b u)) := by
        funext s; rw [h s]; abel
      rw [heq]
      refine ((hF t).clm_apply hw).congr_deriv ?_
      have e1 : ((A t).comp (F t)) (v + ∫ u in (0:ℝ)..t, G u (A u (N u) + b u))
          = A t (F t (v + ∫ u in (0:ℝ)..t, G u (A u (N u) + b u))) := rfl
      rw [e1, hFG, h t]; simp only [map_add]; abel
