import OMAStatements.S_mo_279790

open Algebra
theorem OMA.solution : type_of% @OMA.S_mo_279790.main := by
  intro k L _ _ _ _ K
  have all (h : Algebra.trdeg k K = 1) (t : K) (ht : Transcendental k t) :
      Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range fun _ : Unit => t)) K := by
    have hi : AlgebraicIndependent k (fun _ : Unit => t) := algebraicIndependent_unique_type_iff.mpr ht
    exact (hi.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [h])).isAlgebraic_field
  refine ⟨⟨?_, ?_⟩, all⟩
  · intro h
    haveI : Algebra.Transcendental k K := trdeg_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)
    obtain ⟨t, ht⟩ := Algebra.Transcendental.transcendental (R := k) (A := K)
    exact ⟨t, ht, all h t ht⟩
  · rintro ⟨t, ht, halg⟩
    have hi : AlgebraicIndependent k (fun _ : Unit => t) := algebraicIndependent_unique_type_iff.mpr ht
    have hb := hi.isTranscendenceBasis_iff_isAlgebraic.mpr
      (IntermediateField.isAlgebraic_adjoin_iff_top.mp halg)
    simpa using hb.cardinalMk_eq_trdeg.symm
