import OMAStatements.S_mo_162458

/-!
# Proof of OMA.S_mo_162458.main

Disjointness together with `A = B` forces `A = B = ∅`, so `[0, 1] ⊆ C` and hence
`volume (Icc 0 1) ≤ volume C = 0`, contradicting `volume (Icc (0 : ℝ) 1) = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_162458.main := by
  rintro ⟨A, B, C, hdisj, rfl, hsub, hC⟩
  have hA : A = ∅ := disjoint_self.mp hdisj
  subst hA
  have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ C := by
    simpa using hsub
  have hvol : MeasureTheory.volume (Set.Icc (0 : ℝ) 1) ≤ MeasureTheory.volume C :=
    MeasureTheory.measure_mono hIcc_sub
  rw [Real.volume_Icc, hC] at hvol
  norm_num at hvol
