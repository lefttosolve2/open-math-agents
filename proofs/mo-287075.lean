import OMAStatements.S_mo_287075

open OMA.S_mo_287075 Filter

theorem OMA.solution : type_of% @OMA.S_mo_287075.main := by
  have hzero : ∀ T : HSIntertwiner, ∀ p : ℕ × ℕ, T.1 p = 0 := by
    intro T ⟨i, j⟩
    by_cases hij : i = j
    · subst hij
      have hdiag : ∀ n : ℕ, T.1 (n, n) = T.1 (0, 0) := by
        intro n
        have h := T.2.2 0 n 0 n
        simp only [↓reduceIte] at h
        exact h.symm
      have hsum : Summable (fun _ : ℕ => ‖T.1 (0, 0)‖ ^ 2) := by
        have h1 : Summable (fun n : ℕ => ‖T.1 (n, n)‖ ^ 2) :=
          T.2.1.comp_injective (fun a b h => (Prod.mk.inj h).1)
        simpa only [hdiag] using h1
      have htend : Tendsto (fun _ : ℕ => ‖T.1 (0, 0)‖ ^ 2) atTop (nhds 0) :=
        hsum.tendsto_atTop_zero
      have hsq : ‖T.1 (0, 0)‖ ^ 2 = 0 := tendsto_nhds_unique tendsto_const_nhds htend
      have h00 : T.1 (0, 0) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      rw [hdiag i, h00]
    · have h := T.2.2 j j i j
      simp only [↓reduceIte, hij] at h
      exact h
  have hsub : Subsingleton HSIntertwiner := by
    refine ⟨fun T₁ T₂ => Subtype.ext (funext fun p => ?_)⟩
    rw [hzero T₁ p, hzero T₂ p]
  refine ⟨hsub, ?_⟩
  rintro ⟨e⟩
  have h01 : e.symm 0 = e.symm 1 := Subsingleton.elim _ _
  exact zero_ne_one (e.symm.injective h01)
