import OMAStatements.S_mo_409040

namespace OMA.P_mo_409040

open OMA.S_mo_409040

theorem solution :
    ∀ {m r s : ℕ} (A : (Fin m → ℝ) →ₗ[ℝ] ((Fin r → ℝ) × (Fin s → ℝ)))
      (E : ((Fin r → ℝ) × (Fin s → ℝ)) ≃ₗ[ℝ] ((Fin r → ℝ) × (Fin s → ℝ))),
      Function.Surjective (fun x => (E (A x)).1) →
      (∀ x, (E (A x)).2 = 0) →
      let E₂ := (LinearMap.snd ℝ (Fin r → ℝ) (Fin s → ℝ)).comp E.toLinearMap
      A.range = E₂.ker ∧
      let v : Fin r → (Fin r → ℝ) × (Fin s → ℝ) :=
        fun i => E.symm (Pi.single i 1, 0)
      LinearIndependent ℝ v ∧ Submodule.span ℝ (Set.range v) = A.range := by
  intro m r s A E hsurj hzero
  dsimp only
  have hrange : A.range = ((LinearMap.snd ℝ (Fin r → ℝ) (Fin s → ℝ)).comp E.toLinearMap).ker := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.snd_apply,
      LinearEquiv.coe_coe]
    constructor
    · rintro ⟨x, rfl⟩
      exact hzero x
    · intro hy2
      obtain ⟨x, hx⟩ := hsurj (E y).1
      refine ⟨x, ?_⟩
      apply E.injective
      exact Prod.ext hx (by rw [hzero x, hy2])
  refine ⟨hrange, ?_, ?_⟩
  · have hsingle : LinearIndependent ℝ (fun i : Fin r => (Pi.single i (1 : ℝ), (0 : Fin s → ℝ))) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h1 := congr_arg Prod.fst hg
      simp only [Prod.fst_sum, Prod.fst_zero] at h1
      have hi := congr_fun h1 i
      simpa [Finset.sum_apply, Pi.single_apply] using hi
    exact hsingle.map' E.symm.toLinearMap E.symm.ker
  · rw [hrange]
    ext y
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.snd_apply, LinearEquiv.coe_coe]
    constructor
    · intro hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨i, rfl⟩
        simp
      · simp
      · intro a b _ _ ha hb
        simp [ha, hb]
      · intro c a _ ha
        simp [ha]
    · intro hy2
      have hdecomp : E y = ∑ i : Fin r, (E y).1 i • (Pi.single i (1 : ℝ), (0 : Fin s → ℝ)) := by
        apply Prod.ext
        · ext j
          rw [Prod.fst_sum]
          simp [Finset.sum_apply, Pi.single_apply]
        · rw [hy2, Prod.snd_sum]; simp
      have hy_eq : y = ∑ i : Fin r, (E y).1 i • E.symm (Pi.single i (1 : ℝ), (0 : Fin s → ℝ)) := by
        calc
          y = E.symm (E y) := (E.symm_apply_apply y).symm
          _ = E.symm (∑ i : Fin r, (E y).1 i • (Pi.single i (1 : ℝ), (0 : Fin s → ℝ))) := by
                conv_lhs => rw [hdecomp]
          _ = ∑ i : Fin r, (E y).1 i • E.symm (Pi.single i (1 : ℝ), (0 : Fin s → ℝ)) := by
                rw [map_sum]; refine Finset.sum_congr rfl fun i _ => E.symm.map_smul _ _
      rw [hy_eq]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end OMA.P_mo_409040

theorem OMA.solution : type_of% @OMA.S_mo_409040.main := OMA.P_mo_409040.solution
