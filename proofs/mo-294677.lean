import OMAStatements.S_mo_294677
import Mathlib

/-!
Let u t be the unipotent matrix with t at position (0,1) and c = d (u 1) 1 > 0. By continuity,
d (u t) 1 is small for small t ≠ 0, and with y = diag(1, 1/t, t) one has u t * y = y * u 1, so by
left invariance d (u t * y) y = d (u 1) 1 = c.
-/

theorem OMA.solution : type_of% @OMA.S_mo_294677.main := by
  intro d hd hnn hsep hinv
  let u : ℝ → Matrix.SpecialLinearGroup (Fin 3) ℝ := fun t =>
    ⟨!![1, t, 0; 0, 1, 0; 0, 0, 1], by simp [Matrix.det_fin_three]⟩
  have hu : Continuous u := by
    have hm : Continuous fun t : ℝ => (!![1, t, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) := by
      refine continuous_matrix fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop
    exact continuous_induced_rng.mpr hm
  have hu0 : u 0 = 1 := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [u]
  have hu1 : u 1 ≠ 1 := by
    intro h
    have := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 3) ℝ => (g : Matrix (Fin 3) (Fin 3) ℝ) 0 1) h
    simp [u] at this
  refine ⟨d (u 1) 1, lt_of_le_of_ne (hnn _ _) (fun h => hu1 ((hsep _ _).mp h.symm)), ?_⟩
  intro ε hε
  have hcont : Continuous fun t => d (u t) 1 := hd.comp hu
  have h0 : d (u 0) 1 = 0 := (hsep _ _).mpr hu0
  have ten := hcont.tendsto 0
  rw [h0] at ten
  have ev : ∀ᶠ t in nhds (0 : ℝ), d (u t) 1 < ε := ten.eventually (gt_mem_nhds hε)
  have ev' : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, d (u t) 1 < ε ∧ t ≠ 0 :=
    (ev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨t, htε, ht⟩ := ev'.exists
  let y : Matrix.SpecialLinearGroup (Fin 3) ℝ :=
    ⟨!![1, 0, 0; 0, t⁻¹, 0; 0, 0, t], by simp [Matrix.det_fin_three, ht]⟩
  have hcomm : u t * y = y * u 1 := by
    have hm : (!![1, t, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) *
        !![1, 0, 0; 0, t⁻¹, 0; 0, 0, t] =
        !![1, 0, 0; 0, t⁻¹, 0; 0, 0, t] * !![1, 1, 0; 0, 1, 0; 0, 0, 1] := by
      rw [Matrix.mul_fin_three, Matrix.mul_fin_three]
      simp [ht]
    exact Subtype.ext hm
  refine ⟨u t, y, htε, ?_⟩
  rw [hcomm]
  calc d (y * u 1) y = d (y * u 1) (y * 1) := by rw [mul_one]
    _ = d (u 1) 1 := hinv _ _ _
