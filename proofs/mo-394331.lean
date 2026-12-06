import OMAStatements.S_mo_394331

open MeasureTheory

private noncomputable def pt (a : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 => a

private lemma dist_pt (a b : ℝ) : dist (pt a) (pt b) = |a - b| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one]
  simp [pt, Real.dist_eq, Real.sqrt_sq_eq_abs]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394331.main) := by
  intro h
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := ({0} : Set (EuclideanSpace ℝ (Fin 1)))ᶜ
  let U : Set (EuclideanSpace ℝ (Fin 1)) := (fun x : EuclideanSpace ℝ (Fin 1) => x 0) ⁻¹' Set.Ioo 1 2
  have hΩ_open : IsOpen Ω := isOpen_compl_singleton
  have hU_open : IsOpen U := isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)
  have hU_ne : U.Nonempty := ⟨pt (3 / 2), by show (1 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < 2; norm_num⟩
  have hU_sub : U ⊆ Ω := by
    intro x hx hx0
    have h0 : x 0 = 0 := by rw [Set.mem_singleton_iff.mp hx0]; rfl
    linarith [hx.1]
  have hμ : (volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict Ωᶜ = 0 := by
    rw [compl_compl, Measure.restrict_eq_zero]
    exact measure_singleton 0
  have hint : ∀ x ∈ frontier U,
      IntegrableOn (fun z => ‖x - z‖ ^ (-((1 : ℕ) : ℝ) - 1)) Ωᶜ := fun _ _ => by
    unfold IntegrableOn
    rw [hμ]
    exact integrable_zero_measure
  have hval : ∀ x ∈ frontier U,
      (∫ z in Ωᶜ, ‖x - z‖ ^ (-((1 : ℕ) : ℝ) - 1)) = 0 := fun _ _ => by
    simp [hμ]
  obtain ⟨d, hd⟩ := h 1 1 (by norm_num) Ω U 0 hΩ_open hU_open hU_ne hU_sub hint hval
  have hfrΩ : frontier Ω = {0} := by
    have hcl : closure Ω = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro x
      by_cases hx : x = 0
      · subst hx
        rw [Metric.mem_closure_iff]
        intro ε hε
        refine ⟨pt (ε / 2), ?_, ?_⟩
        · intro h0
          have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) (Set.mem_singleton_iff.mp h0)
          simp [pt] at this
          linarith
        · have : (0 : EuclideanSpace ℝ (Fin 1)) = pt 0 := by ext i; simp [pt]
          rw [this, dist_pt, zero_sub, abs_neg, abs_of_pos (by linarith)]
          linarith
      · exact subset_closure hx
    rw [frontier, hcl, hΩ_open.interior_eq]
    simp [Ω]
  have hp1 : pt 1 ∈ frontier U := by
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε => ?_, fun hi => ?_⟩
    · let δ := min (ε / 2) (1 / 2)
      have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
      refine ⟨pt (1 + δ), ?_, ?_⟩
      · show (1 : ℝ) < 1 + δ ∧ 1 + δ < 2
        exact ⟨by linarith, by linarith [min_le_right (ε / 2) (1 / 2)]⟩
      · rw [dist_pt, show 1 - (1 + δ) = -δ by ring, abs_neg, abs_of_pos hδ]
        linarith [min_le_left (ε / 2) (1 / 2)]
    · have h1 : (1 : ℝ) < 1 := (interior_subset hi).1
      linarith
  have hp2 : pt 2 ∈ frontier U := by
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε => ?_, fun hi => ?_⟩
    · let δ := min (ε / 2) (1 / 2)
      have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
      refine ⟨pt (2 - δ), ?_, ?_⟩
      · show (1 : ℝ) < 2 - δ ∧ 2 - δ < 2
        exact ⟨by linarith [min_le_right (ε / 2) (1 / 2)], by linarith⟩
      · rw [dist_pt, show 2 - (2 - δ) = δ by ring, abs_of_pos hδ]
        linarith [min_le_left (ε / 2) (1 / 2)]
    · have h2 : (2 : ℝ) < 2 := (interior_subset hi).2
      linarith
  have hd1 := hd (pt 1) hp1
  have hd2 := hd (pt 2) hp2
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) = pt 0 := by ext i; simp [pt]
  rw [hfrΩ, Metric.infDist_singleton, h0, dist_pt] at hd1 hd2
  norm_num at hd1 hd2
  linarith
