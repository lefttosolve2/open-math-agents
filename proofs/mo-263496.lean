import OMAStatements.S_mo_263496

open OMA.S_mo_263496
open MeasureTheory Filter Topology Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263496.main) := by
  intro h
  have hexponent (u : ℝ) :
      exponent (1 : ℝ) (0 : Measure ℝ) u = Complex.I * (u : ℂ) := by
    simp [exponent]
  specialize h ℝ Unit (Measure.dirac ()) (Iio (1 : ℝ))
    isOpen_Iio isConnected_Iio (0 : ℝ) (by simp)
    (fun t (_ : Unit) => t) (by intro t ht; exact measurable_const) (by simp)
    (by
      filter_upwards [] with ω
      constructor
      · intro t ht
        exact continuous_id.continuousWithinAt
      · intro t ht
        exact ⟨t, tendsto_id.mono_left nhdsWithin_le_nhds⟩)
    (1 : ℝ) (0 : Measure ℝ) (by simp) (by simp)
    (by
      intro n t ht hnonneg u
      simp [hexponent, mul_comm, mul_assoc])
  have hexit : exit (Iio (1 : ℝ)) (fun t (_ : Unit) => t) () = 1 := by
    unfold exit
    have hset : {t : ℝ | 0 < t ∧ t ∉ Iio 1} = Ici 1 := by
      ext t
      change (0 < t ∧ t ∉ Iio (1 : ℝ)) ↔ 1 ≤ t
      constructor
      · intro ht
        exact not_lt.mp ht.2
      · intro ht
        exact ⟨lt_of_lt_of_le zero_lt_one ht, not_lt_of_ge ht⟩
    rw [hset]
    exact csInf_Ici
  let S : Set Unit :=
    {ω | (∃ s > 0, s ∉ Iio (1 : ℝ)) ∧
      0 < exit (Iio (1 : ℝ)) (fun t (_ : Unit) => t) ω ∧
      ∃ y ∈ frontier (Iio (1 : ℝ)),
        Tendsto (fun s : ℝ => s)
          (𝓝[<] (exit (Iio (1 : ℝ)) (fun t (_ : Unit) => t) ω)) (𝓝 y)}
  change (Measure.dirac () : Measure Unit) S = 0 at h
  have hS : S = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ω
    cases ω
    change (∃ s > 0, s ∉ Iio (1 : ℝ)) ∧
      0 < exit (Iio (1 : ℝ)) (fun t (_ : Unit) => t) () ∧
      ∃ y ∈ frontier (Iio (1 : ℝ)),
        Tendsto (fun s : ℝ => s)
          (𝓝[<] (exit (Iio (1 : ℝ)) (fun t (_ : Unit) => t) ())) (𝓝 y)
    refine ⟨⟨2, by norm_num, by norm_num⟩, ?_, ?_⟩
    · rw [hexit]
      norm_num
    · refine ⟨1, by simp, ?_⟩
      rw [hexit]
      exact tendsto_id.mono_left nhdsWithin_le_nhds
  rw [hS] at h
  simp at h
