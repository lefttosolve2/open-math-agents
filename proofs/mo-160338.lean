import OMAStatements.S_mo_160338

open MeasureTheory Filter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_160338.main) := by
  intro h
  let f : ℕ → ENNReal := fun n => 1 + ((n + 1 : ℕ) : ENNReal)⁻¹
  let μ : Measure ℕ := Measure.sum (fun n : ℕ => f n • Measure.dirac n)
  have hclosed : IsClosed {x : ENNReal | ∃ A : Set ℕ, MeasurableSet A ∧ μ A = x} := h ℕ μ
  have hsingle : ∀ n : ℕ, μ {n} = f n := by
    intro n
    simp only [μ, Measure.sum_apply _ (measurableSet_singleton n), Measure.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton n)]
    rw [tsum_eq_single n]
    · simp
    · intro b hb
      simp [hb]
  have hmem : ∀ n : ℕ, f n ∈ {x : ENNReal | ∃ A : Set ℕ, MeasurableSet A ∧ μ A = x} :=
    fun n => ⟨{n}, measurableSet_singleton n, hsingle n⟩
  have htend : Tendsto f atTop (nhds 1) := by
    have hinv : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ENNReal)⁻¹) atTop (nhds 0) := by
      rw [← ENNReal.inv_top]
      exact tendsto_inv_iff.mpr
        (ENNReal.tendsto_nat_nhds_top.comp (tendsto_add_atTop_nat 1))
    simpa only [add_zero] using tendsto_const_nhds.add hinv
  have h1 : (1 : ENNReal) ∈ {x : ENNReal | ∃ A : Set ℕ, MeasurableSet A ∧ μ A = x} :=
    hclosed.mem_of_tendsto htend (Eventually.of_forall hmem)
  rcases h1 with ⟨A, _, hA⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨n, hn⟩
  · simp at hA
  · have hle : f n ≤ μ A := by
      rw [← hsingle n]
      exact measure_mono (Set.singleton_subset_iff.mpr hn)
    rw [hA] at hle
    have hpos : (0 : ENNReal) < ((n + 1 : ℕ) : ENNReal)⁻¹ :=
      ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (n + 1))
    have hlt : (1 : ENNReal) < f n := by
      simpa only [f, add_zero] using ENNReal.add_lt_add_left ENNReal.one_ne_top hpos
    exact not_lt_of_ge hle hlt
