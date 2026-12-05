import OMAStatements.S_mo_335706

open OMA.S_mo_335706
open scoped BigOperators

open scoped Topology
open Filter

theorem OMA.solution : type_of% @OMA.S_mo_335706.main := by
  classical
  intro k p _ _ root hind B
  let S : Set (Finset (Fin k) → ℤ) :=
    {c | ∀ s, c s ∈ Set.Icc (-(B : ℤ)) (B : ℤ)}
  have hS : S.Finite := Set.Finite.pi' (fun _ => Set.finite_Icc _ _)
  let T := S ∩ ({0}ᶜ : Set (Finset (Fin k) → ℤ))
  have hT : T.Finite := hS.subset Set.inter_subset_left
  have hne (c : Finset (Fin k) → ℤ) (hc : c ≠ 0) : boundedCombination c root ≠ 0 := by
    intro hh
    apply hc
    ext s
    have hz := (linearIndependent_iff'.mp hind) Finset.univ
      (fun j => (c j : ℚ)) (by simpa [boundedCombination, Rat.smul_def] using hh)
      s (Finset.mem_univ s)
    exact_mod_cast hz
  have hcont (c : Finset (Fin k) → ℤ) : Continuous (boundedCombination c) := by
    unfold boundedCombination radicalProduct
    fun_prop
  have hevent : ∀ᶠ z : (Fin k → ℝ) × ℝ in 𝓝 (root, 0),
      ∀ c ∈ T, z.2 < |boundedCombination c z.1| := by
    apply hT.eventually_all.2
    intro c hc
    apply Filter.Eventually.filter_mono (show 𝓝 (root, (0 : ℝ)) ≤ 𝓝 (root, 0) from le_rfl)
    exact (isOpen_lt continuous_snd ((hcont c).comp continuous_fst).abs).mem_nhds
      (show (0 : ℝ) < |boundedCombination c root| from abs_pos.mpr (hne c hc.2))
  obtain ⟨e, he, hevent⟩ := Metric.mem_nhds_iff.1 hevent
  refine ⟨e/2, e/2, by positivity, by positivity, ?_⟩
  intro a ha c hc hcB
  have hz : ((fun i => (a i : ℝ)), e/2) ∈ Metric.ball (root, 0) e := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · apply (dist_pi_lt_iff he).2
      intro i
      rw [Real.dist_eq]
      linarith [ha i]
    · rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < e/2)]
      linarith
  exact (hevent hz c ⟨fun s => abs_le.mp (hcB s), hc⟩).le
