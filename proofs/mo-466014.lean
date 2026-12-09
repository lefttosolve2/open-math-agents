import OMAStatements.S_mo_466014

open OMA.S_mo_466014
open Set Filter
open scoped Topology ContDiff

lemma radius_diag (t : ℝ) (ht : 0 ≤ t) :
    inverseRadius (t, t) = (Real.sqrt 2)⁻¹ * t := by
  by_cases hz : t = 0
  · simp [hz, inverseRadius]
  simp only [inverseRadius, Prod.fst, Prod.snd, hz, or_self, if_false]
  rw [show t ^ 2 + t ^ 2 = 2 * t ^ 2 by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq ht]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  <;> ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466014.main) := by
  intro h
  obtain ⟨U, g, hU, hmem, hg, heq⟩ :=
    h 1 univ 0 1 1 isOpen_univ (mem_univ _) zero_lt_one zero_lt_one
  let c : ℝ → (Fin 1 → ℝ) × (ℝ × ℝ) := fun t => (0, (2 * t ^ 2, 0))
  have hc1 : HasDerivAt (fun t : ℝ => 2 * t ^ 2) 0 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul 2
  have hc : HasDerivAt c 0 0 := by
    change HasDerivAt c (0, (0, 0)) 0
    simpa [c] using (hasDerivAt_const (0 : ℝ) (0 : Fin 1 → ℝ)).prodMk
      (hc1.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
  have hcU : c 0 ∈ U := by simpa [c] using hmem
  have hd : DifferentiableAt ℝ g (c 0) :=
    (hg.contDiffAt (hU.mem_nhds hcU)).differentiableAt (by simp)
  have hd0 : HasDerivAt (g ∘ c) 0 0 := by
    simpa using hd.hasFDerivAt.comp_hasDerivAt 0 hc
  have hevent : (fun t : ℝ => (Real.sqrt 2)⁻¹ * t) =ᶠ[𝓝[Ici 0] (0 : ℝ)] g ∘ c := by
    filter_upwards [nhdsWithin_le_nhds (hc.continuousAt (hU.mem_nhds hcU)),
      nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)),
      eventually_mem_nhdsWithin (s := Ici (0 : ℝ)) (a := 0)] with t htU ht1 ht0
    have ht : t ∈ Ico (0 : ℝ) 1 := ⟨ht0, ht1⟩
    have hchart : (0, roundNormal (t, t)) = c t := by
      simp [roundNormal, c, pow_two]
    have hv := heq 0 (mem_univ _) t ht t ht (hchart ▸ htU)
    rw [hchart, radius_diag t ht0] at hv
    exact hv.symm
  have hlin := hd0.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hevent (by simp)
  have hlin' := (hasDerivAt_const_mul (x := (0 : ℝ)) (Real.sqrt 2)⁻¹).hasDerivWithinAt (s := Ici 0)
  have hh := (hlin'.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hlin.derivWithin (uniqueDiffWithinAt_Ici 0))
  exact (by positivity : (Real.sqrt 2)⁻¹ ≠ 0) hh
