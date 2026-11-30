import OMAStatements.S_mo_102080

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_102080.main := by
  intro G H _ _ _ _ _ _ _ _ _ _ _ B _ hB _ _ hAff
  let μ : Measure G := Measure.haar
  let orbit (x : B) : C(G, H) :=
    ⟨fun g => ((g⁻¹ • x : B) : H), continuous_subtype_val.comp (continuous_inv.smul continuous_const)⟩
  let J : C(G, H) →L[ℝ] Lp H 2 μ := ContinuousMap.toLp 2 μ ℝ
  let e (x : B) := J (orbit x)
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · apply J.continuous.comp
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_subtype_val.comp (continuous_snd.inv.smul continuous_fst)
  · intro x y h
    have he : orbit x = orbit y := ContinuousMap.toLp_injective (E := H) μ (p := 2) (𝕜 := ℝ) h
    exact Subtype.ext (by simpa [orbit] using congrArg (fun f : C(G, H) => f 1) he)
  · intro x y z a b ha hb hab hz
    have h : orbit z = a • orbit x + b • orbit y := by
      ext g
      exact hAff g⁻¹ x y z a b ha hb hab hz
    simp [e, h]
  · intro g x y
    let left (k : G) := g⁻¹ * k
    have hl : MeasurePreserving left μ μ := measurePreserving_mul_left μ g⁻¹
    let L : Lp H 2 μ →ₗᵢ[ℝ] Lp H 2 μ := Lp.compMeasurePreservingₗᵢ ℝ left hl
    have he (z : B) : e (g • z) = L (e z) := by
      apply Lp.ext
      have h₁ := ContinuousMap.coeFn_toLp (E := H) μ (𝕜 := ℝ) (p := 2) (orbit (g • z))
      have h₂ := Lp.coeFn_compMeasurePreserving (e z) hl
      have h₃ := hl.quasiMeasurePreserving.ae
        (ContinuousMap.coeFn_toLp (E := H) μ (𝕜 := ℝ) (p := 2) (orbit z))
      filter_upwards [h₁, h₂, h₃] with k hk₁ hk₂ hk₃
      change e (g • z) k = Lp.compMeasurePreserving left hl (e z) k
      rw [hk₁, hk₂]
      simpa only [Function.comp_apply, orbit, ContinuousMap.coe_mk, left, mul_inv_rev,
        inv_inv, mul_smul] using hk₃.symm
    rw [he x, he y, L.isometry.dist_eq]
