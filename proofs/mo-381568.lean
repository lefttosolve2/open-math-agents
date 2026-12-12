import OMAStatements.S_mo_381568
/-- A holomorphic frame B transports a fixed projection P₀ onto W x to the holomorphic projections B P₀ B⁻¹; conversely B = Q Qₓ + (1 - Q)(1 - Qₓ) is a holomorphic frame equal to 1 at x. For spectral projections, S = Σ Bᵢ Pᵢ(x) is invertible and Pᵢ = S Pᵢ(x) S⁻¹ near x. -/
theorem OMA.solution : type_of% @OMA.S_mo_381568.main := by
  open OMA.S_mo_381568 Filter Topology in
  intro E F _ _ _ _ _ x
  have idem : ∀ (P : Op F) (W : Submodule ℂ F), Projects P W → ∀ v, P (P v) = P v :=
    fun P W h v => h.2 _ (h.1 v)
  have unitInj : ∀ T : Op F, IsUnit T → ∀ w, T w = 0 → w = 0 := by
    rintro T ⟨u, rfl⟩ w hw
    have : (↑u⁻¹ * ↑u : Op F) w = 0 := by
      rw [ContinuousLinearMap.mul_apply, hw, map_zero]
    simpa using this
  have unitOfInj : ∀ T : Op F, Function.Injective T → IsUnit T := by
    intro T hT
    have hbij : Function.Bijective (T : F →ₗ[ℂ] F) :=
      ⟨hT, (LinearMap.injective_iff_surjective (f := (T : F →ₗ[ℂ] F))).mp hT⟩
    let e : F ≃L[ℂ] F := (LinearEquiv.ofBijective (T : F →ₗ[ℂ] F) hbij).toContinuousLinearEquiv
    exact ⟨e.toUnit, by ext v; rfl⟩
  -- forward: a frame gives projections
  have fwd : ∀ W : E → Submodule ℂ F, HolSub W x →
      ∃ Q : E → Op F, ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ Q y ∧ Projects (Q y) (W y) := by
    rintro W ⟨B, hB⟩
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (W x)
    let P0 : Op F := LinearMap.toContinuousLinearMap (Submodule.projection (W x) C hC)
    have hP0a : ∀ v, P0 v ∈ W x := fun v => Submodule.projection_apply_mem hC v
    have hP0b : ∀ v ∈ W x, P0 v = v := fun v hv => Submodule.projection_apply_of_mem_left hC hv
    refine ⟨fun y => B y * P0 * Ring.inverse (B y), ?_⟩
    filter_upwards [hB] with y hy
    obtain ⟨hd, hu, hiff⟩ := hy
    refine ⟨(hd.mul_const P0).mul (hd.inverse hu), fun v => ?_, fun v hv => ?_⟩
    · exact (hiff _).2 (hP0a _)
    · have h1 : B y (Ring.inverse (B y) v) = v := by
        rw [← ContinuousLinearMap.mul_apply, Ring.mul_inverse_cancel _ hu]
        rfl
      have h2 : Ring.inverse (B y) v ∈ W x := (hiff _).1 (by rw [h1]; exact hv)
      show B y (P0 (Ring.inverse (B y) v)) = v
      rw [hP0b _ h2, h1]
  -- backward: projections give a frame
  have bwd : ∀ (W : E → Submodule ℂ F) (Q : E → Op F),
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℂ Q y ∧ Projects (Q y) (W y)) → HolSub W x := by
    intro W Q hQ
    have hQx := hQ.self_of_nhds
    have hsq : Q x * Q x = Q x := by
      ext v
      exact idem _ _ hQx.2 v
    let B : E → Op F := fun y => Q y * Q x + (1 - Q y) * (1 - Q x)
    have hBx : B x = 1 := by
      show Q x * Q x + (1 - Q x) * (1 - Q x) = 1
      rw [sub_mul, mul_sub, mul_sub, hsq, one_mul, mul_one, one_mul]
      abel
    have hBc : ContinuousAt B x :=
      (hQx.1.continuousAt.mul continuousAt_const).add
        ((continuousAt_const.sub hQx.1.continuousAt).mul continuousAt_const)
    have hU : ∀ᶠ y in 𝓝 x, IsUnit (B y) :=
      hBc.preimage_mem_nhds (Units.isOpen.mem_nhds (by rw [Set.mem_setOf_eq, hBx]; exact isUnit_one))
    refine ⟨B, ?_⟩
    filter_upwards [hQ, hU] with y hy hu
    obtain ⟨hd, hP⟩ := hy
    have hBv : ∀ w, B y w = Q y (Q x w) + ((w - Q x w) - Q y (w - Q x w)) := by
      intro w
      simp only [B, ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
    refine ⟨(hd.mul_const _).add (((differentiableAt_const _).sub hd).mul_const _), hu,
      fun v => ⟨fun h => ?_, fun h => ?_⟩⟩
    · set v2 := v - Q x v with hv2
      have hx2 : Q x v2 = 0 := by rw [hv2, map_sub, idem _ _ hQx.2, sub_self]
      have hB2 : B y v2 = v2 - Q y v2 := by rw [hBv, hx2, map_zero, zero_add, sub_zero]
      have hfix : Q y (B y v) = B y v := hP.2 _ h
      have hcalc : B y v - Q y (B y v) = v2 - Q y v2 := by
        rw [hBv, ← hv2]
        simp only [map_add, map_sub, idem _ _ hP]
        abel
      have h0 : v2 = 0 := by
        apply unitInj _ hu
        rw [hB2, ← hcalc, hfix, sub_self]
      have : v = Q x v := by rw [← sub_eq_zero]; exact h0
      rw [this]
      exact hQx.2.1 v
    · have hxv : Q x v = v := hQx.2.2 v h
      rw [hBv, hxv, sub_self, map_zero, sub_zero, add_zero]
      exact hP.1 v
  refine ⟨fun W => ⟨fwd W, fun ⟨Q, hQ⟩ => bwd W Q hQ⟩, ?_⟩
  intro ι _ A μ P hS
  constructor
  · intro hH
    choose B hB using fun i => hH i
    let S : E → Op F := fun y => ∑ i, B i y * P i x
    have hSx := hS.self_of_nhds
    have good : ∀ᶠ y in 𝓝 x, (∀ i, DifferentiableAt ℂ (B i) y ∧ IsUnit (B i y) ∧
        ∀ v, B i y v ∈ eig A (μ i) y ↔ v ∈ eig A (μ i) x) ∧ Spectral A μ P y :=
      (eventually_all.2 hB).and hS
    -- key facts at a good point
    have keyEq : ∀ y, ((∀ i, DifferentiableAt ℂ (B i) y ∧ IsUnit (B i y) ∧
        ∀ v, B i y v ∈ eig A (μ i) y ↔ v ∈ eig A (μ i) x) ∧ Spectral A μ P y) →
        ∀ i, P i y * S y = S y * P i x := by
      intro y ⟨hBy, hSy⟩ i
      ext v
      simp only [S, ContinuousLinearMap.mul_apply, ContinuousLinearMap.sum_apply, map_sum]
      have hmem : ∀ j, B j y (P j x v) ∈ eig A (μ j) y := fun j =>
        ((hBy j).2.2 _).2 (hSx.2.1 j |>.1 v)
      rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
      · rw [(hSy.2.1 i).2 _ (hmem i), idem _ _ (hSx.2.1 i)]
      · intro j _ hji
        rw [hSx.2.2 j i hji _ ((hSx.2.1 i).1 v), map_zero]
      · simp
      · intro j _ hji
        exact hSy.2.2 i j (Ne.symm hji) _ (hmem j)
      · simp
    have keyUnit : ∀ y, ((∀ i, DifferentiableAt ℂ (B i) y ∧ IsUnit (B i y) ∧
        ∀ v, B i y v ∈ eig A (μ i) y ↔ v ∈ eig A (μ i) x) ∧ Spectral A μ P y) →
        IsUnit (S y) := by
      intro y hy
      apply unitOfInj
      intro v w hvw
      have hz : ∀ u, S y u = 0 → u = 0 := by
        intro u hu
        have hPu : ∀ i, P i x u = 0 := by
          intro i
          have h1 : (P i y * S y) u = 0 := by
            rw [ContinuousLinearMap.mul_apply, hu, map_zero]
          rw [keyEq y hy i, ContinuousLinearMap.mul_apply] at h1
          simp only [S, ContinuousLinearMap.sum_apply, ContinuousLinearMap.mul_apply] at h1
          rw [Finset.sum_eq_single i] at h1
          · rw [idem _ _ (hSx.2.1 i)] at h1
            exact unitInj _ (hy.1 i).2.1 _ h1
          · intro j _ hji
            rw [hSx.2.2 j i hji _ ((hSx.2.1 i).1 u), map_zero]
          · simp
        have hsum := congrArg (fun T : Op F => T u) hSx.1
        simp only [ContinuousLinearMap.sum_apply, hPu, Finset.sum_const_zero,
          ContinuousLinearMap.one_apply] at hsum
        exact hsum.symm
      exact sub_eq_zero.1 (hz _ (by rw [map_sub, hvw, sub_self]))
    intro i
    filter_upwards [good.eventually_nhds] with y hy
    have hy0 := hy.self_of_nhds
    have hSd : DifferentiableAt ℂ S y :=
      DifferentiableAt.fun_sum fun j _ => ((hy0.1 j).1).mul_const _
    have hfun : (fun z => S z * P i x * Ring.inverse (S z)) =ᶠ[𝓝 y] P i := by
      filter_upwards [hy] with z hz
      rw [← keyEq z hz i, mul_assoc, Ring.mul_inverse_cancel _ (keyUnit z hz), mul_one]
    exact ((hSd.mul_const _).mul (hSd.inverse (keyUnit y hy0))).congr_of_eventuallyEq hfun.symm
  · intro hD i
    exact bwd _ (P i) ((hD i).and (hS.mono fun y h => h.2.1 i))
