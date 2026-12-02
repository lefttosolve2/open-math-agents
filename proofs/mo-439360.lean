import OMAStatements.S_mo_439360

/-!
Proof. The relations force `x = y = 0`: from `x² = x` and `y = xz - zx` we get `xyx = 0`, so
`(yx)*(yx) = xyx = 0` and `yx = 0 = xy`; then `xz = xzx = zx`, so `y = 0` and `x = zy - yz = 0`.
What remains is one skew-adjoint contraction `z`, whose universal C*-algebra is `C(K, ℂ)` with
`K = {w : |w| ≤ 1, Re w = 0}` and `z` the coordinate function. For skew-adjoint `c` with `‖c‖ ≤ 1`
the spectrum of `c` lies in `K` (`i c` is self-adjoint), and the continuous functional calculus of
the normal element `c`, precomposed with restriction to the spectrum, maps `z` to `c`. Uniqueness:
star algebra maps of C*-algebras are continuous, and polynomials in the coordinate are dense
(`ContinuousMap.starAlgHom_ext_map_X`).
-/

open OMA.S_mo_439360

lemma pf5_zero {A : Type*} [CStarAlgebra A] {x y z : A} (h : relations x y z) : x = 0 ∧ y = 0 := by
  obtain ⟨hx, hxs, hy, hys, hxz, hyz, -, -⟩ := h
  have hxyx : x * y * x = 0 := by
    rw [← hxz]
    simp only [mul_sub, sub_mul, ← mul_assoc, hx]
    rw [mul_assoc x z x, mul_assoc x (z * x) x, mul_assoc z x x, hx, ← mul_assoc]
    noncomm_ring
  have hyx : y * x = 0 := by
    have : star (y * x) * (y * x) = 0 := by
      rw [star_mul, hxs, hys]
      calc x * y * (y * x) = x * (y * y) * x := by noncomm_ring
        _ = 0 := by rw [hy, hxyx]
    exact CStarRing.star_mul_self_eq_zero_iff _ |>.1 this
  have hxy : x * y = 0 := by
    have := congrArg star hyx
    rwa [star_mul, hxs, hys, star_zero] at this
  have h1 : x * z = x * z * x := by
    have : x * y = x * z - x * z * x := by
      rw [← hxz, mul_sub, ← mul_assoc, hx, mul_assoc]
    rw [hxy] at this
    exact sub_eq_zero.1 this.symm
  have h2 : z * x = x * z * x := by
    have : y * x = x * z * x - z * x := by
      rw [← hxz, sub_mul, mul_assoc z x x, hx]
    rw [hyx] at this
    exact (sub_eq_zero.1 this.symm).symm
  have hy0 : y = 0 := by rw [← hxz, h1, h2, sub_self]
  refine ⟨?_, hy0⟩
  have := hyz
  rw [hy0, zero_mul, mul_zero, sub_zero] at this
  exact neg_eq_zero.1 this.symm

theorem OMA.solution : type_of% @OMA.S_mo_439360.main := by
  let K : Set ℂ := {w | ‖w‖ ≤ 1 ∧ w.re = 0}
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact (isClosed_le continuous_norm continuous_const).inter
        (isClosed_eq Complex.continuous_re continuous_const)
    · exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset
        (fun w hw => by simpa using hw.1)
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  let z : C(K, ℂ) := (ContinuousMap.id ℂ).restrict K
  have hzX : Polynomial.toContinuousMapOnAlgHom K Polynomial.X = z := by
    ext w; simp [z]
  refine ⟨C(K, ℂ), inferInstance, 0, 0, z, ?_, ?_⟩
  · refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, ?_, ?_⟩
    · ext w
      apply Complex.ext <;> simp [z, w.2.2]
    · refine (ContinuousMap.norm_le _ zero_le_one).2 fun w => ?_
      simpa [z] using w.2.1
  · intro B _ a b c hrel
    obtain ⟨ha0, hb0⟩ := pf5_zero hrel
    obtain ⟨-, -, -, -, -, -, hcs, hcn⟩ := hrel
    have hnorm : IsStarNormal c := ⟨by rw [hcs]; exact (Commute.refl c).neg_left⟩
    have hsub : spectrum ℂ c ⊆ K := by
      intro w hw
      rcases subsingleton_or_nontrivial B with hB | hB
      · exact absurd (isUnit_of_subsingleton _) (spectrum.mem_iff.1 hw)
      refine ⟨le_trans (spectrum.norm_le_norm_of_mem hw) hcn, ?_⟩
      have hsa : IsSelfAdjoint (Complex.I • c) := by
        show star (Complex.I • c) = Complex.I • c
        rw [star_smul, hcs, Complex.star_def, Complex.conj_I, smul_neg, neg_smul, neg_neg]
      have hmem : Complex.I * w ∈ spectrum ℂ (Complex.I • c) := by
        have := spectrum.unit_smul_eq_smul c (Units.mk0 Complex.I Complex.I_ne_zero)
        rw [Units.smul_def] at this
        simp only [Units.val_mk0] at this
        rw [this]
        exact ⟨w, hw, rfl⟩
      have := hsa.im_eq_zero_of_mem_spectrum hmem
      simpa using this
    let ι : C(spectrum ℂ c, K) := ⟨Set.inclusion hsub, continuous_inclusion hsub⟩
    let f : StarAlgHom ℂ C(K, ℂ) B :=
      (cfcHom hnorm).comp (ContinuousMap.compStarAlgHom' ℂ ℂ ι)
    have hfz : f z = c := by
      have : (ContinuousMap.compStarAlgHom' ℂ ℂ ι) z =
          (ContinuousMap.id ℂ).restrict (spectrum ℂ c) := by
        ext w; rfl
      show cfcHom hnorm ((ContinuousMap.compStarAlgHom' ℂ ℂ ι) z) = c
      rw [this, cfcHom_id]
    refine ⟨f, ⟨by simp [ha0], by simp [hb0], hfz⟩, ?_⟩
    rintro g ⟨-, -, hgz⟩
    have cont : ∀ φ : StarAlgHom ℂ C(K, ℂ) B, Continuous φ := fun φ =>
      AddMonoidHomClass.continuous_of_bound φ 1
        (fun a => by simpa using NonUnitalStarAlgHom.norm_apply_le φ a)
    apply ContinuousMap.starAlgHom_ext_map_X (cont g) (cont f)
    rw [hzX, hgz, hfz]
