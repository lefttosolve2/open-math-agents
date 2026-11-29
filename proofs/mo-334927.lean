import OMAStatements.S_mo_334927

open MvPolynomial

private lemma finite_of_integral {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ))
    [Algebra.IsIntegral ℂ (MvPolynomial (Fin n) ℂ ⧸ I)] :
    (zeroLocus ℂ I).Finite := by
  classical
  let q := Ideal.Quotient.mkₐ ℂ I
  choose p hpmon hpzero using
    (fun i : Fin n => Algebra.IsIntegral.isIntegral (R := ℂ) (q (X i)))
  let T (i : Fin n) : Set ℂ := {z | (p i).IsRoot z}
  have hT (i) : (T i).Finite := Polynomial.finite_setOfPred_isRoot (hpmon i).ne_zero
  apply (Fintype.piFinset (fun i => (hT i).toFinset)).finite_toSet.subset
  intro x hx
  apply Fintype.mem_piFinset.mpr
  intro i
  rw [Set.Finite.mem_toFinset]
  let ev : (MvPolynomial (Fin n) ℂ ⧸ I) →ₐ[ℂ] ℂ :=
    Ideal.Quotient.liftₐ I (aeval x) hx
  have h := congrArg ev (hpzero i)
  have hev : ev (q (X i)) = x i := by
    change aeval x (X i) = x i
    simp
  change ev (Polynomial.aeval (q (X i)) (p i)) = ev 0 at h
  rw [← Polynomial.aeval_algHom_apply, hev, map_zero] at h
  exact h

private lemma every_value {n d : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ))
    (g : MvPolynomial (Fin (d + 1)) ℂ →ₐ[ℂ] (MvPolynomial (Fin n) ℂ ⧸ I))
    (hg : Function.Injective g) (hint : g.IsIntegral) (p : MvPolynomial (Fin n) ℂ)
    (hp : Ideal.Quotient.mk I p = g (X (0 : Fin (d + 1)))) :
    ∀ z : ℂ, ∃ x ∈ zeroLocus ℂ I, eval x p = z := by
  classical
  let R := MvPolynomial (Fin n) ℂ ⧸ I
  let S := MvPolynomial (Fin (d + 1)) ℂ
  let _ : Algebra S R := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral S R := ⟨hint⟩
  intro z
  let y : Fin (d + 1) → ℂ := fun _ => z
  let P : Ideal S := vanishingIdeal ℂ {y}
  have : P.IsMaximal := inferInstanceAs ((vanishingIdeal ℂ {y} : Ideal S).IsMaximal)
  have hker : RingHom.ker (algebraMap S R) ≤ P := by
    change RingHom.ker g.toRingHom ≤ P
    intro f hf
    have hzero : g f = 0 := hf
    have heq : f = 0 := hg (hzero.trans (g.map_zero).symm)
    rw [heq]
    exact P.zero_mem
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral P hker
  let M := Q.comap (Ideal.Quotient.mk I)
  have hM : M.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
  refine ⟨x, ?_, ?_⟩
  · intro f hf
    have hfM : f ∈ M := by
      change Ideal.Quotient.mk I f ∈ Q
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf]
      exact Q.zero_mem
    exact (mem_vanishingIdeal_singleton_iff x f).mp (hx ▸ hfM)
  · have hQx : g (X (0 : Fin (d + 1)) - C z) ∈ Q := by
      change (X (0 : Fin (d + 1)) - C z) ∈ Q.comap (algebraMap S R)
      rw [hQP]
      apply (mem_vanishingIdeal_singleton_iff y _).mpr
      simp [y]
    have hMdiff : p - C z ∈ M := by
      change Ideal.Quotient.mk I (p - C z) ∈ Q
      have hC : Ideal.Quotient.mk I (C z) = g (C z) := by
        change (Ideal.Quotient.mkₐ ℂ I) (algebraMap ℂ _ z) = g (algebraMap ℂ _ z)
        rw [AlgHom.commutes, AlgHom.commutes]
      rwa [map_sub, hp, hC, ← map_sub]
    have hz := (mem_vanishingIdeal_singleton_iff x _).mp (hx ▸ hMdiff)
    simpa [sub_eq_zero, aeval_eq_eval] using hz

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_334927.main := by
  classical
  intro n I
  constructor
  · intro hb
    by_cases htop : I = ⊤
    · simp [htop]
    obtain ⟨d, _, g, hg, hint⟩ := exists_integral_inj_algHom_of_quotient I htop
    let R := MvPolynomial (Fin n) ℂ ⧸ I
    cases d with
    | zero =>
      let S := MvPolynomial (Fin 0) ℂ
      let _ : Algebra S R := g.toRingHom.toAlgebra
      have : IsScalarTower ℂ S R := IsScalarTower.of_algebraMap_eq fun z => (g.commutes z).symm
      have : Algebra.IsIntegral S R := ⟨hint⟩
      have : Algebra.IsIntegral ℂ S :=
        Algebra.isIntegral_of_surjective (fun p => ⟨p.constantCoeff, p.eq_C_of_isEmpty.symm⟩)
      have : Algebra.IsIntegral ℂ R := Algebra.IsIntegral.trans S
      exact finite_of_integral I
    | succ d =>
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (I := I) (g (X (0 : Fin (d + 1))))
      obtain ⟨C, hC⟩ := hb.exists_norm_le
      have hcompact : IsCompact (Metric.closedBall (0 : Fin n → ℂ) C) :=
        isCompact_closedBall _ _
      obtain ⟨B, hB⟩ := (hcompact.image (MvPolynomial.continuous_eval (p := p))).isBounded.exists_norm_le
      let z : ℂ := (max B 0 + 1 : ℝ)
      obtain ⟨x, hx, hxz⟩ := every_value I g hg hint p hp z
      have hxball : x ∈ Metric.closedBall (0 : Fin n → ℂ) C := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hC x hx
      have hbound := hB z ⟨x, hxball, hxz⟩
      have hzpos : 0 ≤ max B 0 + 1 := by linarith [le_max_right B 0]
      change ‖((max B 0 + 1 : ℝ) : ℂ)‖ ≤ B at hbound
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hzpos] at hbound
      linarith [le_max_left B 0]
  · exact Set.Finite.isBounded
