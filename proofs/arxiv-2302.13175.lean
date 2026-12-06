import OMAStatements.S_arxiv_2302_13175

/-!
Proof of `OMA.S_arxiv_2302_13175.main`: `ℤ` is a Jacobson ring, so by Zariski's lemma
any maximal quotient `K = ℤ[X₁,…,Xₖ] ⧸ J` is finite over `ℤ` (hence integral over `ℤ`),
forcing `ker (ℤ →+* K)` to be maximal in `ℤ` and `K` to be a finite-dimensional space
over a finite prime field.
-/

private lemma isJacobsonRing_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_sInf_maximal]
  intro I hI
  by_cases hbot : I = ⊥
  · refine ⟨{J : Ideal ℤ | J.IsMaximal}, fun _ hJ => Or.inl hJ, ?_⟩
    subst hbot
    refine le_antisymm bot_le fun x hx => ?_
    by_contra hx0
    obtain ⟨p, hple, hp⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hJ_max : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hp_int.irreducible
    have hxJ : x ∈ Ideal.span {(p : ℤ)} := Ideal.mem_sInf.mp hx hJ_max
    have hdvd : (p : ℤ) ∣ x := Ideal.mem_span_singleton.mp hxJ
    have hdvd_nat : p ∣ x.natAbs := Int.natCast_dvd.mp hdvd
    have hle : p ≤ x.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hx0) hdvd_nat
    omega
  · exact ⟨{I}, fun _ hJI => Or.inl (hJI.symm ▸ hI.isMaximal hbot), by simp⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_13175.main := by
  intro k J hJ
  let K := MvPolynomial (Fin k) ℤ ⧸ J
  letI : Field K := Ideal.Quotient.field J
  have : IsJacobsonRing ℤ := isJacobsonRing_int
  have : Algebra.FiniteType ℤ K :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ J) Ideal.Quotient.mk_surjective
  have : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  have : Algebra.IsIntegral ℤ K := Algebra.IsIntegral.of_finite ℤ K
  let I : Ideal ℤ := RingHom.ker (algebraMap ℤ K)
  have hI_max : I.IsMaximal := by
    rw [show I = (⊥ : Ideal K).comap (algebraMap ℤ K) from RingHom.ker_eq_comap_bot _]
    exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal ⊥
  let p : ℤ := Submodule.IsPrincipal.generator I
  have hI_span : I = Ideal.span {p} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  have hp0 : p ≠ 0 := by
    intro hp
    have hI0 : I = ⊥ := by rw [hI_span, hp]; simp
    have h2n : (2 : ℤ) ∉ I := by rw [hI0]; simp
    obtain ⟨b, c, hc, hbc⟩ := hI_max.exists_inv h2n
    rw [hI0, Ideal.mem_bot] at hc
    omega
  have : NeZero p.natAbs := ⟨Int.natAbs_ne_zero.mpr hp0⟩
  have hfinR : Finite (ℤ ⧸ I) := by
    rw [hI_span]
    exact Finite.of_equiv _ (Int.quotientSpanEquivZMod p).symm.toEquiv
  let g : (ℤ ⧸ I) →+* K :=
    Ideal.Quotient.lift I (algebraMap ℤ K) fun _ hx => RingHom.mem_ker.mp hx
  letI : Algebra (ℤ ⧸ I) K := g.toAlgebra
  have : IsScalarTower ℤ (ℤ ⧸ I) K :=
    IsScalarTower.of_algebraMap_eq fun x => (Ideal.Quotient.lift_mk I _ _).symm
  have : Module.Finite (ℤ ⧸ I) K := Module.Finite.of_restrictScalars_finite ℤ (ℤ ⧸ I) K
  exact Module.finite_of_finite (ℤ ⧸ I)
