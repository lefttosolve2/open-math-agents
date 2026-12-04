import OMAStatements.S_arxiv_2302_13175

namespace OMA.P_arxiv_2302_13175

open OMA.S_arxiv_2302_13175

theorem solution : type_of% @OMA.S_arxiv_2302_13175.main := by
  intro k J hJ
  have hZ_jac : IsJacobsonRing ℤ := by
    rw [isJacobsonRing_iff_sInf_maximal]
    intro I hI
    by_cases hbot : I = ⊥
    · subst hbot
      refine ⟨{J : Ideal ℤ | J.IsMaximal}, fun _ h => Or.inl h, ?_⟩
      refine le_antisymm bot_le fun x hx => ?_
      rw [Ideal.mem_bot]
      by_contra hx0
      obtain ⟨p, hpgt, hp⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
      have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
      have hx_mem : x ∈ Ideal.span {(p : ℤ)} := (Submodule.mem_sInf.mp hx) _ hmax
      rw [Ideal.mem_span_singleton] at hx_mem
      have hdvd : p ∣ x.natAbs := Int.natCast_dvd.mp hx_mem
      have hle : p ≤ x.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hx0) hdvd
      omega
    · have hmax : I.IsMaximal := hI.isMaximal hbot
      exact ⟨{I}, fun J hJ => Or.inl (by rwa [Set.mem_singleton_iff.mp hJ]), by simp⟩
  let _ : IsJacobsonRing ℤ := hZ_jac
  let F := MvPolynomial (Fin k) ℤ ⧸ J
  let _ : Field F := Ideal.Quotient.field J
  have hft : Algebra.FiniteType ℤ F := by
    rw [Algebra.FiniteType.iff_quotient_mvPolynomial']
    exact ⟨Fin k, inferInstance, Ideal.Quotient.mkₐ ℤ J, Ideal.Quotient.mk_surjective⟩
  let _ : Module.Finite ℤ F := finite_of_finite_type_of_isJacobsonRing ℤ F
  -- Since F is a field integral over ℤ, ker(ℤ → F) ≠ ⊥ (else ℤ would be a field)!
  have hchar_ne : ringChar F ≠ 0 := by
    intro h0
    have hcp0 : CharP F 0 := h0 ▸ ringChar.charP F
    have hinj : Function.Injective (algebraMap ℤ F) := by
      let _ : CharZero F := @CharP.charP_to_charZero F _ hcp0
      exact Int.cast_injective
    have hZ_field : IsField ℤ :=
      Algebra.IsIntegral.isField_iff_isField hinj |>.mpr (Field.toIsField F)
    obtain ⟨u, hu⟩ := hZ_field.mul_inv_cancel (by norm_num : (2 : ℤ) ≠ 0)
    omega
  -- So CharP F p with p = ringChar F > 0, giving F a ZMod p algebra structure!
  let p : ℕ := ringChar F
  let _ : NeZero p := ⟨hchar_ne⟩
  let _ : CharP F p := ringChar.charP F
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have _ : Module.Finite (ZMod p) F :=
    Module.Finite.of_restrictScalars_finite ℤ (ZMod p) F
  exact Module.finite_of_finite (ZMod p)

end OMA.P_arxiv_2302_13175

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_13175.main :=
  OMA.P_arxiv_2302_13175.solution
