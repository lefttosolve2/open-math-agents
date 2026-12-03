import OMAStatements.S_arxiv_2302_13175
import Mathlib

private lemma isJacobsonRing_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro I hI
  by_cases hbot : I = ⊥
  · subst hbot
    refine le_antisymm ?_ Ideal.le_jacobson
    intro x hx
    rw [Ideal.mem_bot]
    by_contra hx0
    obtain ⟨p, hpgt, hp⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
    have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hspan_prime : (Ideal.span {(p : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
    have hspan_ne_bot : Ideal.span {(p : ℤ)} ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]
      exact hprime.ne_zero
    have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
      hspan_prime.isMaximal hspan_ne_bot
    have hmem : x ∈ Ideal.span {(p : ℤ)} :=
      Ideal.mem_sInf.mp hx ⟨bot_le, hmax⟩
    rw [Ideal.mem_span_singleton] at hmem
    have hdvd : p ∣ x.natAbs := Int.natCast_dvd.mp hmem
    have hle : p ≤ x.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hx0) hdvd
    omega
  · exact le_antisymm (sInf_le ⟨le_rfl, hI.isMaximal hbot⟩) Ideal.le_jacobson

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_13175.main := by
  intro k J hJ
  have : IsJacobsonRing ℤ := isJacobsonRing_int
  let F := MvPolynomial (Fin k) ℤ ⧸ J
  let : Field F := Ideal.Quotient.field J
  have hft : Algebra.FiniteType ℤ F :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ J) Ideal.Quotient.mk_surjective
  have hfin : Module.Finite ℤ F := finite_of_finite_type_of_isJacobsonRing ℤ F
  have hker_ne_bot : RingHom.ker (algebraMap ℤ F) ≠ ⊥ := by
    intro hker
    have hinj : Function.Injective (algebraMap ℤ F) :=
      (RingHom.injective_iff_ker_eq_bot _).mpr hker
    have hint : Algebra.IsIntegral ℤ F := Algebra.IsIntegral.of_finite ℤ F
    have hfield : IsField ℤ :=
      (Algebra.IsIntegral.isField_iff_isField (R := ℤ) (S := F) hinj).mpr (Field.toIsField F)
    obtain ⟨u, hu⟩ := hfield.mul_inv_cancel (show (2 : ℤ) ≠ 0 by omega)
    omega
  obtain ⟨z, hzker, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  have hzF : (z : F) = 0 := hzker
  let m : ℕ := z.natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr hz0
  have hmF : (m : F) = 0 := by
    rcases Int.natAbs_eq z with h | h
    · have : ((m : ℤ) : F) = 0 := by rwa [← h]
      simpa using this
    · have : -((m : ℤ) : F) = 0 := by
        have h1 : ((-(m : ℤ) : ℤ) : F) = 0 := by rwa [← h]
        simpa using h1
      simpa using neg_eq_zero.mp this
  obtain ⟨s, hs⟩ := hfin.fg_top
  let f : (s → Fin m) → F := fun c => ∑ x : s, (c x).val • x.1
  refine Finite.of_surjective f fun y => ?_
  have hy : y ∈ Submodule.span ℤ (s : Set F) := hs.symm ▸ Submodule.mem_top
  rw [Submodule.mem_span_finset] at hy
  obtain ⟨c, _, hc⟩ := hy
  refine ⟨fun x => ⟨(c x.1 % (m : ℤ)).toNat, ?_⟩, ?_⟩
  · have hmod_nn : 0 ≤ c x.1 % (m : ℤ) :=
      Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hm_pos.ne')
    have hmod_lt : c x.1 % (m : ℤ) < (m : ℤ) :=
      Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hm_pos)
    omega
  · simp only [f]
    rw [← hc, ← Finset.sum_attach s (fun x => c x • x)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hmod_nn : 0 ≤ c x.1 % (m : ℤ) :=
      Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hm_pos.ne')
    have hdiv : (m : ℤ) * (c x.1 / (m : ℤ)) + c x.1 % (m : ℤ) = c x.1 :=
      Int.mul_ediv_add_emod (c x.1) (m : ℤ)
    have hnat : (((c x.1 % (m : ℤ)).toNat : ℤ)) = c x.1 % (m : ℤ) :=
      Int.toNat_of_nonneg hmod_nn
    calc (c x.1 % (m : ℤ)).toNat • x.1
        = (c x.1 % (m : ℤ)) • x.1 := by rw [← natCast_zsmul, hnat]
      _ = ((m : ℤ) * (c x.1 / (m : ℤ)) + c x.1 % (m : ℤ)) • x.1 := by
            rw [add_zsmul, mul_zsmul, natCast_zsmul, nsmul_eq_mul, hmF, zero_mul, zero_add]
      _ = c x.1 • x.1 := by rw [hdiv]
