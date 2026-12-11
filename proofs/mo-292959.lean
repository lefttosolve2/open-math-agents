import OMAStatements.S_mo_292959
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.Polynomial.Ideal

namespace OMA.P_mo_292959

private lemma comap_maximalIdeal_eq {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (φ : R →+* S) [IsLocalHom φ] :
    (IsLocalRing.maximalIdeal S).comap φ = IsLocalRing.maximalIdeal R := by
  ext x
  simp only [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]

private lemma liesOver_maximalIdeal {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (φ : R →+* S) [IsLocalHom φ] :
    let : Algebra R S := φ.toAlgebra
    (IsLocalRing.maximalIdeal S).LiesOver (IsLocalRing.maximalIdeal R) := by
  let _ : Algebra R S := φ.toAlgebra
  refine ⟨?_⟩
  rw [Ideal.under_def]
  exact (comap_maximalIdeal_eq φ).symm

private lemma map_maximalIdeal_le {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (φ : R →+* S) [IsLocalHom φ] :
    Ideal.map φ (IsLocalRing.maximalIdeal R) ≤ IsLocalRing.maximalIdeal S := by
  rw [Ideal.map_le_iff_le_comap, comap_maximalIdeal_eq φ]

private lemma quotient_isLocalRing_and_maximal {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (φ : R →+* S) [IsLocalHom φ] :
    let I := Ideal.map φ (IsLocalRing.maximalIdeal R)
    let n' := (IsLocalRing.maximalIdeal S).map (Ideal.Quotient.mk I)
    n'.IsMaximal ∧
    (∀ J : Ideal (S ⧸ I), J ≠ ⊤ → J ≤ n') := by
  intro I n'
  have hle : I ≤ IsLocalRing.maximalIdeal S := map_maximalIdeal_le φ
  have hmax : n'.IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    let e := DoubleQuot.quotQuotEquivQuotOfLE hle
    let _ : Field (S ⧸ IsLocalRing.maximalIdeal S) := Ideal.Quotient.field _
    exact e.toMulEquiv.isField (Field.toIsField _)
  refine ⟨hmax, fun J hJ => ?_⟩
  have hcomap_ne_top : J.comap (Ideal.Quotient.mk I) ≠ ⊤ := by
    intro htop
    apply hJ
    rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective J, htop, Ideal.map_top]
  have hcomap_le := IsLocalRing.le_maximalIdeal hcomap_ne_top
  calc J = (J.comap (Ideal.Quotient.mk I)).map (Ideal.Quotient.mk I) :=
        (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective J).symm
    _ ≤ n' := Ideal.map_mono hcomap_le

private lemma general_ineq {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    (φ : R →+* S) [IsLocalHom φ] :
    ringKrullDim S ≤
      ringKrullDim R + ringKrullDim (S ⧸ Ideal.map φ (IsLocalRing.maximalIdeal R)) := by
  let _ : Algebra R S := φ.toAlgebra
  have hLO := liesOver_maximalIdeal φ
  have h_ht := Ideal.height_le_height_add_of_liesOver
    (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal S)
  have hmax : ((IsLocalRing.maximalIdeal S).map
      (Ideal.Quotient.mk (Ideal.map φ (IsLocalRing.maximalIdeal R)))).IsMaximal :=
    (quotient_isLocalRing_and_maximal φ).1
  have h_ht_le : (((IsLocalRing.maximalIdeal S).map
      (Ideal.Quotient.mk (Ideal.map φ (IsLocalRing.maximalIdeal R)))).height : WithBot ℕ∞) ≤
      ringKrullDim (S ⧸ Ideal.map φ (IsLocalRing.maximalIdeal R)) :=
    Ideal.height_le_ringKrullDim_of_isPrime
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := S),
      ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)]
  have h_coe : ((IsLocalRing.maximalIdeal S).height : WithBot ℕ∞) ≤
      ((IsLocalRing.maximalIdeal R).height : WithBot ℕ∞) +
      (((IsLocalRing.maximalIdeal S).map
        (Ideal.Quotient.mk (Ideal.map φ (IsLocalRing.maximalIdeal R)))).height : WithBot ℕ∞) := by
    exact_mod_cast h_ht
  exact h_coe.trans (add_le_add_right h_ht_le _)

private lemma flat_eq {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    (φ : R →+* S) [IsLocalHom φ] (hflat : @Module.Flat R S _ _ φ.toModule) :
    ringKrullDim S =
      ringKrullDim R + ringKrullDim (S ⧸ Ideal.map φ (IsLocalRing.maximalIdeal R)) := by
  let _ : Algebra R S := φ.toAlgebra
  have _ : Module.Flat R S := hflat
  have hLO := liesOver_maximalIdeal φ
  have h_ht := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    (IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal S)
  let I := Ideal.map φ (IsLocalRing.maximalIdeal R)
  let n' := (IsLocalRing.maximalIdeal S).map (Ideal.Quotient.mk I)
  have ⟨hn'_max, hn'_uniq⟩ := quotient_isLocalRing_and_maximal φ
  have h_dim_quot : (n'.height : WithBot ℕ∞) = ringKrullDim (S ⧸ I) := by
    have : Nontrivial (S ⧸ I) := ⟨⟨0, 1, fun h => hn'_max.ne_top (by
      rw [Ideal.eq_top_iff_one]
      have : (1 : S ⧸ I) = 0 := h.symm
      rw [this]
      exact n'.zero_mem)⟩⟩
    have h_le : (n'.height : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ I) :=
      Ideal.height_le_ringKrullDim_of_isPrime
    have h_ge : ringKrullDim (S ⧸ I) ≤ (n'.height : WithBot ℕ∞) := by
      rw [ringKrullDim_le_iff_height_le]
      intro p hp
      exact WithBot.coe_le_coe.mpr (Ideal.height_mono (hn'_uniq p hp.ne_top))
    exact le_antisymm h_le h_ge
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := S),
      ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R),
      ← h_dim_quot]
  exact_mod_cast h_ht

private lemma counterexample :
    ∃ (R S : Type) (_ : CommRing R) (_ : CommRing S) (_ : IsLocalRing R) (_ : IsLocalRing S)
      (_ : IsNoetherianRing R) (_ : IsNoetherianRing S) (φ : R →+* S) (_ : IsLocalHom φ),
      Function.Surjective φ ∧
      ringKrullDim S <
        ringKrullDim R + ringKrullDim (S ⧸ Ideal.map φ (IsLocalRing.maximalIdeal R)) := by
  let p : Ideal (Polynomial ℚ) := Ideal.span {Polynomial.X}
  have hp_max : p.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X (R := ℚ))
  have hp_prime : p.IsPrime := hp_max.isPrime
  have hnotfield : ¬IsField (Polynomial ℚ) := by
    intro hf
    obtain ⟨y, hy⟩ := hf.mul_inv_cancel (Polynomial.X_ne_zero (R := ℚ))
    have h1 := congrArg (Polynomial.eval 0) hy
    simp at h1
  let R := Localization.AtPrime p
  let ev : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom 0
  have hev_unit : ∀ y : p.primeCompl, IsUnit (ev y.1) := by
    intro ⟨y, hy⟩
    rw [isUnit_iff_ne_zero]
    intro hy0
    apply hy
    change y ∈ Ideal.span {Polynomial.X}
    rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff]
    rw [Polynomial.coeff_zero_eq_eval_zero]; exact hy0
  let φ : R →+* ℚ := IsLocalization.lift hev_unit
  have hφ_surj : Function.Surjective φ := by
    intro q
    refine ⟨algebraMap (Polynomial ℚ) R (Polynomial.C q), ?_⟩
    simp [φ, IsLocalization.lift_eq, ev]
  have : IsLocalHom φ := IsLocalHom.of_surjective φ hφ_surj
  have hdim_R : ringKrullDim R = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p R]
    have hht := IsPrincipalIdealRing.height_eq_one_of_isMaximal p hnotfield
    rw [hht]
    rfl
  have hdim_Q : ringKrullDim ℚ = 0 := ringKrullDim_eq_zero_of_field ℚ
  have hdim_fib : ringKrullDim (ℚ ⧸ Ideal.map φ (IsLocalRing.maximalIdeal R)) = 0 := by
    have hle : Ideal.map φ (IsLocalRing.maximalIdeal R) ≤ IsLocalRing.maximalIdeal ℚ :=
      map_maximalIdeal_le φ
    have hbot : Ideal.map φ (IsLocalRing.maximalIdeal R) = ⊥ := by
      rw [IsLocalRing.maximalIdeal_eq_bot] at hle
      exact le_bot_iff.mp hle
    rw [hbot]
    exact ringKrullDim_eq_zero_of_isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient (⊥ : Ideal ℚ)).mp
        (IsLocalRing.maximalIdeal_eq_bot (R := ℚ) ▸ IsLocalRing.maximalIdeal.isMaximal ℚ))
  refine ⟨R, ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, φ, inferInstance, hφ_surj, ?_⟩
  rw [hdim_R, hdim_Q, hdim_fib, add_zero]
  exact zero_lt_one

end OMA.P_mo_292959

theorem OMA.solution : type_of% @OMA.S_mo_292959.main :=
  ⟨OMA.P_mo_292959.general_ineq, OMA.P_mo_292959.flat_eq, OMA.P_mo_292959.counterexample⟩
