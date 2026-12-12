import OMAStatements.S_mo_138146
import Mathlib.Tactic

open Algebra Polynomial OMA.S_mo_138146

private theorem quotient_is_coequalizer :
    IsAlgebraCoequalizer (aeval (2 : ℤ)) (aeval (0 : ℤ))
      (Ideal.Quotient.mkₐ ℤ twoIdeal) := by
  let q := Ideal.Quotient.mkₐ ℤ twoIdeal
  have hq : q 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  refine ⟨?_, ?_⟩
  · apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, aeval_X]
    rw [map_zero]
    exact hq
  · intro T _ _ h hh
    have htwo : h 2 = 0 := by
      have he := DFunLike.congr_fun hh (X : ℤ[X])
      simpa using he
    have hkill (a : ℤ) (ha : a ∈ twoIdeal) : h a = 0 := by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [map_mul, htwo, zero_mul]
    refine ⟨Ideal.Quotient.liftₐ twoIdeal h hkill, Ideal.Quotient.liftₐ_comp .., ?_⟩
    intro k hk
    exact Ideal.Quotient.algHom_ext ℤ (hk.trans (Ideal.Quotient.liftₐ_comp ..).symm)

private theorem quotient_has_nonzero_h1 : Nontrivial (H1Cotangent ℤ ModTwo) := by
  let q := Ideal.Quotient.mkₐ ℤ twoIdeal
  let P := Extension.ofSurjective q (Ideal.Quotient.mkₐ_surjective ℤ twoIdeal)
  have hk : P.ker = twoIdeal := Ideal.Quotient.mkₐ_ker ℤ twoIdeal
  have hmem : (2 : ℤ) ∈ twoIdeal := Ideal.subset_span (Set.mem_singleton _)
  let x : P.ker := ⟨2, by rw [hk]; exact hmem⟩
  have hx : P.ker.toCotangent x ≠ 0 := by
    intro h
    have hm := (Ideal.toCotangent_eq_zero _ x).mp h
    have hm' : (2 : ℤ) ∈ ((RingHom.ker (q : ℤ →+* ModTwo)) ^ 2 : Ideal ℤ) := hm
    rw [Ideal.Quotient.mkₐ_ker] at hm'
    have hnot : (2 : ℤ) ∉ twoIdeal ^ 2 := by
      unfold twoIdeal
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      norm_num
    exact hnot hm'
  let e := P.h1CotangentEquivCotangent
  refine ⟨⟨e.symm (P.ker.toCotangent x), e.symm 0, ?_⟩⟩
  exact fun h => hx (e.symm.injective h)

private theorem id_is_coequalizer :
    IsAlgebraCoequalizer (AlgHom.id ℚ ℚ[X]) (AlgHom.id ℚ ℚ[X]) (AlgHom.id ℚ ℚ[X]) := by
  refine ⟨rfl, ?_⟩
  intro T _ _ h _
  exact ⟨h, by simp, fun k hk => by simpa using hk⟩

private theorem cone_has_nonzero_h1 :
    Nontrivial (LinearMap.ker
      ((LinearMap.id : Ω[ℚ[X]⁄ℚ] →ₗ[ℚ[X]] Ω[ℚ[X]⁄ℚ]) - LinearMap.id)) := by
  let e := KaehlerDifferential.polynomialEquiv ℚ
  refine ⟨⟨⟨e.symm 1, by simp⟩, 0, ?_⟩⟩
  intro h
  have he : e.symm (1 : ℚ[X]) = e.symm 0 := by
    simpa using congrArg Subtype.val h
  exact one_ne_zero (e.symm.injective he)

theorem OMA.solution : type_of% @OMA.S_mo_138146.main := by
  exact ⟨⟨quotient_is_coequalizer, inferInstance, inferInstance, quotient_has_nonzero_h1⟩,
    ⟨id_is_coequalizer, inferInstance, cone_has_nonzero_h1⟩⟩
