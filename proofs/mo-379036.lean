import OMAStatements.S_mo_379036
open OMA.S_mo_379036
namespace OMAAux_S_mo_379036
open Polynomial
local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
theorem main_aux : ¬ (∀ (A R S : Type) [CommRing A] [HenselianLocalRing A] [CommRing R] [CommRing S]
    [Algebra A R] [Algebra A S] [Algebra R S] [IsScalarTower A R S]
    [Algebra.FiniteType A R] [Algebra.FiniteType A S] [Algebra.Smooth R S],
    (∃ s : S →+* R ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A R),
      s.comp (algebraMap R S) = Ideal.Quotient.mk _) →
    ∃ g : S →+* R, g.comp (algebraMap R S) = RingHom.id R) := by
  intro H
  have h2 : IsUnit (2 : ℤ_[5]) := by
    rw [PadicInt.isUnit_iff]
    have : ‖((2:ℤ) : ℤ_[5])‖ = 1 := by
      refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp (fun h => ?_))
      rw [PadicInt.norm_int_lt_one_iff_dvd] at h
      omega
    simpa using this
  obtain ⟨v, hv⟩ := h2.exists_right_inv
  have hens : HenselianLocalRing ℤ_[5] :=
    { is_henselian := fun f hf a0 h0 hd =>
        (IsAdicComplete.henselianRing ℤ_[5] (IsLocalRing.maximalIdeal ℤ_[5])).is_henselian
          f hf a0 h0 (hd.map _) }
  let a : ℤ_[5][X] := 1 + C 5 * X
  let P : StandardEtalePair ℤ_[5][X] :=
    { f := X ^ 2 - C a
      monic_f := monic_X_pow_sub_C a two_ne_zero
      g := X
      cond := by
        refine ⟨C (C v), 0, 1, ?_⟩
        have e : (2 : ℤ_[5][X]) * C v = 1 := by
          rw [← map_ofNat C 2, ← map_mul, hv, map_one]
        have e' : (2 : ℤ_[5][X][X]) * C (C v) = 1 := by
          rw [← map_ofNat C 2, ← map_mul, e, map_one]
        rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero, mul_zero, add_zero, pow_one]
        simp only [Nat.cast_ofNat, map_ofNat, pow_one, Nat.add_one_sub_one]
        linear_combination X * e' }
  letI : Algebra ℤ_[5] P.Ring :=
    ((algebraMap ℤ_[5][X] P.Ring).comp (algebraMap ℤ_[5] ℤ_[5][X])).toAlgebra
  haveI : IsScalarTower ℤ_[5] ℤ_[5][X] P.Ring := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FiniteType ℤ_[5][X] P.Ring := inferInstance
  haveI : Algebra.FiniteType ℤ_[5] P.Ring :=
    Algebra.FiniteType.trans (S := ℤ_[5][X]) inferInstance inferInstance
  haveI : Algebra.Smooth ℤ_[5][X] P.Ring := inferInstance
  have main := H ℤ_[5] ℤ_[5][X] P.Ring ?_
  · obtain ⟨g, hg⟩ := main
    have hX := P.hasMap_X.1
    have e : (P.X) ^ 2 = algebraMap ℤ_[5][X] P.Ring a := by
      have : aeval P.X (X ^ 2 - C a) = 0 := hX
      rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at this
      exact this
    have e2 : (g P.X) ^ 2 = a := by
      rw [← map_pow, e]
      exact RingHom.congr_fun hg a
    have hd := congrArg natDegree e2
    have ha : a.natDegree = 1 := by
      have h5 : (5 : ℤ_[5]) ≠ 0 := by norm_num
      show (1 + C 5 * X : ℤ_[5][X]).natDegree = 1
      rw [add_comm, ← C_1, natDegree_add_C, natDegree_C_mul_X _ h5]
    rw [natDegree_pow, ha] at hd
    omega
  · set J := (IsLocalRing.maximalIdeal ℤ_[5]).map (algebraMap ℤ_[5] ℤ_[5][X]) with hJ
    have h5 : Ideal.Quotient.mk J (C 5) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      refine Ideal.mem_map_of_mem _ ?_
      rw [PadicInt.maximalIdeal_eq_span_p]
      exact Ideal.mem_span_singleton_self _
    have hm : P.HasMap (1 : ℤ_[5][X] ⧸ J) := by
      constructor
      · show aeval (1 : ℤ_[5][X] ⧸ J) (X ^ 2 - C a) = 0
        rw [map_sub, map_pow, aeval_X, aeval_C, one_pow, sub_eq_zero,
          Ideal.Quotient.algebraMap_eq]
        simp only [a, map_add, map_mul, map_one, h5, zero_mul, add_zero]
      · show IsUnit (aeval (1 : ℤ_[5][X] ⧸ J) X)
        rw [aeval_X]
        exact isUnit_one
    refine ⟨(P.lift 1 hm).toRingHom, ?_⟩
    refine RingHom.ext (fun r => ?_)
    exact (P.lift 1 hm).commutes r
end OMAAux_S_mo_379036

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_379036.main) := by exact @OMAAux_S_mo_379036.main_aux
