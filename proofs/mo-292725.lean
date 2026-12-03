import OMAStatements.S_mo_292725
import Mathlib

namespace OMA.X_mo_292725
open Polynomial

theorem rev_rev {S : Type*} [Semiring S] {f : S[X]} (h : f.coeff 0 ≠ 0) :
    f.reverse.reverse = f := by
  have hd : f.reverse.natDegree = f.natDegree := by
    rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr h), Nat.sub_zero]
  calc f.reverse.reverse = reflect f.reverse.natDegree f.reverse := rfl
    _ = reflect f.natDegree (reflect f.natDegree f) := by rw [hd]; rfl
    _ = f := reflect_reflect

theorem trailing_unit {S : Type*} [Semiring S] [Nontrivial S] {f : S[X]} (h : IsUnit (f.coeff 0)) :
    IsUnit f.reverse.leadingCoeff := by
  rw [reverse_leadingCoeff, trailingCoeff, natTrailingDegree_eq_zero.mpr (Or.inr h.ne_zero)]
  exact h

theorem irr_reverse {S : Type*} [CommRing S] [IsDomain S] (p : S[X])
    (hp0 : IsUnit (p.coeff 0)) (h : Irreducible p) : Irreducible p.reverse := by
  have hc0 : p.coeff 0 ≠ 0 := hp0.ne_zero
  have hdeg : p.reverse.natDegree = p.natDegree := by
    rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr hc0), Nat.sub_zero]
  have hrr := rev_rev hc0
  have hlcu := trailing_unit hp0
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 : p.reverse.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    rw [hdeg] at h0
    apply h.not_isUnit
    rw [eq_C_of_natDegree_eq_zero h0]
    exact isUnit_C.mpr hp0
  · intro g k hgk
    have hlc : p.reverse.leadingCoeff = g.leadingCoeff * k.leadingCoeff := by
      rw [hgk, leadingCoeff_mul]
    have hg0k0 : g.coeff 0 * k.coeff 0 = p.leadingCoeff := by
      rw [← coeff_zero_reverse, hgk, mul_coeff_zero]
    have hpl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr h.ne_zero
    rw [← hg0k0] at hpl
    have hg0 : g.coeff 0 ≠ 0 := left_ne_zero_of_mul hpl
    have hk0 : k.coeff 0 ≠ 0 := right_ne_zero_of_mul hpl
    have hpe : p = g.reverse * k.reverse := by rw [← hrr, hgk, reverse_mul_of_domain]
    rw [hlc] at hlcu
    rcases h.isUnit_or_isUnit hpe with hu | hu
    · left
      have h1 : g.reverse.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
      rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr hg0), Nat.sub_zero] at h1
      rw [eq_C_of_natDegree_eq_zero h1]
      apply isUnit_C.mpr
      have := isUnit_of_mul_isUnit_left hlcu
      rwa [leadingCoeff, h1] at this
    · right
      have h1 : k.reverse.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
      rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr hk0), Nat.sub_zero] at h1
      rw [eq_C_of_natDegree_eq_zero h1]
      apply isUnit_C.mpr
      have := isUnit_of_mul_isUnit_right hlcu
      rwa [leadingCoeff, h1] at this

theorem reverse_map_inj {S T : Type*} [Semiring S] [Semiring T] (φ : S →+* T)
    (hφ : Function.Injective φ) (f : S[X]) : (f.map φ).reverse = f.reverse.map φ := by
  unfold reverse
  rw [natDegree_map_eq_of_injective hφ, reflect_map]

end OMA.X_mo_292725

open Polynomial OMA.X_mo_292725 in
theorem OMA.solution : type_of% @OMA.S_mo_292725.main := by
  intro R K _ _ _ _ _ _ f a hf hu
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  set φ := algebraMap R K
  set g := taylor a f with hgdef
  have hg : Irreducible g := by
    rw [hgdef, ← coe_taylorEquiv]
    exact (MulEquiv.irreducible_iff (taylorEquiv a)).mpr hf
  have hg0 : IsUnit (g.coeff 0) := by rw [hgdef, taylor_coeff_zero]; exact hu
  have hrg := irr_reverse g hg0 hg
  obtain ⟨u, hu'⟩ := trailing_unit hg0
  have hm : (C (↑u⁻¹ : R) * g.reverse).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu', Units.inv_mul])
  have hmirr : Irreducible (C (↑u⁻¹ : R) * g.reverse) :=
    (irreducible_isUnit_mul (isUnit_C.mpr (Units.isUnit _))).mpr hrg
  have hmK := (Monic.irreducible_iff_irreducible_map_fraction_map (K := K) hm).mp hmirr
  rw [Polynomial.map_mul, map_C] at hmK
  have hrK : Irreducible (g.reverse.map φ) :=
    (irreducible_isUnit_mul (isUnit_C.mpr ((Units.isUnit _).map φ))).mp hmK
  rw [← reverse_map_inj φ hinj] at hrK
  have hgm0 : (g.map φ).coeff 0 ≠ 0 := by
    rw [coeff_map]
    exact (map_ne_zero_iff φ hinj).mpr hg0.ne_zero
  have hlm : IsUnit ((g.map φ).reverse.coeff 0) := by
    rw [coeff_zero_reverse]
    apply isUnit_iff_ne_zero.mpr
    rw [leadingCoeff_map_of_injective hinj]
    exact (map_ne_zero_iff φ hinj).mpr (leadingCoeff_ne_zero.mpr hg.ne_zero)
  have hgK := irr_reverse _ hlm hrK
  rw [rev_rev hgm0, hgdef, map_taylor, ← coe_taylorEquiv] at hgK
  exact (MulEquiv.irreducible_iff (taylorEquiv (φ a))).mp hgK
