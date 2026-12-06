import OMAStatements.S_mo_292725
import Mathlib

open Polynomial

theorem OMA.m292725_unit {D : Type*} [CommRing D] [IsDomain D] (q : D[X]) (hq : IsUnit q) :
    IsUnit q.mirror := by
  obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp hq
  rw [mirror_C]
  exact Polynomial.isUnit_C.mpr hr

theorem OMA.m292725_mirror {D : Type*} [CommRing D] [IsDomain D] (p : D[X])
    (hp : Irreducible p) : Irreducible p.mirror := by
  refine irreducible_iff.mpr ⟨fun h => hp.not_isUnit ?_, fun g h hgh => ?_⟩
  · simpa [mirror_mirror] using OMA.m292725_unit _ h
  · have : p = g.mirror * h.mirror := by rw [← mirror_mul_of_domain, ← hgh, mirror_mirror]
    rcases hp.isUnit_or_isUnit this with h1 | h1
    · left; simpa [mirror_mirror] using OMA.m292725_unit _ h1
    · right; simpa [mirror_mirror] using OMA.m292725_unit _ h1

theorem OMA.m292725_taylor {D : Type*} [CommRing D] (r : D) (p : D[X]) :
    Irreducible (taylor r p) ↔ Irreducible p :=
  MulEquiv.irreducible_iff (taylorEquiv r).toRingEquiv.toMulEquiv

theorem OMA.solution : type_of% @OMA.S_mo_292725.main := by
  intro R K _ _ _ _ _ _ f a hf hu
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  set g := taylor a f with hgdef
  have hg : Irreducible g := (OMA.m292725_taylor a f).mpr hf
  have hg0 : IsUnit (g.coeff 0) := by rw [hgdef, taylor_coeff_zero]; exact hu
  have hnt : g.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr hg0.ne_zero)
  have hgK0 : (g.map (algebraMap R K)).coeff 0 ≠ 0 := by
    rw [coeff_map]; exact (hg0.map (algebraMap R K)).ne_zero
  have hntK : (g.map (algebraMap R K)).natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.mpr (Or.inr hgK0)
  have hmm : (g.map (algebraMap R K)).mirror = g.mirror.map (algebraMap R K) := by
    ext n
    rw [coeff_mirror, coeff_map, coeff_map, coeff_mirror, hnt, hntK,
      natDegree_map_eq_of_injective hinj]
  have hlc : g.mirror.leadingCoeff = g.coeff 0 := by
    rw [mirror_leadingCoeff, trailingCoeff, hnt]
  obtain ⟨u, hu'⟩ := hg0
  have hmon : (C (↑u⁻¹ : R) * g.mirror).Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, hlc, ← hu', Units.inv_mul]
  have hhirr : Irreducible (C (↑u⁻¹ : R) * g.mirror) :=
    (irreducible_isUnit_mul (Polynomial.isUnit_C.mpr (Units.isUnit _))).mpr
      (OMA.m292725_mirror g hg)
  have hK := (hmon.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hhirr
  rw [Polynomial.map_mul, map_C, ← hmm] at hK
  have hK2 := (irreducible_isUnit_mul (Polynomial.isUnit_C.mpr
    ((Units.isUnit _).map (algebraMap R K)))).mp hK
  have hK3 := OMA.m292725_mirror _ hK2
  rw [mirror_mirror, hgdef, map_taylor] at hK3
  exact (OMA.m292725_taylor _ _).mp hK3
