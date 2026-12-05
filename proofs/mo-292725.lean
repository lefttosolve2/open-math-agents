import OMAStatements.S_mo_292725
import Mathlib

open Polynomial

theorem OMA.irr_mirror {D : Type} [CommRing D] [IsDomain D] (p : D[X]) :
    Irreducible p.mirror ↔ Irreducible p :=
  MulEquiv.irreducible_iff
    ({ toFun := mirror, invFun := mirror, left_inv := mirror_mirror, right_inv := mirror_mirror,
       map_mul' := fun p q => mirror_mul_of_domain p q } : D[X] ≃* D[X])

theorem OMA.irr_shift {D : Type} [CommRing D] (a : D) (p : D[X]) :
    Irreducible (p.comp (X + C a)) ↔ Irreducible p :=
  MulEquiv.irreducible_iff (algEquivAevalXAddC a)

theorem OMA.solution : type_of% @OMA.S_mo_292725.main := by
  intro R K _ _ _ _ _ _ f a hf hu
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hgirr : Irreducible (f.comp (X + C a)) := (OMA.irr_shift a f).mpr hf
  have hg0 : (f.comp (X + C a)).coeff 0 = f.eval a := by
    simp [coeff_zero_eq_eval_zero, eval_comp]
  set g := f.comp (X + C a) with hg
  have hg0u : IsUnit (g.coeff 0) := hg0 ▸ hu
  have hg0ne : g.coeff 0 ≠ 0 := hg0u.ne_zero
  have ht1 : g.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (.inr hg0ne)
  have ht2 : (g.map (algebraMap R K)).natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.mpr (.inr (by
      rw [coeff_map]; exact fun h0 => hg0ne (hinj (h0.trans (map_zero _).symm))))
  have hlead : g.mirror.leadingCoeff = g.coeff 0 := by
    rw [mirror_leadingCoeff, trailingCoeff_eq_coeff_zero hg0ne]
  obtain ⟨u, hu'⟩ := hg0u
  have hmon : (C (↑u⁻¹ : R) * g.mirror).Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, hlead, ← hu']; simp
  have hirr : Irreducible (C (↑u⁻¹ : R) * g.mirror) :=
    (irreducible_isUnit_mul (isUnit_C.mpr (Units.isUnit _))).mpr ((OMA.irr_mirror g).mpr hgirr)
  have h1 := (hmon.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hirr
  rw [Polynomial.map_mul, map_C] at h1
  have h2 : Irreducible (g.mirror.map (algebraMap R K)) :=
    (irreducible_isUnit_mul (isUnit_C.mpr ((Units.isUnit _).map (algebraMap R K)))).mp h1
  have h3 : g.mirror.map (algebraMap R K) = (g.map (algebraMap R K)).mirror := by
    ext n
    rw [coeff_map, coeff_mirror, coeff_mirror, coeff_map, natDegree_map_eq_of_injective hinj,
      ht1, ht2]
  rw [h3, OMA.irr_mirror] at h2
  have h4 : g.map (algebraMap R K) = (f.map (algebraMap R K)).comp (X + C (algebraMap R K a)) := by
    simp [hg, map_comp]
  rw [h4, OMA.irr_shift] at h2
  exact h2
