import OMAStatements.S_mo_292725
import Mathlib

/-!
# Proof for MathOverflow 292725

Proves `OMA.S_mo_292725.main`: over an integrally closed domain `R` with fraction field `K`,
if `f : R[X]` is irreducible and `f.eval a` is a unit `u`, then translating `g = f.comp (X + C a)`
and reversing yields a polynomial `C ↑u⁻¹ * g.reverse` that is monic and irreducible in `R[X]`.
Applying `Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map` transports
irreducibility to `K[X]`, and reversing and translating back yields irreducibility of
`f.map (algebraMap R K)`.
-/

namespace OMA.P_mo_292725

open Polynomial

private lemma natDegree_reverse_eq {A : Type*} [CommRing A] [Nontrivial A] {p : A[X]}
    (hp0 : p.coeff 0 ≠ 0) : p.reverse.natDegree = p.natDegree := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_reverse]
    dsimp only [revAt, DFunLike.coe]
    have hle : ¬ n ≤ p.natDegree := not_le.mpr hn
    rw [if_neg hle]
    exact coeff_eq_zero_of_natDegree_lt hn
  · rw [coeff_reverse, revAt_le le_rfl, Nat.sub_self]
    exact hp0

private lemma reverse_reverse_eq {A : Type*} [CommRing A] [Nontrivial A] {p : A[X]}
    (hp0 : p.coeff 0 ≠ 0) : p.reverse.reverse = p := by
  ext n
  rw [coeff_reverse, coeff_reverse, natDegree_reverse_eq hp0, revAt_invol]

private lemma reverse_C_eq {A : Type*} [CommRing A] (r : A) : (C r).reverse = C r := by
  ext n
  rw [coeff_reverse, natDegree_C]
  cases n with
  | zero => simp [revAt]
  | succ m =>
    dsimp only [revAt, DFunLike.coe]
    rw [if_neg (Nat.not_succ_le_zero m)]

private lemma isUnit_of_isUnit_reverse {A : Type*} [CommRing A] [IsDomain A] {p : A[X]}
    (hp0 : p.coeff 0 ≠ 0) (hu : IsUnit p.reverse) : IsUnit p := by
  obtain ⟨r, hr, hCr⟩ := isUnit_iff.mp hu
  have hrev := congr_arg reverse hCr
  rw [reverse_C_eq, reverse_reverse_eq hp0] at hrev
  exact isUnit_iff.mpr ⟨r, hr, hrev⟩

private lemma irreducible_reverse_of {A : Type*} [CommRing A] [IsDomain A] {p : A[X]}
    (hp0 : p.coeff 0 ≠ 0) (hp : Irreducible p) : Irreducible p.reverse := by
  refine ⟨fun hu => hp.not_isUnit (isUnit_of_isUnit_reverse hp0 hu), fun a b hab => ?_⟩
  have hrev0 : p.reverse.coeff 0 ≠ 0 := by
    rw [coeff_reverse, revAt_le (Nat.zero_le _), Nat.sub_zero]
    exact leadingCoeff_ne_zero.mpr hp.ne_zero
  have hab0 : a.coeff 0 * b.coeff 0 ≠ 0 := by
    rw [← mul_coeff_zero, ← hab]
    exact hrev0
  have ha0 : a.coeff 0 ≠ 0 := left_ne_zero_of_mul hab0
  have hb0 : b.coeff 0 ≠ 0 := right_ne_zero_of_mul hab0
  have ha_ne0 : a ≠ 0 := fun h => ha0 (by simp [h])
  have hb_ne0 : b ≠ 0 := fun h => hb0 (by simp [h])
  have hlead : a.leadingCoeff * b.leadingCoeff ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr ha_ne0) (leadingCoeff_ne_zero.mpr hb_ne0)
  have hmul : p = a.reverse * b.reverse := by
    calc p = p.reverse.reverse := (reverse_reverse_eq hp0).symm
      _ = (a * b).reverse := congr_arg reverse hab
      _ = a.reverse * b.reverse := reverse_mul hlead
  rcases hp.isUnit_or_isUnit hmul with ha | hb
  · left; exact isUnit_of_isUnit_reverse ha0 ha
  · right; exact isUnit_of_isUnit_reverse hb0 hb

private lemma irreducible_reverse_iff {A : Type*} [CommRing A] [IsDomain A] {p : A[X]}
    (hp0 : p.coeff 0 ≠ 0) : Irreducible p ↔ Irreducible p.reverse := by
  refine ⟨irreducible_reverse_of hp0, fun hrev => ?_⟩
  have hrev0 : p.reverse.coeff 0 ≠ 0 := by
    have hp_ne0 : p ≠ 0 := fun h => hp0 (by simp [h])
    rw [coeff_reverse, revAt_le (Nat.zero_le _), Nat.sub_zero]
    exact leadingCoeff_ne_zero.mpr hp_ne0
  have h := irreducible_reverse_of hrev0 hrev
  rwa [reverse_reverse_eq hp0] at h

private lemma reverse_map_eq {R K : Type*} [CommRing R] [CommRing K] {i : R →+* K}
    (hi : Function.Injective i) (p : R[X]) : (p.map i).reverse = p.reverse.map i := by
  ext n
  simp only [coeff_reverse, coeff_map, natDegree_map_eq_of_injective hi]

private noncomputable def shiftEquiv (A : Type*) [CommRing A] (a : A) : A[X] ≃+* A[X] where
  toFun p := p.comp (X + C a)
  invFun p := p.comp (X - C a)
  left_inv p := by
    dsimp only
    rw [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
  right_inv p := by
    dsimp only
    rw [comp_assoc, sub_comp, X_comp, C_comp, add_sub_cancel_right, comp_X]
  map_mul' p q := mul_comp p q (X + C a)
  map_add' p q := by simp [add_comp]

private lemma irreducible_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) {x : A} (hx : Irreducible x) : Irreducible (e x) := by
  refine ⟨fun hu => hx.not_isUnit ?_, fun a b hab => ?_⟩
  · simpa using hu.map e.symm.toRingHom
  · have hxy : x = e.symm a * e.symm b := by
      have := congr_arg e.symm hab
      simpa [map_mul] using this
    rcases hx.isUnit_or_isUnit hxy with ha | hb
    · left; simpa using ha.map e.toRingHom
    · right; simpa using hb.map e.toRingHom

end OMA.P_mo_292725

open Polynomial

/-- Proves `OMA.S_mo_292725.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_292725.main := by
  intro R K _ _ _ _ _ _ f a hf hu
  let g : R[X] := f.comp (X + C a)
  have hg_irr : Irreducible g :=
    OMA.P_mo_292725.irreducible_of_ringEquiv (OMA.P_mo_292725.shiftEquiv R a) hf
  have hg0_eval : g.coeff 0 = f.eval a := by
    rw [coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add]
  obtain ⟨u, hu_eq⟩ := hg0_eval ▸ hu
  have hg0_ne0 : g.coeff 0 ≠ 0 := hu_eq ▸ u.ne_zero
  let M : R[X] := C (↑u⁻¹ : R) * g.reverse
  have hM_deg : M.natDegree = g.natDegree := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact le_trans (natDegree_C_mul_le _ _)
        (OMA.P_mo_292725.natDegree_reverse_eq hg0_ne0).le
    · rw [coeff_C_mul, coeff_reverse, revAt_le le_rfl, Nat.sub_self, ← hu_eq,
        ← Units.val_mul, inv_mul_cancel, Units.val_one]
      exact one_ne_zero
  have hM_monic : M.Monic := by
    rw [Monic, leadingCoeff, hM_deg, coeff_C_mul, coeff_reverse, revAt_le le_rfl, Nat.sub_self,
      ← hu_eq, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hM_irr : Irreducible M := by
    have hgrev : Irreducible g.reverse :=
      (OMA.P_mo_292725.irreducible_reverse_iff hg0_ne0).mp hg_irr
    exact (irreducible_isUnit_mul (isUnit_iff.mpr ⟨_, u⁻¹.isUnit, rfl⟩)).mpr hgrev
  have hMK_irr : Irreducible (M.map (algebraMap R K)) :=
    (hM_monic.irreducible_iff_irreducible_map_fraction_map).mp hM_irr
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  let gK : K[X] := g.map (algebraMap R K)
  have hMK_eq : M.map (algebraMap R K) = C (algebraMap R K ↑u⁻¹) * gK.reverse := by
    dsimp [M, gK]
    rw [Polynomial.map_mul, Polynomial.map_C, OMA.P_mo_292725.reverse_map_eq hinj g]
  rw [hMK_eq] at hMK_irr
  have hgKrev_irr : Irreducible gK.reverse :=
    (irreducible_isUnit_mul (isUnit_iff.mpr ⟨_, u⁻¹.isUnit.map (algebraMap R K), rfl⟩)).mp hMK_irr
  have hgK0_ne0 : gK.coeff 0 ≠ 0 := by
    dsimp [gK]
    rw [coeff_map, ← hu_eq]
    exact (u.isUnit.map (algebraMap R K)).ne_zero
  have hgK_irr : Irreducible gK :=
    (OMA.P_mo_292725.irreducible_reverse_iff hgK0_ne0).mpr hgKrev_irr
  have hfK_eq : f.map (algebraMap R K) =
      (OMA.P_mo_292725.shiftEquiv K (algebraMap R K a)).symm gK := by
    have hgK_comp : gK =
        (OMA.P_mo_292725.shiftEquiv K (algebraMap R K a)) (f.map (algebraMap R K)) := by
      dsimp [OMA.P_mo_292725.shiftEquiv, gK, g]
      rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
    rw [hgK_comp, RingEquiv.symm_apply_apply]
  rw [hfK_eq]
  exact OMA.P_mo_292725.irreducible_of_ringEquiv
    (OMA.P_mo_292725.shiftEquiv K (algebraMap R K a)).symm hgK_irr
