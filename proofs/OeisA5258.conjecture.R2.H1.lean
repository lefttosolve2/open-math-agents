import OMAReductions.R_OeisA5258_conjecture_R2
import Mathlib

-- Proof of step OeisA5258.conjecture.R2.H1
-- Credit: @Oceanswave

/-!
# Proof of `OeisA5258.conjecture.R2.H1`

Let `f : ℤ[X]` satisfy `f.coeff 0 = 1`, `(p : ℤ) ∣ f.leadingCoeff`, `¬ (p : ℤ) ^ 2 ∣ f.leadingCoeff`,
and `(p : ℤ) ∣ f.coeff k` for all `k > d`. Since `f.coeff 0 = 1`, `f` is primitive; if
`f.map (Int.castRingHom ℚ)` is reducible, Gauss's lemma yields a nontrivial factorization `f = u * v`
in `ℤ[X]` with both factors of positive degree. Because `p ∥ f.leadingCoeff`, one factor `w` has
`¬ (p : ℤ) ∣ w.leadingCoeff`. Reducing modulo `p` preserves `w.natDegree` while bounding
`(f.map (Int.castRingHom (ZMod p))).natDegree ≤ d`, hence `0 < w.natDegree ≤ d`, and
`g = w.map (Int.castRingHom ℚ)` gives the desired rational divisor.
-/

open Polynomial

theorem OMA.solution : OMA.R_OeisA5258_conjecture_R2.H1 := by
  intro p d f hp hf0 hpdvd hp2ndvd hhigh hnirr
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hf_prim : f.IsPrimitive := by
    intro r hr
    obtain ⟨q, hq⟩ := hr
    have h0 : f.coeff 0 = r * q.coeff 0 := by rw [hq, coeff_C_mul]
    rw [hf0] at h0
    exact isUnit_iff_exists_inv.mpr ⟨q.coeff 0, h0.symm⟩
  have hfnirr : ¬ Irreducible f := by
    rwa [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf_prim]
  have hf_ne_zero : f ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hf0
    exact zero_ne_one hf0
  have hf_not_unit : ¬ IsUnit f := by
    intro hu
    obtain ⟨u_unit, hu_eq⟩ := hu
    have hinv_ne : (↑u_unit⁻¹ : ℤ[X]) ≠ 0 := Units.ne_zero _
    have hmul : f * (↑u_unit⁻¹ : ℤ[X]) = 1 := by rw [← hu_eq, Units.mul_inv]
    have hdeg_add : f.natDegree + (↑u_unit⁻¹ : ℤ[X]).natDegree = 0 := by
      rw [← natDegree_mul hf_ne_zero hinv_ne, hmul, natDegree_one]
    have hdeg0 : f.natDegree = 0 := by omega
    have hlc : f.leadingCoeff = 1 := by rw [leadingCoeff, hdeg0, hf0]
    rw [hlc] at hpdvd
    exact hp_int.not_isUnit (isUnit_of_dvd_one hpdvd)
  have hsplit : ∃ u v : ℤ[X], f = u * v ∧ ¬ IsUnit u ∧ ¬ IsUnit v := by
    by_contra h
    push Not at h
    exact hfnirr {
      not_isUnit := hf_not_unit
      isUnit_or_isUnit := fun u v huv => by
        by_cases hu : IsUnit u
        · exact Or.inl hu
        · exact Or.inr (h u v huv hu) }
  obtain ⟨u, v, huv, hu_nu, hv_nu⟩ := hsplit
  have hdeg_pos : ∀ w w' : ℤ[X], f = w * w' → ¬ IsUnit w → 0 < w.natDegree := by
    intro w w' hfw hw_nu
    by_contra h0
    have hdeg0 : w.natDegree = 0 := by omega
    have hwC : w = C (w.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : w.coeff 0 * w'.coeff 0 = 1 := by
      rw [← mul_coeff_zero, ← hfw, hf0]
    have hcu : IsUnit (w.coeff 0) := isUnit_iff_exists_inv.mpr ⟨w'.coeff 0, hc0⟩
    exact hw_nu (hwC ▸ isUnit_C.mpr hcu)
  have hlc_mul : f.leadingCoeff = u.leadingCoeff * v.leadingCoeff := by
    rw [huv, leadingCoeff_mul]
  have hchoice : ∃ w w' : ℤ[X], f = w * w' ∧ ¬ IsUnit w ∧ ¬ (p : ℤ) ∣ w.leadingCoeff := by
    by_cases hpu : (p : ℤ) ∣ u.leadingCoeff
    · refine ⟨v, u, by rw [huv, mul_comm], hv_nu, ?_⟩
      intro hpv
      apply hp2ndvd
      rw [hlc_mul, sq]
      exact mul_dvd_mul hpu hpv
    · exact ⟨u, v, huv, hu_nu, hpu⟩
  obtain ⟨w, w', hfw, hw_nu, hpw⟩ := hchoice
  have hw_deg_pos : 0 < w.natDegree := hdeg_pos w w' hfw hw_nu
  have : Fact p.Prime := ⟨hp⟩
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hfm : f.map φ = w.map φ * w'.map φ := by
    rw [hfw, Polynomial.map_mul]
  have hf_bar_ne : f.map φ ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : (ZMod p)[X] => q.coeff 0) h0
    rw [coeff_map, hf0, map_one, coeff_zero] at hc
    exact one_ne_zero hc
  have hw_bar_ne : w.map φ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hfm
    exact hf_bar_ne hfm
  have hw'_bar_ne : w'.map φ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hfm
    exact hf_bar_ne hfm
  have hw_bar_deg : (w.map φ).natDegree = w.natDegree := by
    rw [natDegree_map_eq_iff]
    refine Or.inl ?_
    intro h0
    change (w.leadingCoeff : ZMod p) = 0 at h0
    exact hpw ((ZMod.intCast_zmod_eq_zero_iff_dvd w.leadingCoeff p).mp h0)
  have hf_bar_deg_le : (f.map φ).natDegree ≤ d := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_map]
    change ((f.coeff k : ℤ) : ZMod p) = 0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (f.coeff k) p).mpr (hhigh k hk)
  have hw_deg_le : w.natDegree ≤ d := by
    have hadd : (f.map φ).natDegree = (w.map φ).natDegree + (w'.map φ).natDegree := by
      rw [hfm, natDegree_mul hw_bar_ne hw'_bar_ne]
    omega
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  refine ⟨w.map (Int.castRingHom ℚ), ?_, ?_, ?_⟩
  · refine ⟨w'.map (Int.castRingHom ℚ), ?_⟩
    rw [← Polynomial.map_mul, ← hfw]
  · rw [natDegree_map_eq_of_injective hinj]
    exact hw_deg_pos
  · rw [natDegree_map_eq_of_injective hinj]
    exact hw_deg_le
