import OMAStatements.S_mo_62389
import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.RationalRoot

open Polynomial OMA.S_mo_62389

namespace Mathoverflow62389

/-! ### Section 1: Simplicity of the roots of Marché's polynomial `Φ_{p,q}` -/

/-- Integral lift of `marchePoly p q`. -/
noncomputable def marchePolyZ (p q : ℕ) : ℤ[X] :=
  X ^ (2 * p) - X ^ (p + 4 * q) + X ^ (p + 2 * q) + 2 * X ^ p +
    X ^ (p - 2 * q) - X ^ (p - 4 * q) + 1

lemma map_marchePolyZ (p q : ℕ) :
    (marchePolyZ p q).map (Int.castRingHom ℂ) = marchePoly p q := by
  simp [marchePolyZ, marchePoly]

lemma four_mul_lt_of_twenty {p q : ℕ} (hq : 0 < q) (h20 : 20 * q ^ 2 < p ^ 2) :
    4 * q < p := by
  nlinarith

lemma marchePolyZ_monic {p q : ℕ} (h4q : 4 * q < p) : (marchePolyZ p q).Monic := by
  refine monic_of_natDegree_le_of_coeff_eq_one (2 * p) ?_ ?_
  · unfold marchePolyZ
    compute_degree!; omega
  · simp only [marchePolyZ, coeff_add, coeff_sub, coeff_X_pow, coeff_one, coeff_ofNat_mul]
    split_ifs <;> omega

lemma eval_marchePoly (p q : ℕ) (w : ℂ) :
    (marchePoly p q).eval w =
      w ^ (2 * p) - w ^ (p + 4 * q) + w ^ (p + 2 * q) + 2 * w ^ p +
        w ^ (p - 2 * q) - w ^ (p - 4 * q) + 1 := by
  simp [marchePoly]

lemma eval_derivative_marchePoly (p q : ℕ) (w : ℂ) :
    (Polynomial.derivative (marchePoly p q)).eval w =
      (2 * p : ℕ) * w ^ (2 * p - 1) - (p + 4 * q : ℕ) * w ^ (p + 4 * q - 1) +
        (p + 2 * q : ℕ) * w ^ (p + 2 * q - 1) + 2 * ((p : ℕ) * w ^ (p - 1)) +
        (p - 2 * q : ℕ) * w ^ (p - 2 * q - 1) -
        (p - 4 * q : ℕ) * w ^ (p - 4 * q - 1) := by
  simp [marchePoly, derivative_add, derivative_sub, derivative_X_pow, derivative_mul]

lemma root_ne_zero {p q : ℕ} (h4q : 4 * q < p) {w : ℂ} (hw : (marchePoly p q).IsRoot w) :
    w ≠ 0 := by
  rintro rfl
  have h : (marchePoly p q).eval 0 = 0 := hw
  rw [eval_marchePoly] at h
  have h1 : 2 * p ≠ 0 := by omega
  have h4 : p ≠ 0 := by omega
  have h5 : p - 2 * q ≠ 0 := by omega
  have h6 : p - 4 * q ≠ 0 := by omega
  simp [zero_pow, h1, h4, h5, h6] at h

lemma laurent_eval {p q : ℕ} (h4q : 4 * q < p) {w : ℂ} (hw0 : w ≠ 0) :
    (marchePoly p q).eval w =
      w ^ p * ((w ^ p + (w ^ p)⁻¹) + 2 + (w ^ (2 * q) + (w ^ (2 * q))⁻¹) -
        (w ^ (4 * q) + (w ^ (4 * q))⁻¹)) := by
  rw [eval_marchePoly]
  have hp4 : w ^ p * (w ^ (4 * q))⁻¹ = w ^ (p - 4 * q) := by
    rw [mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hw0), ← pow_add]
    congr 1; omega
  have hp2 : w ^ p * (w ^ (2 * q))⁻¹ = w ^ (p - 2 * q) := by
    rw [mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hw0), ← pow_add]
    congr 1; omega
  have hpp : w ^ p * (w ^ p)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hw0)
  have h2p : w ^ p * w ^ p = w ^ (2 * p) := by rw [← pow_add]; congr 1; omega
  have ha2 : w ^ p * w ^ (2 * q) = w ^ (p + 2 * q) := (pow_add w p (2 * q)).symm
  have ha4 : w ^ p * w ^ (4 * q) = w ^ (p + 4 * q) := (pow_add w p (4 * q)).symm
  linear_combination -h2p + ha4 - ha2 - hp2 + hp4 - hpp

lemma laurent_deriv {p q : ℕ} (h4q : 4 * q < p) {w : ℂ} (hw0 : w ≠ 0) :
    w * (Polynomial.derivative (marchePoly p q)).eval w -
        (p : ℂ) * (marchePoly p q).eval w =
      w ^ p * ((p : ℂ) * (w ^ p - (w ^ p)⁻¹) +
        2 * (q : ℂ) * (w ^ (2 * q) - (w ^ (2 * q))⁻¹) -
        4 * (q : ℂ) * (w ^ (4 * q) - (w ^ (4 * q))⁻¹)) := by
  have hmul : ∀ n : ℕ, 0 < n → w * ((n : ℂ) * w ^ (n - 1)) = (n : ℂ) * w ^ n :=
    fun n hn => by
      rw [← mul_assoc, mul_comm w (n : ℂ), mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]
  have he : w * (Polynomial.derivative (marchePoly p q)).eval w =
      (2 * p : ℕ) * w ^ (2 * p) - (p + 4 * q : ℕ) * w ^ (p + 4 * q) +
        (p + 2 * q : ℕ) * w ^ (p + 2 * q) + 2 * ((p : ℕ) * w ^ p) +
        (p - 2 * q : ℕ) * w ^ (p - 2 * q) - (p - 4 * q : ℕ) * w ^ (p - 4 * q) := by
    rw [eval_derivative_marchePoly]
    have h1 := hmul (2 * p) (by omega)
    have h2 := hmul (p + 4 * q) (by omega)
    have h3 := hmul (p + 2 * q) (by omega)
    have h4 := hmul p (by omega)
    have h5 := hmul (p - 2 * q) (by omega)
    have h6 := hmul (p - 4 * q) (by omega)
    linear_combination h1 - h2 + h3 + 2 * h4 + h5 - h6
  rw [he, eval_marchePoly]
  have hc1 : ((p - 2 * q : ℕ) : ℂ) = (p : ℂ) - 2 * (q : ℂ) := by
    have hle : 2 * q ≤ p := by omega
    rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
  have hc2 : ((p - 4 * q : ℕ) : ℂ) = (p : ℂ) - 4 * (q : ℂ) := by
    have hle : 4 * q ≤ p := by omega
    rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
  rw [hc1, hc2]
  push_cast
  have hp4 : w ^ p * (w ^ (4 * q))⁻¹ = w ^ (p - 4 * q) := by
    rw [mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hw0), ← pow_add]; congr 1; omega
  have hp2 : w ^ p * (w ^ (2 * q))⁻¹ = w ^ (p - 2 * q) := by
    rw [mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hw0), ← pow_add]; congr 1; omega
  have hpp : w ^ p * (w ^ p)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hw0)
  have h2p : w ^ p * w ^ p = w ^ (2 * p) := by rw [← pow_add]; congr 1; omega
  have ha2 : w ^ p * w ^ (2 * q) = w ^ (p + 2 * q) := (pow_add w p (2 * q)).symm
  have ha4 : w ^ p * w ^ (4 * q) = w ^ (p + 4 * q) := (pow_add w p (4 * q)).symm
  linear_combination -(p : ℂ) * h2p + 4 * (q : ℂ) * ha4 - 2 * (q : ℂ) * ha2 +
    2 * (q : ℂ) * hp2 - 4 * (q : ℂ) * hp4 + (p : ℂ) * hpp

lemma root_inv {p q : ℕ} (h4q : 4 * q < p) {w : ℂ} (hw : (marchePoly p q).IsRoot w) :
    (marchePoly p q).IsRoot w⁻¹ := by
  have hw0 := root_ne_zero h4q hw
  change (marchePoly p q).eval w⁻¹ = 0
  rw [laurent_eval h4q (inv_ne_zero hw0)]
  have h0 : (marchePoly p q).eval w = 0 := hw
  rw [laurent_eval h4q hw0, mul_eq_zero] at h0
  have hsum := h0.resolve_left (pow_ne_zero _ hw0)
  refine mul_eq_zero_of_right _ ?_
  have hip : ∀ n : ℕ, (w⁻¹) ^ n = (w ^ n)⁻¹ := fun n => inv_pow w n
  rw [hip, hip, hip, inv_inv, inv_inv, inv_inv]
  linear_combination hsum

lemma root_isIntegral {p q : ℕ} (h4q : 4 * q < p) {w : ℂ} (hw : (marchePoly p q).IsRoot w) :
    IsIntegral ℤ w := by
  refine ⟨marchePolyZ p q, marchePolyZ_monic h4q, ?_⟩
  rw [eval₂_eq_eval_map, algebraMap_int_eq, map_marchePolyZ]
  exact hw

lemma root_d_eq {p q : ℕ} (h4q : 4 * q < p) {w : ℂ} (hw : (marchePoly p q).IsRoot w) :
    let u := w ^ (2 * q)
    let v := w ^ p
    let c := (u + u⁻¹) / 2
    (v + v⁻¹) / 2 = 2 * c ^ 2 - c - 2 := by
  have hw0 := root_ne_zero h4q hw
  have h0 : (marchePoly p q).eval w = 0 := hw
  rw [laurent_eval h4q hw0, mul_eq_zero] at h0
  have hsum := h0.resolve_left (pow_ne_zero _ hw0)
  have huu : w ^ (2 * q) * (w ^ (2 * q))⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hw0)
  have hu4 : w ^ (4 * q) = (w ^ (2 * q)) ^ 2 := by rw [← pow_mul]; congr 1; omega
  have hsq : (w ^ (2 * q) + (w ^ (2 * q))⁻¹) ^ 2 = w ^ (4 * q) + (w ^ (4 * q))⁻¹ + 2 := by
    calc (w ^ (2 * q) + (w ^ (2 * q))⁻¹) ^ 2
        = (w ^ (2 * q)) ^ 2 + ((w ^ (2 * q))⁻¹) ^ 2 + 2 * (w ^ (2 * q) * (w ^ (2 * q))⁻¹) := by
          ring
      _ = w ^ (4 * q) + (w ^ (4 * q))⁻¹ + 2 := by rw [inv_pow, ← hu4, huu, mul_one]
  dsimp only
  linear_combination hsum / 2 - hsq / 2

lemma double_root_quad {p q : ℕ} (h4q : 4 * q < p) {w : ℂ}
    (hw : (marchePoly p q).IsRoot w)
    (hdw : (Polynomial.derivative (marchePoly p q)).IsRoot w) :
    let c := (w ^ (2 * q) + (w ^ (2 * q))⁻¹) / 2
    (c ^ 2 - 1) * ((p : ℂ) ^ 2 * (2 * c + 1) * (2 * c - 3) -
      4 * (q : ℂ) ^ 2 * (4 * c - 1) ^ 2) = 0 := by
  have hw0 := root_ne_zero h4q hw
  have hd := root_d_eq h4q hw
  have hld := laurent_deriv h4q hw0
  change (marchePoly p q).eval w = 0 at hw
  change (Polynomial.derivative (marchePoly p q)).eval w = 0 at hdw
  rw [hw, hdw, mul_zero, mul_zero, sub_zero] at hld
  have hder := (mul_eq_zero.mp hld.symm).resolve_left (pow_ne_zero _ hw0)
  set u := w ^ (2 * q)
  set v := w ^ p
  have huu : u * u⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hw0)
  have hvv : v * v⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hw0)
  have hu4 : w ^ (4 * q) = u ^ 2 := by simp only [u, ← pow_mul]; congr 1; omega
  have hu4i : (w ^ (4 * q))⁻¹ = (u⁻¹) ^ 2 := by rw [hu4, inv_pow]
  rw [hu4i, hu4] at hder
  set c := (u + u⁻¹) / 2
  set d := (v + v⁻¹) / 2
  change d = 2 * c ^ 2 - c - 2 at hd
  have hder' : (p : ℂ) * (v - v⁻¹) = 2 * (q : ℂ) * (4 * c - 1) * (u - u⁻¹) := by
    linear_combination hder
  have hvs : (v - v⁻¹) ^ 2 = 4 * (d ^ 2 - 1) := by
    simp only [d]; linear_combination -4 * hvv
  have hus : (u - u⁻¹) ^ 2 = 4 * (c ^ 2 - 1) := by
    simp only [c]; linear_combination -4 * huu
  have hsq : (p : ℂ) ^ 2 * (d ^ 2 - 1) = 4 * (q : ℂ) ^ 2 * (4 * c - 1) ^ 2 * (c ^ 2 - 1) := by
    have := congrArg (fun x : ℂ => x ^ 2) hder'
    linear_combination (this - (p : ℂ) ^ 2 * hvs +
      4 * (q : ℂ) ^ 2 * (4 * c - 1) ^ 2 * hus) / 4
  have hfac : d ^ 2 - 1 = (c ^ 2 - 1) * (2 * c + 1) * (2 * c - 3) := by
    rw [hd]; ring
  rw [hfac] at hsq
  dsimp only
  linear_combination hsq

lemma pos_real_of_add_inv {u : ℂ} (hu0 : u ≠ 0) {r : ℝ} (hr : 1 < r)
    (h : (u + u⁻¹) / 2 = (r : ℂ)) :
    ∃ x : ℝ, 0 < x ∧ x ≠ 1 ∧ u = (x : ℂ) := by
  let s : ℝ := Real.sqrt (r ^ 2 - 1)
  have hspos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hsq : s ^ 2 = r ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hquad : (u - ((r + s : ℝ) : ℂ)) * (u - ((r - s : ℝ) : ℂ)) = 0 := by
    have huu : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0
    have hsqC : (s : ℂ) ^ 2 = (r : ℂ) ^ 2 - 1 := by exact_mod_cast hsq
    push_cast
    linear_combination 2 * u * h - huu - hsqC
  rcases mul_eq_zero.mp hquad with h1 | h2
  · exact ⟨r + s, by linarith, by linarith, sub_eq_zero.mp h1⟩
  · have hprod : (r + s) * (r - s) = 1 := by nlinarith
    exact ⟨r - s, by nlinarith, ne_of_lt (by nlinarith), sub_eq_zero.mp h2⟩

/-- No complex root `w` of `Φ_{p,q}` can have `(w^{2q} + w^{-2q}) / 2` real and `> 3 / 2`. -/
lemma no_root_c_gt_three_halves {p q : ℕ} (hq : 0 < q) (h4q : 4 * q < p) {w : ℂ}
    (hw : (marchePoly p q).IsRoot w) {r : ℝ} (hr : 3 / 2 < r)
    (hc : (w ^ (2 * q) + (w ^ (2 * q))⁻¹) / 2 = (r : ℂ)) : False := by
  have hw0 := root_ne_zero h4q hw
  obtain ⟨x, hx0, hx1, hux⟩ := pos_real_of_add_inv (pow_ne_zero _ hw0) (by linarith) hc
  have hnw_ne : ‖w‖ ≠ 1 := fun h1 => by
    have : ‖w ^ (2 * q)‖ = 1 := by rw [norm_pow, h1, one_pow]
    rw [hux, Complex.norm_real, Real.norm_of_nonneg hx0.le] at this
    exact hx1 this
  obtain ⟨γ, hγr, hγn, hγc⟩ :
      ∃ γ : ℂ, (marchePoly p q).IsRoot γ ∧ 1 < ‖γ‖ ∧
        (γ ^ (2 * q) + (γ ^ (2 * q))⁻¹) / 2 = (r : ℂ) := by
    rcases lt_or_gt_of_ne hnw_ne with hlt | hgt
    · refine ⟨w⁻¹, root_inv h4q hw, ?_, ?_⟩
      · rw [norm_inv]; exact one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr hw0, hlt⟩
      · simp only [inv_pow, inv_inv]; rw [add_comm]; exact hc
    · exact ⟨w, hw, hgt, hc⟩
  have hγ0 := root_ne_zero h4q hγr
  obtain ⟨u, hu0, _, hu_eq⟩ := pos_real_of_add_inv (pow_ne_zero _ hγ0) (by linarith) hγc
  have hu_norm : u = ‖γ‖ ^ (2 * q) := by
    have := congrArg norm hu_eq
    rwa [norm_pow, Complex.norm_real, Real.norm_of_nonneg hu0.le, eq_comm] at this
  have hu1 : 1 < u := by rw [hu_norm]; exact one_lt_pow₀ hγn (by omega)
  let d : ℝ := 2 * r ^ 2 - r - 2
  have hd1 : 1 < d := by simp only [d]; nlinarith
  have hdc : (γ ^ p + (γ ^ p)⁻¹) / 2 = (d : ℂ) := by
    have := root_d_eq h4q hγr
    dsimp only at this
    rw [this, hγc]
    simp [d]
  obtain ⟨v, hv0, _, hv_eq⟩ := pos_real_of_add_inv (pow_ne_zero _ hγ0) hd1 hdc
  have hv_norm : v = ‖γ‖ ^ p := by
    have := congrArg norm hv_eq
    rwa [norm_pow, Complex.norm_real, Real.norm_of_nonneg hv0.le, eq_comm] at this
  have hv1 : 1 < v := by rw [hv_norm]; exact one_lt_pow₀ hγn (by omega)
  have hur : (u + u⁻¹) / 2 = r :=
    Complex.ofReal_injective (by push_cast; rw [← hu_eq]; exact hγc)
  have hvd : (v + v⁻¹) / 2 = d :=
    Complex.ofReal_injective (by push_cast; rw [← hv_eq]; exact hdc)
  have hcmp : v + v⁻¹ < u ^ 2 + (u ^ 2)⁻¹ := by
    have h1 : v + v⁻¹ = 4 * r ^ 2 - 2 * r - 4 := by simp only [d] at hvd; linarith
    have h2 : u ^ 2 + (u ^ 2)⁻¹ = 4 * r ^ 2 - 2 := by
      have huu : u * u⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hu0)
      have hip : (u ^ 2)⁻¹ = (u⁻¹) ^ 2 := (inv_pow u 2).symm
      rw [hip]
      linear_combination (2 * hur) * (u + u⁻¹ + 2 * r) - 2 * huu
    linarith
  have hv_lt_u2 : v < u ^ 2 := by
    have hu2_gt : 1 < u ^ 2 := by nlinarith
    have hpos : 0 < u ^ 2 * v := by positivity
    have hdiff : 0 < (u ^ 2 - v) * (u ^ 2 * v - 1) := by
      have : (u ^ 2 - v) * (u ^ 2 * v - 1) =
          u ^ 2 * v * ((u ^ 2 + (u ^ 2)⁻¹) - (v + v⁻¹)) := by
        field_simp; ring
      rw [this]; exact mul_pos hpos (sub_pos.mpr hcmp)
    have hfac : 0 < u ^ 2 * v - 1 := by nlinarith
    nlinarith
  have hpow_lt : ‖γ‖ ^ p < ‖γ‖ ^ (4 * q) := by
    calc ‖γ‖ ^ p = v := hv_norm.symm
      _ < u ^ 2 := hv_lt_u2
      _ = ‖γ‖ ^ (4 * q) := by rw [hu_norm, ← pow_mul]; congr 1; omega
  linarith [pow_lt_pow_right₀ hγn h4q]

lemma monic_deg2_irred_of_no_root {Q : ℚ[X]} (hM : Q.Monic) (hd : Q.natDegree = 2)
    (hnr : ∀ x : ℚ, Q.eval x ≠ 0) : Irreducible Q := by
  refine ⟨fun hu => by have := natDegree_eq_zero_of_isUnit hu; omega, fun f g hfg => ?_⟩
  by_cases hfu : IsUnit f
  · exact Or.inl hfu
  · by_cases hgu : IsUnit g
    · exact Or.inr hgu
    · have hf0 : f ≠ 0 := by rintro rfl; simp at hfg; exact hM.ne_zero hfg
      have hg0 : g ≠ 0 := by rintro rfl; simp at hfg; exact hM.ne_zero hfg
      have hfp : 0 < f.natDegree :=
        Nat.pos_of_ne_zero fun h0 => hfu (Polynomial.isUnit_iff.mpr
          ⟨f.coeff 0, by rw [eq_C_of_natDegree_eq_zero h0] at hf0; simpa using hf0,
            (eq_C_of_natDegree_eq_zero h0).symm⟩)
      have hgp : 0 < g.natDegree :=
        Nat.pos_of_ne_zero fun h0 => hgu (Polynomial.isUnit_iff.mpr
          ⟨g.coeff 0, by rw [eq_C_of_natDegree_eq_zero h0] at hg0; simpa using hg0,
            (eq_C_of_natDegree_eq_zero h0).symm⟩)
      have hsum : f.natDegree + g.natDegree = 2 := by
        rw [← natDegree_mul hf0 hg0, ← hfg, hd]
      have hf1 : f.natDegree = 1 := by omega
      have hlc : f.coeff 1 ≠ 0 := by rw [← hf1]; exact leadingCoeff_ne_zero.mpr hf0
      let x : ℚ := -f.coeff 0 / f.coeff 1
      have hfx : f.eval x = 0 := by
        rw [Polynomial.eq_X_add_C_of_natDegree_le_one hf1.le]
        simp only [eval_add, eval_mul, eval_X, eval_C, x]
        field_simp; ring
      exact (hnr x (by rw [hfg, eval_mul, hfx, zero_mul])).elim

/-- Helper transporting a quadratic root `c₁ ↦ c₂` to an embedding of `ℚ(z)` into `ℂ`. -/
lemma galois_swap_aux (Q : ℚ[X]) [Fact (Irreducible Q)] {c₁ c₂ z : ℂ}
    (hz_alg : IsIntegral ℤ z) {q : ℕ}
    (hc₁ : (z ^ (2 * q) + (z ^ (2 * q))⁻¹) / 2 = c₁)
    (hQ₁ : Polynomial.aeval c₁ Q = 0) (hQ₂ : Polynomial.aeval c₂ Q = 0) :
    ∃ (L : IntermediateField ℚ ℂ) (hzL : z ∈ L) (σ : L →+* ℂ),
      ((σ ⟨z, hzL⟩) ^ (2 * q) + ((σ ⟨z, hzL⟩) ^ (2 * q))⁻¹) / 2 = c₂ := by
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({z} : Set ℂ)
  have hzL : z ∈ L := IntermediateField.mem_adjoin_simple_self ℚ z
  let zL : L := ⟨z, hzL⟩
  let c₁L : L := (zL ^ (2 * q) + (zL ^ (2 * q))⁻¹) / 2
  have hc₁L_val : (c₁L : ℂ) = c₁ := by simp only [c₁L, zL, ← hc₁]; rfl
  have hQ₁L : Polynomial.eval₂ (algebraMap ℚ L) c₁L Q = 0 := by
    apply Subtype.ext
    have hmap := Polynomial.hom_eval₂ Q (algebraMap ℚ L) L.val.toRingHom c₁L
    change L.val.toRingHom (Polynomial.eval₂ (algebraMap ℚ L) c₁L Q) = 0
    have hcomp : L.val.toRingHom.comp (algebraMap ℚ L) = algebraMap ℚ ℂ := by ext r; rfl
    have hval : L.val.toRingHom c₁L = c₁ := hc₁L_val
    rw [hmap, hcomp, hval]; exact hQ₁
  have hQ₂' : Polynomial.eval₂ (algebraMap ℚ ℂ) c₂ Q = 0 := hQ₂
  let i₁ : AdjoinRoot Q →+* L := AdjoinRoot.lift (algebraMap ℚ L) c₁L hQ₁L
  let i₂ : AdjoinRoot Q →+* ℂ := AdjoinRoot.lift (algebraMap ℚ ℂ) c₂ hQ₂'
  let algL : Algebra (AdjoinRoot Q) L := RingHom.toAlgebra i₁
  let algC : Algebra (AdjoinRoot Q) ℂ := RingHom.toAlgebra i₂
  have hz_intQ : IsIntegral ℚ z := by
    obtain ⟨P, hPM, hPz⟩ := hz_alg
    refine ⟨P.map (Int.castRingHom ℚ), hPM.map _, ?_⟩
    rw [eval₂_map]
    have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by
      ext n; simp
    rwa [hcomp]
  have _hfin : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hz_intQ
  have halgQL : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.of_finite ℚ L
  have halgKL : @Algebra.IsAlgebraic (AdjoinRoot Q) L _ _ algL :=
    @Algebra.IsAlgebraic.mk (AdjoinRoot Q) L _ _ algL fun x => by
      obtain ⟨P, hP0, hPx⟩ := halgQL.isAlgebraic x
      refine ⟨P.map (algebraMap ℚ (AdjoinRoot Q)), Polynomial.map_ne_zero hP0, ?_⟩
      change Polynomial.eval₂ i₁ x (P.map (algebraMap ℚ (AdjoinRoot Q))) = 0
      rw [eval₂_map]
      have hcomp : i₁.comp (algebraMap ℚ (AdjoinRoot Q)) = algebraMap ℚ L := by
        ext r; simp [i₁]
      rw [hcomp]; exact hPx
  have htf : ∀ {F : Type} [Field F] (f : AdjoinRoot Q →+* F),
      @Module.IsTorsionFree (AdjoinRoot Q) F _ _ (RingHom.toAlgebra f).toModule :=
    fun {F} _ f => by
      let _ : Algebra (AdjoinRoot Q) F := RingHom.toAlgebra f
      have _ : FaithfulSMul (AdjoinRoot Q) F :=
        (faithfulSMul_iff_algebraMap_injective (AdjoinRoot Q) F).mpr f.injective
      infer_instance
  have htfL := htf i₁
  have htfC := htf i₂
  let σ : @AlgHom (AdjoinRoot Q) L ℂ _ _ _ algL algC :=
    @IsAlgClosed.lift ℂ _ _ (AdjoinRoot Q) _ _ L _ _ algL algC htfL htfC halgKL
  refine ⟨L, hzL, σ.toRingHom, ?_⟩
  have hσc : σ c₁L = c₂ := by
    have h1 : i₁ (AdjoinRoot.root Q) = c₁L := AdjoinRoot.lift_root hQ₁L
    have h2 : i₂ (AdjoinRoot.root Q) = c₂ := AdjoinRoot.lift_root hQ₂'
    rw [← h1]
    exact (σ.commutes (AdjoinRoot.root Q)).trans h2
  have hmap_c : σ c₁L = ((σ zL) ^ (2 * q) + ((σ zL) ^ (2 * q))⁻¹) / 2 := by
    simp only [c₁L, map_div₀, map_add, map_inv₀, map_pow, map_ofNat]
  exact hmap_c.symm.trans hσc

lemma case_c_eq_one {p q : ℕ} (hpq : Nat.Coprime p q) {z : ℂ} (hz0 : z ≠ 0)
    (hc : (z ^ (2 * q) + (z ^ (2 * q))⁻¹) / 2 = 1)
    (hd : (z ^ p + (z ^ p)⁻¹) / 2 = -1) : Odd p ∧ z = -1 := by
  have hu1 : z ^ (2 * q) = 1 := by
    have huu : z ^ (2 * q) * (z ^ (2 * q))⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hz0)
    have hsq : (z ^ (2 * q) - 1) ^ 2 = 0 := by linear_combination 2 * z ^ (2 * q) * hc - huu
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hvm1 : z ^ p = -1 := by
    have hvv : z ^ p * (z ^ p)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hz0)
    have hsq : (z ^ p + 1) ^ 2 = 0 := by linear_combination 2 * z ^ p * hd - hvv
    exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hsq)
  have hp_odd : Odd p := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨k, rfl⟩
    have hk : (z ^ 2) ^ k = -1 := by rw [← pow_mul]; convert hvm1 using 2; ring
    have hq' : (z ^ 2) ^ q = 1 := by rw [← pow_mul]; exact hu1
    have hq_odd : Odd q := by
      rw [← Nat.not_even_iff_odd]
      rintro ⟨m, rfl⟩
      have h2 : 2 ∣ Nat.gcd (k + k) (m + m) := Nat.dvd_gcd ⟨k, by ring⟩ ⟨m, by ring⟩
      rw [hpq.gcd_eq_one] at h2; omega
    have hkq : Nat.Coprime k q :=
      Nat.Coprime.coprime_mul_left (by rwa [← two_mul] at hpq)
    obtain ⟨a, b, hab⟩ := hkq.isCoprime
    have hw : z ^ 2 = (-1 : ℂ) ^ a := by
      have h20 : z ^ 2 ≠ 0 := pow_ne_zero _ hz0
      calc z ^ 2 = (z ^ 2) ^ (1 : ℤ) := (zpow_one _).symm
        _ = (z ^ 2) ^ (a * k + b * q) := by rw [hab]
        _ = ((z ^ 2) ^ (k : ℤ)) ^ a * ((z ^ 2) ^ (q : ℤ)) ^ b := by
            rw [zpow_add₀ h20, mul_comm a, mul_comm b, zpow_mul, zpow_mul]
        _ = (-1) ^ a := by simp [hk, hq']
    have hpm : ∀ n : ℤ, (-1 : ℂ) ^ (2 * n) = 1 := fun n => by rw [zpow_mul]; norm_num
    rcases Int.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hw1 : z ^ 2 = 1 := by rw [hw, ← two_mul, hpm]
      rw [hw1, one_pow] at hk; norm_num at hk
    · have hwm1 : z ^ 2 = -1 := by rw [hw, zpow_add₀ (by norm_num), hpm]; norm_num
      rw [hwm1, hq_odd.neg_one_pow] at hq'; norm_num at hq'
  have hp2 : Nat.Coprime p 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 =>
      (Nat.not_even_iff_odd.mpr hp_odd) (even_iff_two_dvd.mpr h2)).symm
  obtain ⟨a, b, hab⟩ := (hp2.mul_right hpq).isCoprime
  have hab' : a * (p : ℤ) + b * ((2 * q : ℕ) : ℤ) = 1 := by push_cast; exact hab
  have hz_pm : z = (-1 : ℂ) ^ a := by
    calc z = z ^ (1 : ℤ) := (zpow_one _).symm
      _ = z ^ (a * (p : ℤ) + b * ((2 * q : ℕ) : ℤ)) := by rw [hab']
      _ = (z ^ p) ^ a * (z ^ (2 * q)) ^ b := by
          rw [zpow_add₀ hz0, mul_comm a, mul_comm b, zpow_mul, zpow_mul, zpow_natCast,
            zpow_natCast]
      _ = (-1) ^ a := by rw [hvm1, hu1, one_zpow, mul_one]
  have hpm : ∀ n : ℤ, (-1 : ℂ) ^ (2 * n) = 1 := fun n => by rw [zpow_mul]; norm_num
  refine ⟨hp_odd, ?_⟩
  rcases Int.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hz1 : z = 1 := by rw [hz_pm, ← two_mul, hpm]
    rw [hz1, one_pow] at hvm1; norm_num at hvm1
  · rw [hz_pm, zpow_add₀ (by norm_num), hpm]; norm_num

lemma case_c_eq_neg_one {p q : ℕ} (hpq : Nat.Coprime p q) {z : ℂ} (hz0 : z ≠ 0)
    (hc : (z ^ (2 * q) + (z ^ (2 * q))⁻¹) / 2 = -1)
    (hd : (z ^ p + (z ^ p)⁻¹) / 2 = 1) :
    4 ∣ p ∧ (z = Complex.I ∨ z = -Complex.I) := by
  have hum1 : z ^ (2 * q) = -1 := by
    have huu : z ^ (2 * q) * (z ^ (2 * q))⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hz0)
    have hsq : (z ^ (2 * q) + 1) ^ 2 = 0 := by linear_combination 2 * z ^ (2 * q) * hc - huu
    exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hsq)
  have hv1 : z ^ p = 1 := by
    have hvv : z ^ p * (z ^ p)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hz0)
    have hsq : (z ^ p - 1) ^ 2 = 0 := by linear_combination 2 * z ^ p * hd - hvv
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hu4 : z ^ (4 * q) = 1 := by
    have : 4 * q = 2 * q + 2 * q := by omega
    rw [this, pow_add, hum1]; norm_num
  let g : ℕ := Nat.gcd p (4 * q)
  have hzg : z ^ g = 1 := by
    have hbez : (g : ℤ) =
        (p : ℤ) * Nat.gcdA p (4 * q) + ((4 * q : ℕ) : ℤ) * Nat.gcdB p (4 * q) :=
      Nat.gcd_eq_gcd_ab p (4 * q)
    rw [← zpow_natCast, hbez, zpow_add₀ hz0, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast,
      hv1, hu4, one_zpow, one_zpow, mul_one]
  have hgp : g ∣ p := Nat.gcd_dvd_left p (4 * q)
  have hg4 : g ∣ 4 :=
    (hpq.coprime_dvd_left hgp).dvd_of_dvd_mul_right (Nat.gcd_dvd_right p (4 * q))
  have hgle : g ≤ 4 := Nat.le_of_dvd (by omega) hg4
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hg4 (by omega)
  have hg_eq : g = 4 := by
    interval_cases g
    · simp only [pow_one] at hzg; rw [hzg, one_pow] at hum1; norm_num at hum1
    · have : z ^ (2 * q) = 1 := by rw [pow_mul, hzg, one_pow]
      rw [this] at hum1; norm_num at hum1
    · exfalso; omega
    · rfl
  rw [hg_eq] at hgp hzg
  have hz2_ne : z ^ 2 ≠ 1 := fun h => by
    have : z ^ (2 * q) = 1 := by rw [pow_mul, h, one_pow]
    rw [this] at hum1; norm_num at hum1
  have hz2 : z ^ 2 = -1 := by
    have : (z ^ 2 - 1) * (z ^ 2 + 1) = 0 := by linear_combination hzg
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hz2_ne))
  have hfac : (z - Complex.I) * (z + Complex.I) = 0 := by
    linear_combination hz2 - Complex.I_sq
  refine ⟨hgp, ?_⟩
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h2)

/-- Full proof of Marché's polynomial simple-root conjecture over all of `ℂ`. -/
theorem marchePoly_simple_roots (p q : ℕ) (hpq : Nat.Coprime p q) (hq : 0 < q)
    (h20 : 20 * q ^ 2 < p ^ 2) (z : ℂ) (hz : (marchePoly p q).IsRoot z)
    (hdz : (Polynomial.derivative (marchePoly p q)).IsRoot z) :
    (Odd p ∧ z = -1) ∨ (4 ∣ p ∧ (z = Complex.I ∨ z = -Complex.I)) := by
  have h4q : 4 * q < p := four_mul_lt_of_twenty hq h20
  have hz0 : z ≠ 0 := root_ne_zero h4q hz
  have hd := root_d_eq h4q hz
  have hquad := double_root_quad h4q hz hdz
  set c : ℂ := (z ^ (2 * q) + (z ^ (2 * q))⁻¹) / 2
  dsimp only at hd hquad
  rcases mul_eq_zero.mp hquad with hc1 | hqc
  · have : (c - 1) * (c + 1) = 0 := by linear_combination hc1
    rcases mul_eq_zero.mp this with hpos | hneg
    · have hc' : c = 1 := sub_eq_zero.mp hpos
      have hd' : (z ^ p + (z ^ p)⁻¹) / 2 = -1 := by
        change _ = 2 * c ^ 2 - c - 2 at hd; rw [hc'] at hd; norm_num at hd; exact hd
      exact Or.inl (case_c_eq_one hpq hz0 hc' hd')
    · have hc' : c = -1 := eq_neg_of_add_eq_zero_left hneg
      have hd' : (z ^ p + (z ^ p)⁻¹) / 2 = 1 := by
        change _ = 2 * c ^ 2 - c - 2 at hd; rw [hc'] at hd; norm_num at hd; exact hd
      exact Or.inr (case_c_eq_neg_one hpq hz0 hc' hd')
  · exfalso
    have h20R : 20 * (q : ℝ) ^ 2 < (p : ℝ) ^ 2 := by exact_mod_cast h20
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    let A : ℚ := 4 * ((p : ℚ) ^ 2 - 16 * (q : ℚ) ^ 2)
    let B : ℚ := -4 * ((p : ℚ) ^ 2 - 8 * (q : ℚ) ^ 2)
    let E : ℚ := -(3 * (p : ℚ) ^ 2 + 4 * (q : ℚ) ^ 2)
    have hAR : (0 : ℝ) < (A : ℝ) := by simp only [A]; push_cast; nlinarith
    have hA0 : A ≠ 0 := fun h => by simp [h] at hAR
    let fR : ℝ → ℝ := fun x => (A : ℝ) * x ^ 2 + (B : ℝ) * x + (E : ℝ)
    have hf_eq : ∀ x : ℝ, fR x =
        (p : ℝ) ^ 2 * (2 * x + 1) * (2 * x - 3) - 4 * (q : ℝ) ^ 2 * (4 * x - 1) ^ 2 := by
      intro x; simp only [fR, A, B, E]; push_cast; ring
    have hfm1 : 0 < fR (-1) := by rw [hf_eq]; nlinarith
    have hfmh : fR (-1 / 2) < 0 := by rw [hf_eq]; nlinarith
    have hf32 : fR (3 / 2) < 0 := by rw [hf_eq]; nlinarith
    let disc : ℝ := (B : ℝ) ^ 2 - 4 * (A : ℝ) * (E : ℝ)
    have hdisc : 0 < disc := by
      have : 4 * (A : ℝ) * fR (-1 / 2) =
          (2 * (A : ℝ) * (-1 / 2) + (B : ℝ)) ^ 2 - disc := by
        simp only [fR, disc]; ring
      nlinarith [sq_nonneg (2 * (A : ℝ) * (-1 / 2) + (B : ℝ))]
    let sq : ℝ := Real.sqrt disc
    have hsq_pos : 0 < sq := Real.sqrt_pos.mpr hdisc
    have hsq2 : sq ^ 2 = disc := Real.sq_sqrt hdisc.le
    let r₁ : ℝ := (-(B : ℝ) - sq) / (2 * (A : ℝ))
    let r₂ : ℝ := (-(B : ℝ) + sq) / (2 * (A : ℝ))
    have hf_fac : ∀ x : ℝ, fR x = (A : ℝ) * (x - r₁) * (x - r₂) := fun x => by
      have hAne : (A : ℝ) ≠ 0 := ne_of_gt hAR
      have hmul_rr : (2 * (A : ℝ) * x + (B : ℝ) + sq) * (2 * (A : ℝ) * x + (B : ℝ) - sq) =
          4 * (A : ℝ) * fR x := by
        calc (2 * (A : ℝ) * x + (B : ℝ) + sq) * (2 * (A : ℝ) * x + (B : ℝ) - sq)
            = (2 * (A : ℝ) * x + (B : ℝ)) ^ 2 - sq ^ 2 := by ring
          _ = 4 * (A : ℝ) * fR x := by rw [hsq2]; simp only [fR, disc]; ring
      simp only [r₁, r₂]; field_simp
      linear_combination -hmul_rr
    have hr1_lt_r2 : r₁ < r₂ :=
      div_lt_div_of_pos_right (by linarith) (by linarith)
    have hr1_lt : r₁ < -1 / 2 := by
      by_contra h; push Not at h
      have h2 : -1 / 2 < r₂ := lt_of_le_of_lt h hr1_lt_r2
      have hle : (A : ℝ) * (-1 / 2 - r₁) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hAR.le (by linarith)
      have : 0 ≤ fR (-1 / 2) := by rw [hf_fac]; nlinarith
      linarith
    have hr2_gt : 3 / 2 < r₂ := by
      by_contra h; push Not at h
      have h1 : r₁ < 3 / 2 := lt_of_lt_of_le hr1_lt_r2 h
      have hpos : 0 < (A : ℝ) * (3 / 2 - r₁) := mul_pos hAR (by linarith)
      have : 0 ≤ fR (3 / 2) := by rw [hf_fac]; nlinarith
      linarith
    have hr1_gt : -1 < r₁ := by
      by_contra h; push Not at h
      have : fR (-1) ≤ 0 := by
        rw [hf_fac]
        have : 0 ≤ (A : ℝ) * (-1 - r₁) := mul_nonneg hAR.le (by linarith)
        nlinarith
      linarith
    let Q : ℚ[X] := X ^ 2 + C (B / A) * X + C (E / A)
    have hQM : Q.Monic := by
      refine monic_of_natDegree_le_of_coeff_eq_one 2 ?_ ?_
      · unfold Q; compute_degree!
      · simp [Q]
    have hQd : Q.natDegree = 2 := by unfold Q; compute_degree!
    have hAne : (A : ℝ) ≠ 0 := ne_of_gt hAR
    have hv1 : r₁ + r₂ = -(B : ℝ) / (A : ℝ) := by simp only [r₁, r₂]; field_simp; ring
    have hv2 : r₁ * r₂ = (E : ℝ) / (A : ℝ) := by
      simp only [r₁, r₂]; field_simp; linear_combination -hsq2
    have hQfac : ∀ w : ℂ, Polynomial.aeval w Q = (w - (r₁ : ℂ)) * (w - (r₂ : ℂ)) := fun w => by
      simp only [Q, map_add, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast]
      have hBA : ((B / A : ℚ) : ℂ) = -((r₁ : ℂ) + (r₂ : ℂ)) := by
        have : ((B / A : ℚ) : ℝ) = -(r₁ + r₂) := by rw [hv1]; push_cast; ring
        exact_mod_cast this
      have hEA : ((E / A : ℚ) : ℂ) = (r₁ : ℂ) * (r₂ : ℂ) := by
        have : ((E / A : ℚ) : ℝ) = r₁ * r₂ := by rw [hv2]; push_cast; ring
        exact_mod_cast this
      rw [hBA, hEA]; ring
    have hQc : Polynomial.aeval c Q = 0 := by
      have hAC : (A : ℂ) ≠ 0 := by exact_mod_cast hA0
      have hmul : (A : ℂ) * Polynomial.aeval c Q = 0 := by
        simp only [Q, map_add, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast, Rat.cast_div]
        have h1 : (A : ℂ) * ((B : ℂ) / (A : ℂ)) = (B : ℂ) := mul_div_cancel₀ _ hAC
        have h2 : (A : ℂ) * ((E : ℂ) / (A : ℂ)) = (E : ℂ) := mul_div_cancel₀ _ hAC
        have hexp : (A : ℂ) * c ^ 2 + (B : ℂ) * c + (E : ℂ) =
            (p : ℂ) ^ 2 * (2 * c + 1) * (2 * c - 3) -
              4 * (q : ℂ) ^ 2 * (4 * c - 1) ^ 2 := by
          simp only [A, B, E]; push_cast; ring
        calc (A : ℂ) * (c ^ 2 + (B : ℂ) / (A : ℂ) * c + (E : ℂ) / (A : ℂ))
            = (A : ℂ) * c ^ 2 + (A : ℂ) * ((B : ℂ) / (A : ℂ)) * c +
                (A : ℂ) * ((E : ℂ) / (A : ℂ)) := by ring
          _ = (A : ℂ) * c ^ 2 + (B : ℂ) * c + (E : ℂ) := by rw [h1, h2]
          _ = 0 := by rw [hexp]; exact hqc
      exact (mul_eq_zero.mp hmul).resolve_left hAC
    have hc_eq : c = (r₁ : ℂ) := by
      rw [hQfac, mul_eq_zero] at hQc
      rcases hQc with h1 | h2
      · exact sub_eq_zero.mp h1
      · exact (no_root_c_gt_three_halves hq h4q hz hr2_gt (sub_eq_zero.mp h2)).elim
    by_cases hrat : ∃ x : ℚ, (x : ℝ) = r₁
    · obtain ⟨x, hx⟩ := hrat
      have hint_2c : IsIntegral ℤ (z ^ (2 * q) + (z ^ (2 * q))⁻¹) := by
        rw [← inv_pow]
        exact ((root_isIntegral h4q hz).pow (2 * q)).add
          ((root_isIntegral h4q (root_inv h4q hz)).pow (2 * q))
      have h2x : ((2 * x : ℚ) : ℂ) = z ^ (2 * q) + (z ^ (2 * q))⁻¹ := by
        have h2c : z ^ (2 * q) + (z ^ (2 * q))⁻¹ = 2 * c := by simp only [c]; ring
        have hxC : (x : ℂ) = (r₁ : ℂ) := by exact_mod_cast hx
        rw [h2c, hc_eq, ← hxC]; push_cast; ring
      have hint_q : IsIntegral ℤ (2 * x : ℚ) := by
        obtain ⟨P, hPM, hP⟩ := hint_2c
        refine ⟨P, hPM, (algebraMap ℚ ℂ).injective ?_⟩
        rw [map_zero, Polynomial.hom_eval₂]
        have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ := by ext n; simp
        have h2x' : (algebraMap ℚ ℂ) (2 * x) = z ^ (2 * q) + (z ^ (2 * q))⁻¹ := by
          simpa [eq_ratCast] using h2x
        rw [hcomp, algebraMap_int_eq, h2x']; exact hP
      obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_q
      have hmr : (m : ℝ) = 2 * r₁ := by
        have hmR : (m : ℝ) = 2 * (x : ℝ) := by exact_mod_cast hm
        linarith
      have hgt : (-2 : ℤ) < m := by exact_mod_cast (show ((-2 : ℤ) : ℝ) < m by push_cast; linarith)
      have hlt : m < (-1 : ℤ) := by exact_mod_cast (show (m : ℝ) < (-1 : ℤ) by push_cast; linarith)
      omega
    · push Not at hrat
      have hnr : ∀ x : ℚ, Q.eval x ≠ 0 := fun x hx => by
        have hxc : Polynomial.aeval (x : ℂ) Q = 0 := by
          have ha : Polynomial.aeval ((algebraMap ℚ ℂ) x) Q = (algebraMap ℚ ℂ) (Q.eval x) := by
            simpa using Polynomial.aeval_algebraMap_apply ℂ x Q
          exact ha.trans (by rw [hx, map_zero])
        rw [hQfac, mul_eq_zero] at hxc
        rcases hxc with h1 | h2
        · exact hrat x (Complex.ofReal_injective (by exact_mod_cast sub_eq_zero.mp h1))
        · have hx2 : (x : ℝ) = r₂ :=
            Complex.ofReal_injective (by exact_mod_cast sub_eq_zero.mp h2)
          have hsum : (-(B / A) : ℝ) = r₁ + r₂ := by rw [hv1]; ring
          exact hrat (-(B / A) - x) (by push_cast; linarith)
      have hQirr : Fact (Irreducible Q) := ⟨monic_deg2_irred_of_no_root hQM hQd hnr⟩
      have hQ₁ : Polynomial.aeval (r₁ : ℂ) Q = 0 := by rw [hQfac]; simp
      have hQ₂ : Polynomial.aeval (r₂ : ℂ) Q = 0 := by rw [hQfac]; simp
      obtain ⟨L, hzL, σ, hσc⟩ :=
        @galois_swap_aux Q hQirr (r₁ : ℂ) (r₂ : ℂ) z (root_isIntegral h4q hz) q hc_eq hQ₁ hQ₂
      let w : ℂ := σ ⟨z, hzL⟩
      have hmemP : ∀ P : ℤ[X], (P.map (Int.castRingHom ℂ)).eval z ∈ L := fun P => by
        induction P using Polynomial.induction_on' with
        | add P₁ P₂ h₁ h₂ =>
          simp only [Polynomial.map_add, eval_add]; exact L.add_mem h₁ h₂
        | monomial n a =>
          simp only [map_monomial, eval_monomial]
          exact L.mul_mem (L.intCast_mem a) (L.pow_mem hzL n)
      have hσ_poly : ∀ P : ℤ[X],
          (P.map (Int.castRingHom ℂ)).eval w =
            σ ⟨(P.map (Int.castRingHom ℂ)).eval z, hmemP P⟩ := fun P => by
        induction P using Polynomial.induction_on' with
        | add P₁ P₂ h₁ h₂ =>
          simp only [Polynomial.map_add, eval_add]; rw [h₁, h₂, ← map_add]; rfl
        | monomial n a =>
          simp only [map_monomial, eval_monomial]
          change (a : ℂ) * w ^ n = σ (⟨(a : ℂ), L.intCast_mem a⟩ * ⟨z, hzL⟩ ^ n)
          rw [map_mul, map_pow]
          have ha : σ (a : L) = (a : ℂ) := map_intCast σ a
          exact congrArg (· * w ^ n) ha.symm
      have hw_root : (marchePoly p q).IsRoot w := by
        change (marchePoly p q).eval w = 0
        rw [← map_marchePolyZ, hσ_poly]
        have hz' : (⟨((marchePolyZ p q).map (Int.castRingHom ℂ)).eval z,
            hmemP (marchePolyZ p q)⟩ : L) = 0 := by
          apply Subtype.ext
          change ((marchePolyZ p q).map (Int.castRingHom ℂ)).eval z = 0
          rw [map_marchePolyZ]; exact hz
        rw [hz', map_zero]
      exact no_root_c_gt_three_halves hq h4q hw_root hr2_gt hσc

/-! ### Section 2: `SU(2)`, `𝔰𝔲(2)`, conjugation, and normal forms -/

lemma su2_mul_conjTranspose (U : SU2) : U.1 * U.1.conjTranspose = 1 :=
  Matrix.mem_unitaryGroup_iff.mp U.2.1

lemma su2_conjTranspose_mul (U : SU2) : U.1.conjTranspose * U.1 = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp U.2.1

lemma su2_det (U : SU2) : U.1.det = 1 := U.2.2

lemma mk_su2 (α β : ℂ) (h : α * star α + β * star β = 1) :
    (!![α, -star β; β, star α] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have h' : α * (starRingEnd ℂ) α + β * (starRingEnd ℂ) β = 1 := h
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
  refine ⟨?_, by simp [Matrix.det_fin_two]; linear_combination h'⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination h'
  · ring
  · ring
  · linear_combination h'

noncomputable def su2Of (α β : ℂ) (h : α * star α + β * star β = 1) : SU2 :=
  ⟨!![α, -star β; β, star α], mk_su2 α β h⟩

lemma su2_entries (U : SU2) :
    ∃ α β : ℂ, α * star α + β * star β = 1 ∧ U.1 = !![α, -star β; β, star α] := by
  let α := U.1 0 0
  let β := U.1 1 0
  have hinv := su2_conjTranspose_mul U
  have h00 : star α * α + star β * β = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, α, β] using
      congrFun (congrFun hinv 0) 0
  have h01 : star α * U.1 0 1 + star β * U.1 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, α, β] using
      congrFun (congrFun hinv 0) 1
  have hd : α * U.1 1 1 - U.1 0 1 * β = 1 := by
    simpa [Matrix.det_fin_two, α, β] using su2_det U
  have h11 : U.1 1 1 = star α := by
    linear_combination star α * hd + β * h01 - U.1 1 1 * h00
  have h01' : U.1 0 1 = -star β := by
    linear_combination α * h01 - star β * hd - U.1 0 1 * h00
  refine ⟨α, β, by linear_combination h00, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [α, β, h01', h11]

lemma star_add_im (a b : ℝ) :
    star ((a : ℂ) + Complex.I * (b : ℂ)) = (a : ℂ) - Complex.I * (b : ℂ) := by
  change (starRingEnd ℂ) ((a : ℂ) + Complex.I * (b : ℂ)) = _
  simp; ring

lemma norm_mul_star (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    ((a : ℂ) + Complex.I * (b : ℂ)) * star ((a : ℂ) + Complex.I * (b : ℂ)) = 1 := by
  rw [star_add_im]
  calc ((a : ℂ) + Complex.I * (b : ℂ)) * ((a : ℂ) - Complex.I * (b : ℂ))
      = (a : ℂ) ^ 2 - Complex.I ^ 2 * (b : ℂ) ^ 2 := by ring
    _ = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    _ = 1 := by exact_mod_cast h

lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  change z * (starRingEnd ℂ) z = _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma re_mul_star (z : ℂ) : (z * star z).re = z.re ^ 2 + z.im ^ 2 := by
  change (z * (starRingEnd ℂ) z).re = _
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_apply]; ring

noncomputable def diagSU2 (c₁ s₁ : ℝ) (h : c₁ ^ 2 + s₁ ^ 2 = 1) : SU2 :=
  su2Of ((c₁ : ℂ) + Complex.I * (s₁ : ℂ)) 0
    (by rw [star_zero, mul_zero, add_zero]; exact norm_mul_star c₁ s₁ h)

lemma su2_neg_one_val : (-1 : Matrix (Fin 2) (Fin 2) ℂ) ∈
    Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  simp [Matrix.det_fin_two]

noncomputable def negOneSU2 : SU2 := ⟨-1, su2_neg_one_val⟩

lemma su2_center_iff (U : SU2) :
    (∀ V : SU2, U * V = V * U) ↔ U = 1 ∨ U = negOneSU2 := by
  constructor
  · intro h
    obtain ⟨α, β, hn, hU⟩ := su2_entries U
    have h1 := congrArg Subtype.val (h (su2Of Complex.I 0 (by simp)))
    have h10 := congrFun (congrFun h1 1) 0
    simp [hU, su2Of, Matrix.mul_apply, Fin.sum_univ_two] at h10
    have hβ : β = 0 := by
      have : (2 : ℂ) * Complex.I * β = 0 := by linear_combination h10
      simpa [Complex.I_ne_zero] using this
    have h2 := congrArg Subtype.val (h (su2Of 0 1 (by simp)))
    have h20 := congrFun (congrFun h2 1) 0
    simp [hU, hβ, su2Of, Matrix.mul_apply, Fin.sum_univ_two] at h20
    have hαs : star α = α := by change (starRingEnd ℂ) α = α; linear_combination h20
    rw [hβ, hαs] at hn
    simp only [star_zero, mul_zero, add_zero] at hn
    have : (α - 1) * (α + 1) = 0 := by linear_combination hn
    rcases mul_eq_zero.mp this with hp | hm
    · left; apply Subtype.ext; rw [hU, hβ, hαs, sub_eq_zero.mp hp]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    · right; apply Subtype.ext; rw [hU, hβ, hαs, eq_neg_of_add_eq_zero_left hm]
      ext i j; fin_cases i <;> fin_cases j <;> simp [negOneSU2]
  · rintro (rfl | rfl) <;> intro V
    · simp
    · apply Subtype.ext
      change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * V.1 = V.1 * (-1)
      simp

lemma su2_diagonalize (A : SU2) (h1 : A ≠ 1) (hm1 : A ≠ negOneSU2) :
    ∃ (U : SU2) (c₁ s₁ : ℝ) (hcs : c₁ ^ 2 + s₁ ^ 2 = 1),
      0 < s₁ ∧ U * A * U⁻¹ = diagSU2 c₁ s₁ hcs := by
  obtain ⟨α, β, hn, hA⟩ := su2_entries A
  have hnorm : α.re ^ 2 + α.im ^ 2 + ‖β‖ ^ 2 = 1 := by
    have h2' : (β * star β).re = ‖β‖ ^ 2 := by rw [mul_star_eq_norm_sq, Complex.ofReal_re]
    have := congrArg Complex.re hn
    rwa [Complex.add_re, Complex.one_re, re_mul_star, h2'] at this
  let c₁ : ℝ := α.re
  let s₁ : ℝ := Real.sqrt (α.im ^ 2 + ‖β‖ ^ 2)
  have hs2 : s₁ ^ 2 = α.im ^ 2 + ‖β‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hcs : c₁ ^ 2 + s₁ ^ 2 = 1 := by simp only [c₁]; linarith
  have hs_pos : 0 < s₁ := by
    refine Real.sqrt_pos.mpr ?_
    by_contra hle; push Not at hle
    have him : α.im = 0 := by nlinarith [sq_nonneg α.im, sq_nonneg ‖β‖]
    have hβ0 : β = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg α.im, sq_nonneg ‖β‖])
    have hα : α = (c₁ : ℂ) := Complex.ext rfl him
    have : (c₁ - 1) * (c₁ + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with hp | hm
    · apply h1; apply Subtype.ext; rw [hA, hα, hβ0, sub_eq_zero.mp hp]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    · apply hm1; apply Subtype.ext; rw [hA, hα, hβ0, eq_neg_of_add_eq_zero_left hm]
      ext i j; fin_cases i <;> fin_cases j <;> simp [negOneSU2]
  have hα_eq : α = (c₁ : ℂ) + Complex.I * (α.im : ℂ) := by apply Complex.ext <;> simp [c₁]
  by_cases hβ : β = 0
  · have hs_abs : s₁ = |α.im| := by simp [s₁, hβ, Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 α.im with hge | hlt
    · have hs_eq : s₁ = α.im := by rw [hs_abs, abs_of_nonneg hge]
      refine ⟨1, c₁, s₁, hcs, hs_pos, Subtype.ext ?_⟩
      rw [one_mul, inv_one, mul_one]
      have hαs : α = (c₁ : ℂ) + Complex.I * (s₁ : ℂ) := by rw [hs_eq]; exact hα_eq
      rw [hA, hβ, hαs]
      ext i j; fin_cases i <;> fin_cases j <;> simp [diagSU2, su2Of]
    · have hs_eq : α.im = -s₁ := by have := abs_of_neg hlt; linarith
      have hαs : α = (c₁ : ℂ) - Complex.I * (s₁ : ℂ) := by
        rw [hα_eq, hs_eq]; push_cast; ring
      let U : SU2 := su2Of 0 1 (by simp)
      refine ⟨U, c₁, s₁, hcs, hs_pos, Subtype.ext ?_⟩
      change U.1 * A.1 * U.1.conjTranspose = (diagSU2 c₁ s₁ hcs).1
      rw [hA, hβ, hαs]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [U, diagSU2, su2Of, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]
  · let w₁ : ℂ := ((s₁ + α.im : ℝ) : ℂ)
    let w₂ : ℂ := -Complex.I * β
    have hsp : 0 < s₁ + α.im := by
      have hβp : 0 < ‖β‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hβ)
      by_contra hle; push Not at hle; nlinarith
    have hN_pos : 0 < 2 * s₁ * (s₁ + α.im) := by positivity
    let N : ℝ := Real.sqrt (2 * s₁ * (s₁ + α.im))
    have hN0 : N ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hN_pos)
    have hN2 : N ^ 2 = 2 * s₁ * (s₁ + α.im) := Real.sq_sqrt hN_pos.le
    have hbb : β * star β = ((s₁ ^ 2 - α.im ^ 2 : ℝ) : ℂ) := by
      rw [mul_star_eq_norm_sq]
      exact_mod_cast (show ‖β‖ ^ 2 = s₁ ^ 2 - α.im ^ 2 by linarith)
    have hw1s : star w₁ = w₁ := by simp [w₁]
    have hw2s : star w₂ = Complex.I * star β := by simp [w₂]
    have hw_sum : w₁ * star w₁ + w₂ * star w₂ = (N : ℂ) ^ 2 := by
      rw [hw1s, hw2s]
      have h2 : (N : ℂ) ^ 2 = ((2 * s₁ * (s₁ + α.im) : ℝ) : ℂ) := by exact_mod_cast hN2
      rw [h2]; simp only [w₁, w₂]; push_cast
      have hI : (-Complex.I) * Complex.I = 1 := by simp
      calc ((s₁ : ℂ) + (α.im : ℂ)) * ((s₁ : ℂ) + (α.im : ℂ)) +
              -Complex.I * β * (Complex.I * star β)
          = ((s₁ : ℂ) + (α.im : ℂ)) ^ 2 + (-Complex.I * Complex.I) * (β * star β) := by ring
        _ = 2 * (s₁ : ℂ) * ((s₁ : ℂ) + (α.im : ℂ)) := by rw [hI, hbb]; push_cast; ring
    let u₁ : ℂ := w₁ / (N : ℂ)
    let u₂ : ℂ := w₂ / (N : ℂ)
    have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN0
    have hNs : star (N : ℂ) = (N : ℂ) := by simp
    have hu_norm : u₁ * star u₁ + u₂ * star u₂ = 1 := by
      simp only [u₁, u₂, star_div₀, hNs]
      field_simp; exact hw_sum
    let V : SU2 := su2Of u₁ u₂ hu_norm
    have he1 : α * u₁ - star β * u₂ = ((c₁ : ℂ) + Complex.I * (s₁ : ℂ)) * u₁ := by
      have hsb : star β * β = (s₁ : ℂ) ^ 2 - (α.im : ℂ) ^ 2 := by
        rw [mul_comm, hbb]; push_cast; ring
      have hw : α * w₁ - star β * w₂ = ((c₁ : ℂ) + Complex.I * (s₁ : ℂ)) * w₁ := by
        let ai : ℝ := α.im
        have ha : α = (c₁ : ℂ) + Complex.I * (ai : ℂ) := hα_eq
        have hw1' : w₁ = (s₁ : ℂ) + (ai : ℂ) := by simp [w₁, ai]
        have hsb' : star β * β = (s₁ : ℂ) ^ 2 - (ai : ℂ) ^ 2 := hsb
        simp only [w₂]; rw [hw1', ha]
        linear_combination Complex.I * hsb'
      simp only [u₁, u₂]; field_simp; linear_combination hw
    have he2 : β * u₁ + star α * u₂ = ((c₁ : ℂ) + Complex.I * (s₁ : ℂ)) * u₂ := by
      let ai : ℝ := α.im
      have hαs : star α = (c₁ : ℂ) - Complex.I * (ai : ℂ) := by
        have ha : α = (c₁ : ℂ) + Complex.I * (ai : ℂ) := hα_eq
        rw [ha, star_add_im]
      have hw : β * w₁ + star α * w₂ = ((c₁ : ℂ) + Complex.I * (s₁ : ℂ)) * w₂ := by
        have hw1' : w₁ = (s₁ : ℂ) + (ai : ℂ) := by simp [w₁, ai]
        rw [hαs, hw1']; simp only [w₂]
        calc β * ((s₁ : ℂ) + (ai : ℂ)) + ((c₁ : ℂ) - Complex.I * (ai : ℂ)) * (-Complex.I * β)
            = ((c₁ : ℂ) + Complex.I * (s₁ : ℂ)) * (-Complex.I * β) +
                (1 + Complex.I ^ 2) * (β * ((s₁ : ℂ) + (ai : ℂ))) := by ring
          _ = ((c₁ : ℂ) + Complex.I * (s₁ : ℂ)) * (-Complex.I * β) := by
            rw [Complex.I_sq]; ring
      simp only [u₁, u₂]; field_simp; linear_combination hw
    have hAV : A * V = V * diagSU2 c₁ s₁ hcs := by
      apply Subtype.ext
      change A.1 * V.1 = V.1 * (diagSU2 c₁ s₁ hcs).1
      have he1s : star α * star u₁ - β * star u₂ =
          star ((c₁ : ℂ) + Complex.I * (s₁ : ℂ)) * star u₁ := by
        simpa [star_sub, star_mul, mul_comm] using congrArg star he1
      have he2s : star β * star u₁ + α * star u₂ =
          star ((c₁ : ℂ) + Complex.I * (s₁ : ℂ)) * star u₂ := by
        simpa [star_add, star_mul, mul_comm] using congrArg star he2
      simp only [hA, V, diagSU2, su2Of]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta,
          Fin.mk_one, star_zero, mul_zero, add_zero, neg_mul]
      · linear_combination he1
      · linear_combination -he2s
      · linear_combination he2
      · linear_combination he1s
    exact ⟨V⁻¹, c₁, s₁, hcs, hs_pos, by
      rw [inv_inv, mul_assoc, hAV, ← mul_assoc, inv_mul_cancel, one_mul]⟩

lemma su2_second_normal_form {c₁ s₁ : ℝ} (hcs : c₁ ^ 2 + s₁ ^ 2 = 1)
    (B : SU2) (htr : B.1.trace = (diagSU2 c₁ s₁ hcs).1.trace) :
    B = diagSU2 c₁ s₁ hcs ∨ B = (diagSU2 c₁ s₁ hcs)⁻¹ ∨
      ∃ (D : SU2) (u r : ℝ), D * diagSU2 c₁ s₁ hcs * D⁻¹ = diagSU2 c₁ s₁ hcs ∧
        0 < r ∧ u ^ 2 + r ^ 2 = s₁ ^ 2 ∧
        (D * B * D⁻¹).1 =
          !![(c₁ : ℂ) + Complex.I * (u : ℂ), -(r : ℂ);
             (r : ℂ), (c₁ : ℂ) - Complex.I * (u : ℂ)] := by
  obtain ⟨α, β, hn, hB⟩ := su2_entries B
  have hre : α.re = c₁ := by
    have := congrArg Complex.re htr
    simp [hB, diagSU2, su2Of, Matrix.trace, Fin.sum_univ_two] at this
    linarith
  have hnorm : α.im ^ 2 + ‖β‖ ^ 2 = s₁ ^ 2 := by
    have h2' : (β * star β).re = ‖β‖ ^ 2 := by rw [mul_star_eq_norm_sq, Complex.ofReal_re]
    have := congrArg Complex.re hn
    rw [Complex.add_re, Complex.one_re, re_mul_star, h2', hre] at this
    linarith
  have hα : α = (c₁ : ℂ) + Complex.I * (α.im : ℂ) := by apply Complex.ext <;> simp [hre]
  by_cases hβ : β = 0
  · simp only [hβ, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] at hnorm
    have : (α.im - s₁) * (α.im + s₁) = 0 := by linarith
    rcases mul_eq_zero.mp this with hp | hm
    · left; apply Subtype.ext
      have hi : α = (c₁ : ℂ) + Complex.I * (s₁ : ℂ) := by rw [← sub_eq_zero.mp hp]; exact hα
      change B.1 = (diagSU2 c₁ s₁ hcs).1; rw [hB, hβ, hi]
      ext i j; fin_cases i <;> fin_cases j <;> simp [diagSU2, su2Of]
    · right; left; apply Subtype.ext
      have hi : α = (c₁ : ℂ) - Complex.I * (s₁ : ℂ) := by
        rw [hα, eq_neg_of_add_eq_zero_left hm]; push_cast; ring
      change B.1 = (diagSU2 c₁ s₁ hcs).1.conjTranspose; rw [hB, hβ, hi]
      ext i j; fin_cases i <;> fin_cases j <;> simp [diagSU2, su2Of, sub_eq_add_neg]
  · right; right
    let r : ℝ := ‖β‖
    have hr : 0 < r := norm_pos_iff.mpr hβ
    let w : ℂ := β / (r : ℂ)
    have hw_norm : ‖w‖ = 1 := by simp [w, r, div_self (ne_of_gt hr)]
    have hww : w * star w = 1 := by rw [mul_star_eq_norm_sq, hw_norm]; simp
    obtain ⟨δ, hδn, hδs⟩ : ∃ δ : ℂ, δ * star δ = 1 ∧ δ ^ 2 = w := by
      by_cases hwm1 : w = -1
      · exact ⟨Complex.I, by simp, by simp [hwm1]⟩
      · let z : ℂ := 1 + w
        have hz0 : z ≠ 0 := fun h => hwm1 (eq_neg_of_add_eq_zero_right h)
        have hnc : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz0
        have hzz : (‖z‖ : ℂ) ^ 2 = z * star z := by
          rw [mul_star_eq_norm_sq]; push_cast; rfl
        refine ⟨z / (‖z‖ : ℂ), ?_, ?_⟩
        · have hzs : star (‖z‖ : ℂ) = (‖z‖ : ℂ) := by simp
          rw [star_div₀, hzs, div_mul_div_comm, ← hzz, sq, div_self (mul_ne_zero hnc hnc)]
        · have hzz0 : z * star z ≠ 0 := by rw [← hzz]; exact pow_ne_zero 2 hnc
          rw [div_pow, hzz, div_eq_iff hzz0]
          simp only [z, star_add, star_one]
          linear_combination -(1 + w) * hww
    let D : SU2 := su2Of δ 0 (by simpa using hδn)
    have hDA : D * diagSU2 c₁ s₁ hcs * D⁻¹ = diagSU2 c₁ s₁ hcs := by
      apply Subtype.ext
      change D.1 * (diagSU2 c₁ s₁ hcs).1 * D.1.conjTranspose = (diagSU2 c₁ s₁ hcs).1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [D, diagSU2, su2Of, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, mul_zero,
            zero_mul,
          add_zero, zero_add, star_zero, star_star, neg_zero]
      · linear_combination ((c₁ : ℂ) + Complex.I * (s₁ : ℂ)) * hδn
      · linear_combination star ((c₁ : ℂ) + Complex.I * (s₁ : ℂ)) * hδn
    have hdb : star δ * β * star δ = (r : ℂ) := by
      have hβw : β = (r : ℂ) * w := by
        simp only [w]; rw [mul_div_cancel₀ _ (by exact_mod_cast ne_of_gt hr)]
      have hsd2 : (star δ) ^ 2 = star w := by rw [← star_pow, hδs]
      calc star δ * β * star δ = (r : ℂ) * (w * (star δ) ^ 2) := by rw [hβw]; ring
        _ = (r : ℂ) := by rw [hsd2, hww, mul_one]
    have hdbs : δ * -star β * δ = -(r : ℂ) := by
      have := congrArg (starRingEnd ℂ) hdb
      simp only [map_mul, Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply,
        Complex.conj_ofReal] at this
      change δ * -(starRingEnd ℂ) β * δ = -(r : ℂ)
      linear_combination -this
    refine ⟨D, α.im, r, hDA, hr, hnorm, ?_⟩
    change D.1 * B.1 * D.1.conjTranspose = _
    let u₀ : ℝ := α.im
    change D.1 * B.1 * D.1.conjTranspose =
      !![(c₁ : ℂ) + Complex.I * (u₀ : ℂ), -(r : ℂ);
         (r : ℂ), (c₁ : ℂ) - Complex.I * (u₀ : ℂ)]
    have hα0 : α = (c₁ : ℂ) + Complex.I * (u₀ : ℂ) := hα
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [D, su2Of, hB, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.zero_eta, Fin.mk_one, mul_zero, zero_mul, add_zero, zero_add, star_zero,
        star_star, neg_zero]
    · rw [hα0]; linear_combination ((c₁ : ℂ) + Complex.I * (u₀ : ℂ)) * hδn
    · exact hdbs
    · exact hdb
    · rw [hα0, star_add_im]
      linear_combination ((c₁ : ℂ) - Complex.I * (u₀ : ℂ)) * hδn

lemma lieSU2_iff (X : Matrix (Fin 2) (Fin 2) ℂ) :
    IsInLieSU2 X ↔
      ∃ (a : ℝ) (z : ℂ),
        X = !![Complex.I * (a : ℂ), z; -star z, -Complex.I * (a : ℂ)] := by
  constructor
  · rintro ⟨hsk, htr⟩
    have h00 : star (X 0 0) = -X 0 0 := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hsk 0) 0
    have h10 : star (X 0 1) = -X 1 0 := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hsk 1) 0
    have htr' : X 0 0 + X 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
    have hre : (X 0 0).re = 0 := by have := congrArg Complex.re h00; simp at this; linarith
    have hx00 : X 0 0 = Complex.I * ((X 0 0).im : ℂ) := by apply Complex.ext <;> simp [hre]
    have hx11 : X 1 1 = -Complex.I * ((X 0 0).im : ℂ) := by linear_combination htr' - hx00
    have hx10 : X 1 0 = -star (X 0 1) := by rw [← neg_inj, neg_neg]; exact h10.symm
    refine ⟨(X 0 0).im, X 0 1, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [← hx00, ← hx11]
    exact hx10
  · rintro ⟨a, z, rfl⟩
    refine ⟨?_, by simp [Matrix.trace, Fin.sum_univ_two]⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.conjTranspose_apply, Complex.conj_ofReal]

lemma lieSU2_add {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsInLieSU2 X) (hY : IsInLieSU2 Y) :
    IsInLieSU2 (X + Y) :=
  ⟨by rw [Matrix.conjTranspose_add, hX.1, hY.1, neg_add],
   by rw [Matrix.trace_add, hX.2, hY.2, add_zero]⟩

lemma lieSU2_sub {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsInLieSU2 X) (hY : IsInLieSU2 Y) :
    IsInLieSU2 (X - Y) :=
  ⟨by rw [Matrix.conjTranspose_sub, hX.1, hY.1]; abel,
   by rw [Matrix.trace_sub, hX.2, hY.2, sub_zero]⟩

lemma lieSU2_adjoint (U : SU2) {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsInLieSU2 X) :
    IsInLieSU2 (adjointAction U X) := by
  refine ⟨?_, ?_⟩
  · simp [adjointAction, Matrix.conjTranspose_mul, hX.1, Matrix.mul_assoc]
  · rw [adjointAction, Matrix.trace_mul_cycle, su2_conjTranspose_mul, Matrix.one_mul, hX.2]

lemma adjoint_one (X : Matrix (Fin 2) (Fin 2) ℂ) : adjointAction 1 X = X := by
  change (1 : Matrix (Fin 2) (Fin 2) ℂ) * X * (1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = X
  simp

lemma adjoint_mul (U V : SU2) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    adjointAction (U * V) X = adjointAction U (adjointAction V X) := by
  change (U.1 * V.1) * X * (U.1 * V.1).conjTranspose = _
  simp [adjointAction, Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma adjoint_add (U : SU2) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    adjointAction U (X + Y) = adjointAction U X + adjointAction U Y := by
  simp [adjointAction, mul_add, add_mul]

lemma adjoint_sub (U : SU2) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    adjointAction U (X - Y) = adjointAction U X - adjointAction U Y := by
  simp [adjointAction, mul_sub, sub_mul]

noncomputable def conjRep {G : Type} [Group G] (U : SU2) (ρ : G →* SU2) : G →* SU2 where
  toFun g := U * ρ g * U⁻¹
  map_one' := by simp
  map_mul' g h := by simp [mul_assoc]

lemma hasZeroAdjointH1_of_conj {G : Type} [Group G] (U : SU2) (ρ : G →* SU2)
    (h : HasZeroAdjointH1 (conjRep U ρ)) : HasZeroAdjointH1 ρ := by
  intro ξ ⟨hlie, hmul⟩
  let ξ' : G → Matrix (Fin 2) (Fin 2) ℂ := fun g => adjointAction U (ξ g)
  have hcoc' : IsOneCocycle (conjRep U ρ) ξ' := by
    refine ⟨fun g => lieSU2_adjoint U (hlie g), fun g k => ?_⟩
    simp only [ξ', hmul, adjoint_add, conjRep, MonoidHom.coe_mk, OneHom.coe_mk, ← adjoint_mul]
    simp [mul_assoc]
  obtain ⟨X, hX, hXeq⟩ := h ξ' hcoc'
  refine ⟨adjointAction U⁻¹ X, lieSU2_adjoint U⁻¹ hX, fun g => ?_⟩
  have hg := congrArg (adjointAction U⁻¹) (hXeq g)
  simp only [ξ', adjoint_sub, ← adjoint_mul, conjRep, MonoidHom.coe_mk, OneHom.coe_mk] at hg
  have h1 : U⁻¹ * (U * ρ g * U⁻¹) = ρ g * U⁻¹ := by group
  have h2 : U⁻¹ * U = 1 := inv_mul_cancel U
  rw [h2, adjoint_one, h1, adjoint_mul] at hg
  exact hg

lemma cocycle_sub_coboundary {G : Type} [Group G] (ρ : G →* SU2)
    {ξ : G → Matrix (Fin 2) (Fin 2) ℂ} (hξ : IsOneCocycle ρ ξ)
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsInLieSU2 X) :
    IsOneCocycle ρ (fun g => ξ g - (adjointAction (ρ g) X - X)) := by
  refine ⟨fun g => lieSU2_sub (hξ.1 g) (lieSU2_sub (lieSU2_adjoint _ hX) hX), fun g h => ?_⟩
  dsimp only
  have h1 := hξ.2 g h
  have h2 := adjoint_sub (ρ g) (ξ h) (adjointAction (ρ h) X - X)
  have h3 := adjoint_sub (ρ g) (adjointAction (ρ h) X) X
  have h4 : adjointAction (ρ (g * h)) X = adjointAction (ρ g) (adjointAction (ρ h) X) := by
    rw [map_mul, adjoint_mul]
  rw [h1, h2, h3, h4]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply]; ring

lemma cocycle_one {G : Type} [Group G] {ρ : G →* SU2}
    {ξ : G → Matrix (Fin 2) (Fin 2) ℂ} (hξ : IsOneCocycle ρ ξ) : ξ 1 = 0 := by
  have := hξ.2 1 1
  rw [mul_one, map_one, adjoint_one] at this
  exact add_eq_left.mp this.symm

lemma cocycle_inv {G : Type} [Group G] {ρ : G →* SU2}
    {ξ : G → Matrix (Fin 2) (Fin 2) ℂ} (hξ : IsOneCocycle ρ ξ) (g : G) :
    ξ g⁻¹ = -adjointAction (ρ g⁻¹) (ξ g) := by
  have := hξ.2 g⁻¹ g
  rw [inv_mul_cancel, cocycle_one hξ] at this
  exact eq_neg_of_add_eq_zero_left this.symm

lemma cocycle_eq_zero_of_gens (p q : ℤ) (ρ : FigureEightFillingGroup p q →* SU2)
    {ξ : FigureEightFillingGroup p q → Matrix (Fin 2) (Fin 2) ℂ} (hξ : IsOneCocycle ρ ξ)
    (h0 : ξ (PresentedGroup.of 0) = 0) (h1 : ξ (PresentedGroup.of 1) = 0) :
    ∀ g, ξ g = 0 := by
  let S : Subgroup (FigureEightFillingGroup p q) :=
    { carrier := {g | ξ g = 0}
      one_mem' := cocycle_one hξ
      mul_mem' := fun hx hy => by
        change ξ (_ * _) = 0
        rw [hξ.2, hx, hy, adjointAction, Matrix.mul_zero, Matrix.zero_mul, add_zero]
      inv_mem' := fun hx => by
        change ξ _⁻¹ = 0
        rw [cocycle_inv hξ, hx, adjointAction, Matrix.mul_zero, Matrix.zero_mul, neg_zero] }
  have hof : ∀ i : Fin 2, PresentedGroup.of i ∈ S := fun i => by
    fin_cases i
    · exact h0
    · exact h1
  intro g
  induction g using QuotientGroup.induction_on with
  | H w =>
    change QuotientGroup.mk w ∈ S
    induction w using FreeGroup.induction_on with
    | C1 => exact S.one_mem
    | of i => exact hof i
    | inv_of i _ => exact S.inv_mem (hof i)
    | mul _ _ hu hv => exact S.mul_mem hu hv

lemma diag_zpow_mat {G : Type} [Group G] (ρ : G →* SU2) (g : G) {μ : ℂ} (hμ : μ * star μ = 1)
    (hg : (ρ g).1 = !![μ, 0; 0, star μ]) :
    ∀ n : ℤ, (ρ (g ^ n)).1 = !![μ ^ n, 0; 0, (star μ) ^ n] := by
  have hnat : ∀ k : ℕ, (ρ (g ^ k)).1 = !![μ ^ k, 0; 0, (star μ) ^ k] := fun k => by
    induction k with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      rw [pow_succ, map_mul]; change (ρ (g ^ k)).1 * (ρ g).1 = _
      rw [ih, hg]; ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ]
  intro n; cases n with
  | ofNat k => simpa using hnat k
  | negSucc k =>
    rw [zpow_negSucc, map_inv]
    change (ρ (g ^ (k + 1))).1.conjTranspose = _
    rw [hnat (k + 1)]
    have hμi : star μ = μ⁻¹ := eq_inv_of_mul_eq_one_right hμ
    have hμsi : μ = (star μ)⁻¹ := eq_inv_of_mul_eq_one_left hμ
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, star_zero,
        star_pow, star_star, zpow_negSucc]
    · rw [hμi, inv_pow]
    · rw [← inv_pow, ← hμsi]

lemma diag_cocycle_zpow {G : Type} [Group G] {ρ : G →* SU2}
    {ξ : G → Matrix (Fin 2) (Fin 2) ℂ} (hξ : IsOneCocycle ρ ξ)
    (g : G) {μ : ℂ} (hμ : μ * star μ = 1) (hg : (ρ g).1 = !![μ, 0; 0, star μ])
    {d : ℝ} (hd : ξ g = !![Complex.I * (d : ℂ), 0; 0, -Complex.I * (d : ℂ)]) :
    ∀ n : ℤ,
      ξ (g ^ n) =
        !![Complex.I * (((n : ℝ) * d : ℝ) : ℂ), 0;
           0, -Complex.I * (((n : ℝ) * d : ℝ) : ℂ)] := by
  have hadj : ∀ (n : ℤ) (a : ℂ),
      adjointAction (ρ (g ^ n)) !![a, 0; 0, -a] = !![a, 0; 0, -a] := fun n a => by
    have hzn : μ ^ n * (star μ) ^ n = 1 := by rw [← mul_zpow, hμ, one_zpow]
    simp only [adjointAction, diag_zpow_mat ρ g hμ hg n]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.zero_eta, Fin.mk_one, mul_zero, zero_mul, add_zero, zero_add, star_zero]
    · have hs : star (μ ^ n) = (star μ) ^ n := star_zpow₀ μ n
      rw [hs]; linear_combination a * hzn
    · have hs : star ((star μ) ^ n) = μ ^ n := by rw [star_zpow₀, star_star]
      rw [hs]; linear_combination -a * hzn
  have hnat : ∀ k : ℕ,
      ξ (g ^ k) =
        !![Complex.I * (((k : ℝ) * d : ℝ) : ℂ), 0;
           0, -Complex.I * (((k : ℝ) * d : ℝ) : ℂ)] := fun k => by
    induction k with
    | zero =>
      rw [pow_zero, cocycle_one hξ]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      have ha : adjointAction (ρ (g ^ k))
          !![Complex.I * (d : ℂ), 0; 0, -Complex.I * (d : ℂ)] =
          !![Complex.I * (d : ℂ), 0; 0, -Complex.I * (d : ℂ)] := by
        simpa [zpow_natCast] using hadj (k : ℤ) (Complex.I * (d : ℂ))
      rw [pow_succ, hξ.2, ih, hd, ha]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  intro n; cases n with
  | ofNat k => simpa using hnat k
  | negSucc k =>
    rw [zpow_negSucc, cocycle_inv hξ, hnat (k + 1)]
    have ha : adjointAction (ρ (g ^ (k + 1))⁻¹)
        !![Complex.I * ((((k + 1 : ℕ) : ℝ) * d : ℝ) : ℂ), 0;
           0, -Complex.I * ((((k + 1 : ℕ) : ℝ) * d : ℝ) : ℂ)] =
        !![Complex.I * ((((k + 1 : ℕ) : ℝ) * d : ℝ) : ℂ), 0;
           0, -Complex.I * ((((k + 1 : ℕ) : ℝ) * d : ℝ) : ℂ)] := by
      simpa [zpow_negSucc] using hadj (Int.negSucc k) _
    rw [ha]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Int.cast_negSucc] <;> ring

abbrev genA (p q : ℤ) : FigureEightFillingGroup p q := PresentedGroup.of 0
abbrev genB (p q : ℤ) : FigureEightFillingGroup p q := PresentedGroup.of 1
abbrev wordW (p q : ℤ) : FigureEightFillingGroup p q :=
  (genB p q)⁻¹ * genA p q * genB p q * (genA p q)⁻¹
abbrev wordL (p q : ℤ) : FigureEightFillingGroup p q :=
  (genB p q)⁻¹ * genA p q * genB p q * ((genA p q)⁻¹) ^ (2 : ℕ) *
    genB p q * genA p q * (genB p q)⁻¹

lemma filling_rel1 (p q : ℤ) : genA p q * wordW p q = wordW p q * genB p q := by
  have hmem : figureEightKnotRel ∈
      ({figureEightKnotRel, meridian ^ p * canonicalLongitude ^ q} : Set (FreeGroup (Fin 2))) :=
    Set.mem_insert _ _
  have h1 : (QuotientGroup.mk figureEightKnotRel : FigureEightFillingGroup p q) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hmem)
  exact eq_of_mul_inv_eq_one h1

lemma filling_rel2 (p q : ℤ) : (genA p q) ^ p * (wordL p q) ^ q = 1 := by
  have hmem : meridian ^ p * canonicalLongitude ^ q ∈
      ({figureEightKnotRel, meridian ^ p * canonicalLongitude ^ q} : Set (FreeGroup (Fin 2))) :=
    Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have h1 : (QuotientGroup.mk (meridian ^ p * canonicalLongitude ^ q) :
      FigureEightFillingGroup p q) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hmem)
  exact h1

lemma genA_not_central {p q : ℤ} {ρ : FigureEightFillingGroup p q →* SU2}
    (hnc : ¬ IsCentralRep ρ) : ρ (genA p q) ≠ 1 ∧ ρ (genA p q) ≠ negOneSU2 := by
  have hb_conj : ρ (genB p q) = (ρ (wordW p q))⁻¹ * ρ (genA p q) * ρ (wordW p q) := by
    have h : ρ (genA p q) * ρ (wordW p q) = ρ (wordW p q) * ρ (genB p q) := by
      simpa only [map_mul] using congrArg ρ (filling_rel1 p q)
    calc ρ (genB p q) = (ρ (wordW p q))⁻¹ * (ρ (wordW p q) * ρ (genB p q)) := by group
      _ = (ρ (wordW p q))⁻¹ * ρ (genA p q) * ρ (wordW p q) := by rw [← h, mul_assoc]
  have hnot : ¬ (ρ (genA p q) = 1 ∨ ρ (genA p q) = negOneSU2) := fun hA => hnc <| by
    let S : Subgroup (FigureEightFillingGroup p q) :=
      { carrier := {g | ∀ U : SU2, ρ g * U = U * ρ g}
        one_mem' := fun U => by simp
        mul_mem' := fun {x y} hx hy U => by
          rw [map_mul, mul_assoc, hy U, ← mul_assoc, hx U, mul_assoc]
        inv_mem' := fun {x} hx U => by
          have h1 : U * ρ x = ρ x * U := (hx U).symm
          calc ρ x⁻¹ * U = (ρ x)⁻¹ * (U * ρ x) * (ρ x)⁻¹ := by rw [map_inv]; group
            _ = U * ρ x⁻¹ := by rw [h1, map_inv]; group }
    have hof : ∀ i : Fin 2, PresentedGroup.of i ∈ S := fun i => by
      fin_cases i
      · exact (su2_center_iff (ρ (genA p q))).mpr hA
      · apply (su2_center_iff (ρ (genB p q))).mpr
        rcases hA with h1 | hm1
        · left; rw [hb_conj, h1, mul_one, inv_mul_cancel]
        · right; rw [hb_conj, hm1]
          have hc := (su2_center_iff negOneSU2).mpr (Or.inr rfl) (ρ (wordW p q))
          rw [mul_assoc, hc, ← mul_assoc, inv_mul_cancel, one_mul]
    have hmem : ∀ g : FigureEightFillingGroup p q, g ∈ S := fun g => by
      induction g using QuotientGroup.induction_on with
      | H w =>
        induction w using FreeGroup.induction_on with
        | C1 => exact S.one_mem
        | of i => exact hof i
        | inv_of i _ => exact S.inv_mem (hof i)
        | mul _ _ hu hv => exact S.mul_mem hu hv
    exact fun g U => hmem g U
  exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩

/-! ### Section 3: Abelian non-central representations (`p ≠ 0`) -/

lemma abelian_case {p q : ℤ} (hp : p ≠ 0) (ρ : FigureEightFillingGroup p q →* SU2)
    {c₁ s₁ : ℝ} (hcs : c₁ ^ 2 + s₁ ^ 2 = 1) (hs : 0 < s₁)
    (hA : ρ (genA p q) = diagSU2 c₁ s₁ hcs) (hB : ρ (genB p q) = diagSU2 c₁ s₁ hcs) :
    HasZeroAdjointH1 ρ := by
  intro ξ hξ
  let D : SU2 := diagSU2 c₁ s₁ hcs
  let μ : ℂ := (c₁ : ℂ) + Complex.I * (s₁ : ℂ)
  have hμ : μ * star μ = 1 := norm_mul_star c₁ s₁ hcs
  have hDmat : D.1 = !![μ, 0; 0, star μ] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, diagSU2, su2Of, μ]
  let t : ℂ := μ ^ 2
  have ht_ne : t - 1 ≠ 0 := fun h0 => by
    have : (μ - 1) * (μ + 1) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp this with h1 | hm1
    · have := congrArg Complex.im (sub_eq_zero.mp h1); simp [μ] at this; linarith
    · have := congrArg Complex.im (eq_neg_of_add_eq_zero_left hm1); simp [μ] at this; linarith
  have hadj_D : ∀ (a : ℝ) (z : ℂ),
      adjointAction D !![Complex.I * (a : ℂ), z; -star z, -Complex.I * (a : ℂ)] =
        !![Complex.I * (a : ℂ), t * z; -star (t * z), -Complex.I * (a : ℂ)] := fun a z => by
    simp only [adjointAction, hDmat]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.zero_eta, Fin.mk_one,
        mul_zero, zero_mul, add_zero, zero_add, star_zero, star_star, star_mul, star_pow, t]
    · linear_combination Complex.I * (a : ℂ) * hμ
    · ring
    · ring
    · linear_combination -Complex.I * (a : ℂ) * hμ
  have hadj_Di : ∀ (a : ℝ) (z : ℂ),
      adjointAction D⁻¹ !![Complex.I * (a : ℂ), z; -star z, -Complex.I * (a : ℂ)] =
        !![Complex.I * (a : ℂ), (star μ) ^ 2 * z;
           -star ((star μ) ^ 2 * z), -Complex.I * (a : ℂ)] := fun a z => by
    have hDim : (D⁻¹).1 = !![star μ, 0; 0, μ] := by
      change D.1.conjTranspose = _
      ext i j; fin_cases i <;> fin_cases j <;> simp [hDmat, Matrix.conjTranspose_apply]
    simp only [adjointAction, hDim]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.zero_eta, Fin.mk_one,
        mul_zero, zero_mul, add_zero, zero_add, star_zero, star_star, star_mul, star_pow]
    · linear_combination Complex.I * (a : ℂ) * hμ
    · ring
    · ring
    · linear_combination -Complex.I * (a : ℂ) * hμ
  obtain ⟨da, za, hξa⟩ := (lieSU2_iff (ξ (genA p q))).mp (hξ.1 _)
  let z₀ : ℂ := za / (t - 1)
  let X₀ : Matrix (Fin 2) (Fin 2) ℂ := !![0, z₀; -star z₀, 0]
  have hX₀ : IsInLieSU2 X₀ := (lieSU2_iff X₀).mpr ⟨0, z₀, by simp [X₀]⟩
  let η : FigureEightFillingGroup p q → Matrix (Fin 2) (Fin 2) ℂ :=
    fun g => ξ g - (adjointAction (ρ g) X₀ - X₀)
  have hη : IsOneCocycle ρ η := cocycle_sub_coboundary ρ hξ hX₀
  have hηa : η (genA p q) = !![Complex.I * (da : ℂ), 0; 0, -Complex.I * (da : ℂ)] := by
    have hX0' : X₀ =
        !![Complex.I * ((0 : ℝ) : ℂ), z₀; -star z₀, -Complex.I * ((0 : ℝ) : ℂ)] := by
      simp [X₀]
    have htz : t * z₀ - z₀ = za := by
      calc t * z₀ - z₀ = (t - 1) * (za / (t - 1)) := by ring
        _ = za := mul_div_cancel₀ za ht_ne
    change ξ (genA p q) - (adjointAction (ρ (genA p q)) X₀ - X₀) = _
    rw [hξa, hA, show diagSU2 c₁ s₁ hcs = D from rfl]
    conv_lhs => arg 2; arg 1; rw [hX0']
    rw [hadj_D]
    ext i j; fin_cases i <;> fin_cases j <;> simp [X₀]
    · linear_combination -htz
    · have := congrArg (starRingEnd ℂ) htz
      simp only [map_sub, map_mul] at this
      linear_combination this
  obtain ⟨db, zb, hηb⟩ := (lieSU2_iff (η (genB p q))).mp (hη.1 _)
  have hti : (star μ) ^ 2 * t = 1 := by
    simp only [t]
    calc (star μ) ^ 2 * μ ^ 2 = (μ * star μ) ^ 2 := by ring
      _ = 1 := by rw [hμ, one_pow]
  have hAD : ρ (genA p q) = D := hA
  have hBD : ρ (genB p q) = D := hB
  have hηai : η (genA p q)⁻¹ =
      !![Complex.I * ((-da : ℝ) : ℂ), 0; 0, -Complex.I * ((-da : ℝ) : ℂ)] := by
    have h0 := hadj_Di da 0
    simp only [mul_zero, star_zero, neg_zero] at h0
    rw [cocycle_inv hη, map_inv, hAD, hηa, h0]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hηbi : η (genB p q)⁻¹ =
      !![Complex.I * ((-db : ℝ) : ℂ), -((star μ) ^ 2 * zb);
         -star (-((star μ) ^ 2 * zb)), -Complex.I * ((-db : ℝ) : ℂ)] := by
    rw [cocycle_inv hη, map_inv, hBD, hηb, hadj_Di]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hρW : ρ (wordW p q) = 1 := by simp [wordW, hAD, hBD]
  have hηW : η (wordW p q) =
      !![Complex.I * ((0 : ℝ) : ℂ), (1 - (star μ) ^ 2) * zb;
         -star ((1 - (star μ) ^ 2) * zb), -Complex.I * ((0 : ℝ) : ℂ)] := by
    have ha0 := hadj_Di da 0
    have ha1 := hadj_D (-da) 0
    simp only [mul_zero, star_zero, neg_zero] at ha0 ha1
    simp only [wordW]
    rw [hη.2, hη.2, hη.2]
    simp only [map_mul, map_inv, hAD, hBD, inv_mul_cancel, one_mul, adjoint_one]
    rw [hηbi, hηa, hηb, hηai, ha0, ha1]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  have hrel1 : η (genA p q) + adjointAction (ρ (genA p q)) (η (wordW p q)) =
      η (wordW p q) + adjointAction (ρ (wordW p q)) (η (genB p q)) := by
    have h := congrArg η (filling_rel1 p q)
    rwa [hη.2 (genA p q) (wordW p q), hη.2 (wordW p q) (genB p q)] at h
  rw [hρW, hAD, adjoint_one, hηa, hηW, hηb, hadj_D (0 : ℝ)] at hrel1
  have hdb : db = da := by
    have := congrArg Complex.im (congrFun (congrFun hrel1 0) 0)
    simp at this; linarith
  have hzb : zb = 0 := by
    have h01 := congrFun (congrFun hrel1 0) 1
    simp only [Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_add] at h01
    have htstar : t * (star μ) ^ 2 = 1 := by rw [← mul_pow, hμ, one_pow]
    have halex : (t - 3 + (star μ) ^ 2) * zb = 0 := by
      calc (t - 3 + (star μ) ^ 2) * zb
          = t * ((1 - (star μ) ^ 2) * zb) - ((1 - (star μ) ^ 2) * zb + zb) +
              (t * (star μ) ^ 2 - 1) * zb := by ring
        _ = 0 := by rw [h01, htstar]; ring
    have hne : t - 3 + (star μ) ^ 2 ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0
      have hre1 : (μ ^ 2).re = c₁ ^ 2 - s₁ ^ 2 := by
        have hsq : μ ^ 2 =
            ((c₁ ^ 2 - s₁ ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * c₁ * s₁ : ℝ) : ℂ) := by
          simp only [μ]
          calc ((c₁ : ℂ) + Complex.I * (s₁ : ℂ)) ^ 2
              = (c₁ : ℂ) ^ 2 + Complex.I ^ 2 * (s₁ : ℂ) ^ 2 +
                  Complex.I * (2 * (c₁ : ℂ) * (s₁ : ℂ)) := by ring
            _ = _ := by rw [Complex.I_sq]; push_cast; ring
        rw [hsq]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_self, add_zero]
      have hre2 : ((star μ) ^ 2).re = c₁ ^ 2 - s₁ ^ 2 := by
        rw [← star_pow]
        change ((starRingEnd ℂ) (μ ^ 2)).re = _
        rw [Complex.conj_re]; exact hre1
      simp only [t, Complex.add_re, Complex.sub_re, hre1, hre2] at this
      norm_num at this
      nlinarith [sq_nonneg s₁]
    exact (mul_eq_zero.mp halex).resolve_left hne
  have hηb' : η (genB p q) = !![Complex.I * (da : ℂ), 0; 0, -Complex.I * (da : ℂ)] := by
    rw [hηb, hdb, hzb]; simp
  have hρL : ρ (wordL p q) = 1 := by
    simp only [wordL, map_mul, map_inv, map_pow, hA, hB]; group
  have hηL : η (wordL p q) = 0 := by
    have hdi : ∀ (x y : FigureEightFillingGroup p q) (a b : ℝ),
        (ρ x = D ∨ ρ x = D⁻¹ ∨ ρ x = 1) →
        η x = !![Complex.I * (a : ℂ), 0; 0, -Complex.I * (a : ℂ)] →
        η y = !![Complex.I * (b : ℂ), 0; 0, -Complex.I * (b : ℂ)] →
        η (x * y) =
          !![Complex.I * ((a + b : ℝ) : ℂ), 0; 0, -Complex.I * ((a + b : ℝ) : ℂ)] := by
      intro x y a b hrx hx hy
      rw [hη.2, hx, hy]
      rcases hrx with h1 | h2 | h3
      · have hb := hadj_D b 0
        simp only [mul_zero, star_zero, neg_zero] at hb
        rw [h1, hb]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
      · have hb := hadj_Di b 0
        simp only [mul_zero, star_zero, neg_zero] at hb
        rw [h2, hb]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
      · rw [h3, adjoint_one]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    have hbi0 : η (genB p q)⁻¹ =
        !![Complex.I * ((-da : ℝ) : ℂ), 0; 0, -Complex.I * ((-da : ℝ) : ℂ)] := by
      rw [hηbi, hdb, hzb]; simp
    have ha2i : η (((genA p q)⁻¹) ^ (2 : ℕ)) =
        !![Complex.I * ((-da + -da : ℝ) : ℂ), 0;
           0, -Complex.I * ((-da + -da : ℝ) : ℂ)] := by
      rw [sq]; exact hdi _ _ _ _ (Or.inr (Or.inl (by simp [hA, D]))) hηai hηai
    have h1 := hdi _ _ _ _ (Or.inr (Or.inl (by simp [hB, D]))) hbi0 hηa
    have h2 := hdi _ _ _ _ (Or.inr (Or.inr (by simp [hA, hB]))) h1 hηb'
    have h3 := hdi _ _ _ _ (Or.inl (by simp [hA, hB, D])) h2 ha2i
    have h4 := hdi _ _ _ _ (Or.inr (Or.inl (by simp [hA, hB, D, sq]))) h3 hηb'
    have h5 := hdi _ _ _ _ (Or.inr (Or.inr (by simp [hA, hB, sq]))) h4 hηa
    have h6 := hdi _ _ _ _ (Or.inl (by simp [hA, hB, D, sq])) h5 hbi0
    change η (wordL p q) = 0
    unfold wordL; rw [h6]
    have hsum : (-da + da + da + (-da + -da) + da + da + -da : ℝ) = 0 := by ring
    rw [hsum]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hηLq : η ((wordL p q) ^ q) = 0 := by
    have hz := diag_cocycle_zpow hη (wordL p q) (μ := 1) (by simp)
      (by rw [hρL]; ext i j; fin_cases i <;> fin_cases j <;> simp)
      (d := 0) (by rw [hηL]; ext i j; fin_cases i <;> fin_cases j <;> simp) q
    rw [hz]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hrel2 := congrArg η (filling_rel2 p q)
  rw [cocycle_one hη, hη.2, hηLq, adjointAction, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    diag_cocycle_zpow hη (genA p q) hμ (by rw [hA]; exact hDmat) hηa p] at hrel2
  have hda : da = 0 := by
    have := congrArg Complex.im (congrFun (congrFun hrel2 0) 0)
    simp at this
    exact this.resolve_left (Int.cast_ne_zero.mpr hp)
  have hη0 := cocycle_eq_zero_of_gens p q ρ hη
    (by rw [hηa, hda]; ext i j; fin_cases i <;> fin_cases j <;> simp)
    (by rw [hηb', hda]; ext i j; fin_cases i <;> fin_cases j <;> simp)
  exact ⟨X₀, hX₀, fun g => sub_eq_zero.mp (hη0 g)⟩

/-! ### Section 4: Universal polynomial identities and non-abelian representations -/

/-- Formal Gaussian pair `R[i]` over any commutative ring `R`. -/
structure CVal (R : Type) where
  re : R
  im : R

namespace CVal

def add {R : Type} [CommRing R] (x y : CVal R) : CVal R := ⟨x.re + y.re, x.im + y.im⟩
def sub {R : Type} [CommRing R] (x y : CVal R) : CVal R := ⟨x.re - y.re, x.im - y.im⟩
def mul {R : Type} [CommRing R] (x y : CVal R) : CVal R :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def conj {R : Type} [CommRing R] (x : CVal R) : CVal R := ⟨x.re, -x.im⟩

end CVal

/-- Formal `2 × 2` matrices over `CVal R`. -/
structure M2 (R : Type) where
  a00 : CVal R
  a01 : CVal R
  a10 : CVal R
  a11 : CVal R

namespace M2

def mul {R : Type} [CommRing R] (X Y : M2 R) : M2 R :=
  ⟨CVal.add (CVal.mul X.a00 Y.a00) (CVal.mul X.a01 Y.a10),
   CVal.add (CVal.mul X.a00 Y.a01) (CVal.mul X.a01 Y.a11),
   CVal.add (CVal.mul X.a10 Y.a00) (CVal.mul X.a11 Y.a10),
   CVal.add (CVal.mul X.a10 Y.a01) (CVal.mul X.a11 Y.a11)⟩

def adj {R : Type} [CommRing R] (X : M2 R) : M2 R :=
  ⟨CVal.conj X.a00, CVal.conj X.a10, CVal.conj X.a01, CVal.conj X.a11⟩

def matA {R : Type} [CommRing R] (c₁ s₁ : R) : M2 R :=
  ⟨⟨c₁, s₁⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨c₁, -s₁⟩⟩

def matB {R : Type} [CommRing R] (c₁ u r : R) : M2 R :=
  ⟨⟨c₁, u⟩, ⟨-r, 0⟩, ⟨r, 0⟩, ⟨c₁, -u⟩⟩

def matW {R : Type} [CommRing R] (c₁ s₁ u r : R) : M2 R :=
  mul (mul (mul (adj (matB c₁ u r)) (matA c₁ s₁)) (matB c₁ u r)) (adj (matA c₁ s₁))

def matL {R : Type} [CommRing R] (c₁ s₁ u r : R) : M2 R :=
  let A := matA c₁ s₁
  let B := matB c₁ u r
  mul (mul (mul (mul (mul (mul (adj B) A) B) (mul (adj A) (adj A))) B) A) (adj B)

lemma riley_identity {R : Type} [CommRing R] (c₁ s₁ u r : R)
    (h1 : c₁ ^ 2 + s₁ ^ 2 = 1) (h2 : u ^ 2 + r ^ 2 = s₁ ^ 2) :
    let s := 1 + 4 * s₁ ^ 2
    let t := 2 * s₁ * (s₁ - u)
    (CVal.sub (mul (matA c₁ s₁) (matW c₁ s₁ u r)).a01
      (mul (matW c₁ s₁ u r) (matB c₁ u r)).a01).re =
      r * (t ^ 2 - s * t + s) := by
  have hc : c₁ ^ 2 = 1 - s₁ ^ 2 := by linear_combination h1
  have hr : r ^ 2 = s₁ ^ 2 - u ^ 2 := by linear_combination h2
  have hc4 : c₁ ^ 4 = (1 - s₁ ^ 2) ^ 2 := by rw [← hc]; ring
  have hr3 : r ^ 3 = r * (s₁ ^ 2 - u ^ 2) := by rw [← hr]; ring
  dsimp only [matW, matA, matB, mul, adj, CVal.add, CVal.sub, CVal.mul, CVal.conj]
  ring_nf
  simp only [hc4, hc, hr3]
  ring

lemma longitude_identity {R : Type} [CommRing R] (c₁ s₁ u r : R)
    (h1 : c₁ ^ 2 + s₁ ^ 2 = 1) (h2 : u ^ 2 + r ^ 2 = s₁ ^ 2)
    (hP : (2 * s₁ * (s₁ - u)) ^ 2 - (1 + 4 * s₁ ^ 2) * (2 * s₁ * (s₁ - u)) +
      (1 + 4 * s₁ ^ 2) = 0) :
    let c := 1 - 2 * s₁ ^ 2
    let s := 1 + 4 * s₁ ^ 2
    let t := 2 * s₁ * (s₁ - u)
    let L := matL c₁ s₁ u r
    L.a00.re = 2 * c ^ 2 - c - 2 ∧
    L.a00.im = -2 * c₁ * s₁ * (2 * t - s) ∧
    L.a01.re = 0 ∧ L.a01.im = 0 ∧
    L.a10.re = 0 ∧ L.a10.im = 0 ∧
    L.a11.re = 2 * c ^ 2 - c - 2 ∧
    L.a11.im = 2 * c₁ * s₁ * (2 * t - s) := by
  have hc : c₁ ^ 2 = 1 - s₁ ^ 2 := by linear_combination h1
  have hr : r ^ 2 = s₁ ^ 2 - u ^ 2 := by linear_combination h2
  set P := (2 * s₁ * (s₁ - u)) ^ 2 - (1 + 4 * s₁ ^ 2) * (2 * s₁ * (s₁ - u)) +
    (1 + 4 * s₁ ^ 2)
  let V := matW c₁ s₁ u r
  let U := mul (mul (mul (adj (matA c₁ s₁)) (matB c₁ u r)) (matA c₁ s₁)) (adj (matB c₁ u r))
  have hv00 : V.a00.re = 1 - 2 * s₁ ^ 2 * r ^ 2 ∧ V.a00.im = -2 * c₁ * s₁ * r ^ 2 := by
    constructor <;> dsimp only [V, matW, matA, matB, mul, adj, CVal.add, CVal.mul, CVal.conj]
    · linear_combination (c₁ ^ 2 + s₁ ^ 2 + 1) * h1 + (c₁ ^ 2 + s₁ ^ 2) * h2
    · ring
  have hv01 : V.a01.re = 2 * c₁ * s₁ * r * (s₁ - u) ∧
      V.a01.im = 2 * s₁ * r * (s₁ ^ 2 - s₁ * u - 1) := by
    constructor <;> dsimp only [V, matW, matA, matB, mul, adj, CVal.add, CVal.mul, CVal.conj]
    · ring
    · linear_combination -2 * s₁ * r * h1
  have hv10 : V.a10.re = -V.a01.re ∧ V.a10.im = V.a01.im :=
    ⟨by dsimp only [V, matW, matA, matB, mul, adj, CVal.add, CVal.mul, CVal.conj]; ring,
     by dsimp only [V, matW, matA, matB, mul, adj, CVal.add, CVal.mul, CVal.conj]; ring⟩
  have hv11 : V.a11.re = V.a00.re ∧ V.a11.im = -V.a00.im :=
    ⟨by dsimp only [V, matW, matA, matB, mul, adj, CVal.add, CVal.mul, CVal.conj]; ring,
     by dsimp only [V, matW, matA, matB, mul, adj, CVal.add, CVal.mul, CVal.conj]; ring⟩
  have hU : U.a00.re = V.a00.re ∧ U.a00.im = V.a00.im ∧
      U.a01.re = V.a01.re ∧ U.a01.im = -V.a01.im ∧
      U.a10.re = -V.a01.re ∧ U.a10.im = -V.a01.im ∧
      U.a11.re = V.a00.re ∧ U.a11.im = -V.a00.im := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (dsimp only [U, V, matW, matA, matB, mul, adj, CVal.add, CVal.mul, CVal.conj]; ring)
  have hLmul : matL c₁ s₁ u r = mul V U := by
    have hassoc : ∀ X Y Z : M2 R, mul (mul X Y) Z = mul X (mul Y Z) := fun X Y Z => by
      cases X; cases Y; cases Z
      simp only [mul, CVal.add, CVal.mul, M2.mk.injEq, CVal.mk.injEq]
      exact ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩
    dsimp only [matL, V, U, matW]
    simp only [hassoc]
  rcases hU with ⟨u00r, u00i, u01r, u01i, u10r, u10i, u11r, u11i⟩
  have hre : (matL c₁ s₁ u r).a00.re - (2 * (1 - 2 * s₁ ^ 2) ^ 2 - (1 - 2 * s₁ ^ 2) - 2) =
      P * (2 - 4 * s₁ * u + 2 * s₁ ^ 2 + 4 * s₁ ^ 3 * u - 4 * s₁ ^ 4) := by
    rw [hLmul]; dsimp only [mul, CVal.add, CVal.mul]
    rw [u00r, u00i, u10r, u10i, hv00.1, hv00.2, hv01.1, hv01.2]; simp only [P]
    calc (1 - 2 * s₁ ^ 2 * r ^ 2) * (1 - 2 * s₁ ^ 2 * r ^ 2) -
          -2 * c₁ * s₁ * r ^ 2 * (-2 * c₁ * s₁ * r ^ 2) +
          (2 * c₁ * s₁ * r * (s₁ - u) * -(2 * c₁ * s₁ * r * (s₁ - u)) -
            2 * s₁ * r * (s₁ ^ 2 - s₁ * u - 1) * -(2 * s₁ * r * (s₁ ^ 2 - s₁ * u - 1))) -
          (2 * (1 - 2 * s₁ ^ 2) ^ 2 - (1 - 2 * s₁ ^ 2) - 2)
        = (1 - 2 * s₁ ^ 2 * r ^ 2) ^ 2 - 4 * c₁ ^ 2 * s₁ ^ 2 * (r ^ 2) ^ 2 -
            4 * c₁ ^ 2 * s₁ ^ 2 * (s₁ - u) ^ 2 * r ^ 2 +
            4 * s₁ ^ 2 * (s₁ ^ 2 - s₁ * u - 1) ^ 2 * r ^ 2 -
            (2 * (1 - 2 * s₁ ^ 2) ^ 2 - (1 - 2 * s₁ ^ 2) - 2) := by ring
      _ = ((2 * s₁ * (s₁ - u)) ^ 2 - (1 + 4 * s₁ ^ 2) * (2 * s₁ * (s₁ - u)) +
            (1 + 4 * s₁ ^ 2)) * (2 - 4 * s₁ * u + 2 * s₁ ^ 2 + 4 * s₁ ^ 3 * u - 4 * s₁ ^ 4) := by
          rw [hc, hr]; ring
  have him : (matL c₁ s₁ u r).a00.im -
      (-2 * c₁ * s₁ * (2 * (2 * s₁ * (s₁ - u)) - (1 + 4 * s₁ ^ 2))) =
      P * (-2 * c₁ * s₁ + 4 * c₁ * s₁ * u ^ 2 - 4 * c₁ * s₁ ^ 2 * u) := by
    rw [hLmul]; dsimp only [mul, CVal.add, CVal.mul]
    rw [u00r, u00i, u10r, u10i, hv00.1, hv00.2, hv01.1, hv01.2]; simp only [P]
    calc (1 - 2 * s₁ ^ 2 * r ^ 2) * (-2 * c₁ * s₁ * r ^ 2) +
          -2 * c₁ * s₁ * r ^ 2 * (1 - 2 * s₁ ^ 2 * r ^ 2) +
          (2 * c₁ * s₁ * r * (s₁ - u) * -(2 * s₁ * r * (s₁ ^ 2 - s₁ * u - 1)) +
            2 * s₁ * r * (s₁ ^ 2 - s₁ * u - 1) * -(2 * c₁ * s₁ * r * (s₁ - u))) -
          (-2 * c₁ * s₁ * (2 * (2 * s₁ * (s₁ - u)) - (1 + 4 * s₁ ^ 2)))
        = -4 * c₁ * s₁ * r ^ 2 * (1 - 2 * s₁ ^ 2 * r ^ 2) -
            8 * c₁ * s₁ ^ 2 * (s₁ - u) * (s₁ ^ 2 - s₁ * u - 1) * r ^ 2 +
            2 * c₁ * s₁ * (2 * (2 * s₁ * (s₁ - u)) - (1 + 4 * s₁ ^ 2)) := by ring
      _ = ((2 * s₁ * (s₁ - u)) ^ 2 - (1 + 4 * s₁ ^ 2) * (2 * s₁ * (s₁ - u)) +
            (1 + 4 * s₁ ^ 2)) *
            (-2 * c₁ * s₁ + 4 * c₁ * s₁ * u ^ 2 - 4 * c₁ * s₁ ^ 2 * u) := by
          rw [hr]; ring
  have h01r : (matL c₁ s₁ u r).a01.re = P * (4 * c₁ * s₁ * r * (s₁ - u)) := by
    rw [hLmul]; dsimp only [mul, CVal.add, CVal.mul]
    rw [u01r, u01i, u11r, u11i, hv00.1, hv00.2, hv01.1, hv01.2]; simp only [P]
    calc (1 - 2 * s₁ ^ 2 * r ^ 2) * (2 * c₁ * s₁ * r * (s₁ - u)) -
          -2 * c₁ * s₁ * r ^ 2 * -(2 * s₁ * r * (s₁ ^ 2 - s₁ * u - 1)) +
          (2 * c₁ * s₁ * r * (s₁ - u) * (1 - 2 * s₁ ^ 2 * r ^ 2) -
            2 * s₁ * r * (s₁ ^ 2 - s₁ * u - 1) * -(-2 * c₁ * s₁ * r ^ 2))
        = 4 * c₁ * s₁ * r * ((s₁ - u) * (1 - 2 * s₁ ^ 2 * r ^ 2) -
            2 * s₁ * (s₁ ^ 2 - s₁ * u - 1) * r ^ 2) := by ring
      _ = ((2 * s₁ * (s₁ - u)) ^ 2 - (1 + 4 * s₁ ^ 2) * (2 * s₁ * (s₁ - u)) +
            (1 + 4 * s₁ ^ 2)) * (4 * c₁ * s₁ * r * (s₁ - u)) := by
          rw [hr]; ring
  have h01i : (matL c₁ s₁ u r).a01.im = 0 := by
    rw [hLmul]; dsimp only [mul, CVal.add, CVal.mul]
    rw [u01r, u01i, u11r, u11i, hv00.1, hv00.2, hv01.1, hv01.2]; ring
  have h10r : (matL c₁ s₁ u r).a10.re = -(matL c₁ s₁ u r).a01.re := by
    rw [hLmul]; dsimp only [mul, CVal.add, CVal.mul]
    rw [u00r, u00i, u10r, u10i, u01r, u01i, u11r, u11i, hv10.1, hv10.2, hv11.1, hv11.2]; ring
  have h10i : (matL c₁ s₁ u r).a10.im = 0 := by
    rw [hLmul]; dsimp only [mul, CVal.add, CVal.mul]
    rw [u00r, u00i, u10r, u10i, hv10.1, hv10.2, hv11.1, hv11.2, hv00.1, hv00.2, hv01.1, hv01.2]
    ring
  have h11r : (matL c₁ s₁ u r).a11.re = (matL c₁ s₁ u r).a00.re := by
    rw [hLmul]; dsimp only [mul, CVal.add, CVal.mul]
    rw [u00r, u00i, u10r, u10i, u01r, u01i, u11r, u11i, hv10.1, hv10.2, hv11.1, hv11.2]; ring
  have h11i : (matL c₁ s₁ u r).a11.im = -(matL c₁ s₁ u r).a00.im := by
    rw [hLmul]; dsimp only [mul, CVal.add, CVal.mul]
    rw [u00r, u00i, u10r, u10i, u01r, u01i, u11r, u11i, hv10.1, hv10.2, hv11.1, hv11.2]; ring
  have hre0 : (matL c₁ s₁ u r).a00.re = 2 * (1 - 2 * s₁ ^ 2) ^ 2 - (1 - 2 * s₁ ^ 2) - 2 :=
    sub_eq_zero.mp (by rw [hP, zero_mul] at hre; exact hre)
  have him0 : (matL c₁ s₁ u r).a00.im =
      -2 * c₁ * s₁ * (2 * (2 * s₁ * (s₁ - u)) - (1 + 4 * s₁ ^ 2)) :=
    sub_eq_zero.mp (by rw [hP, zero_mul] at him; exact him)
  have h01r0 : (matL c₁ s₁ u r).a01.re = 0 := by rw [h01r, hP, zero_mul]
  exact ⟨hre0, him0, h01r0, h01i, by rw [h10r, h01r0, neg_zero], h10i,
    h11r.trans hre0, by rw [h11i, him0]; ring⟩

end M2

noncomputable def cvalToC (z : CVal ℝ) : ℂ := (z.re : ℂ) + Complex.I * (z.im : ℂ)

noncomputable def m2ToMat (X : M2 ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![cvalToC X.a00, cvalToC X.a01; cvalToC X.a10, cvalToC X.a11]

def fstM2 (X : M2 (DualNumber ℝ)) : M2 ℝ :=
  ⟨⟨X.a00.re.fst, X.a00.im.fst⟩, ⟨X.a01.re.fst, X.a01.im.fst⟩,
   ⟨X.a10.re.fst, X.a10.im.fst⟩, ⟨X.a11.re.fst, X.a11.im.fst⟩⟩

def sndM2 (X : M2 (DualNumber ℝ)) : M2 ℝ :=
  ⟨⟨X.a00.re.snd, X.a00.im.snd⟩, ⟨X.a01.re.snd, X.a01.im.snd⟩,
   ⟨X.a10.re.snd, X.a10.im.snd⟩, ⟨X.a11.re.snd, X.a11.im.snd⟩⟩

lemma m2_jet_mul (X Y : M2 (DualNumber ℝ)) :
    m2ToMat (fstM2 (M2.mul X Y)) = m2ToMat (fstM2 X) * m2ToMat (fstM2 Y) ∧
    m2ToMat (sndM2 (M2.mul X Y)) =
      m2ToMat (fstM2 X) * m2ToMat (sndM2 Y) + m2ToMat (sndM2 X) * m2ToMat (fstM2 Y) := by
  have hfst : ∀ a b : CVal (DualNumber ℝ),
      cvalToC ⟨(CVal.mul a b).re.fst, (CVal.mul a b).im.fst⟩ =
        cvalToC ⟨a.re.fst, a.im.fst⟩ * cvalToC ⟨b.re.fst, b.im.fst⟩ := fun a b => by
    apply Complex.ext <;> simp [cvalToC, CVal.mul] <;> ring
  have hsnd : ∀ a b : CVal (DualNumber ℝ),
      cvalToC ⟨(CVal.mul a b).re.snd, (CVal.mul a b).im.snd⟩ =
        cvalToC ⟨a.re.fst, a.im.fst⟩ * cvalToC ⟨b.re.snd, b.im.snd⟩ +
          cvalToC ⟨a.re.snd, a.im.snd⟩ * cvalToC ⟨b.re.fst, b.im.fst⟩ := fun a b => by
    apply Complex.ext <;> simp [cvalToC, CVal.mul, TrivSqZeroExt.snd_mul] <;> ring
  have hadd : ∀ a b : CVal ℝ, cvalToC (CVal.add a b) = cvalToC a + cvalToC b := fun a b => by
    apply Complex.ext <;> simp [cvalToC, CVal.add]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [m2ToMat, fstM2, M2.mul, Matrix.mul_apply, Fin.sum_univ_two, ← hfst, ← hadd,
        CVal.add]
  · have hpair : ∀ a b c d : CVal (DualNumber ℝ),
        cvalToC ⟨((a.mul b).add (c.mul d)).re.snd, ((a.mul b).add (c.mul d)).im.snd⟩ =
          (cvalToC ⟨a.re.fst, a.im.fst⟩ * cvalToC ⟨b.re.snd, b.im.snd⟩ +
            cvalToC ⟨c.re.fst, c.im.fst⟩ * cvalToC ⟨d.re.snd, d.im.snd⟩) +
          (cvalToC ⟨a.re.snd, a.im.snd⟩ * cvalToC ⟨b.re.fst, b.im.fst⟩ +
            cvalToC ⟨c.re.snd, c.im.snd⟩ * cvalToC ⟨d.re.fst, d.im.fst⟩) :=
      fun a b c d => by
        have h1 : cvalToC ⟨((a.mul b).add (c.mul d)).re.snd,
            ((a.mul b).add (c.mul d)).im.snd⟩ =
            cvalToC ⟨(a.mul b).re.snd, (a.mul b).im.snd⟩ +
              cvalToC ⟨(c.mul d).re.snd, (c.mul d).im.snd⟩ :=
          hadd ⟨(a.mul b).re.snd, (a.mul b).im.snd⟩ ⟨(c.mul d).re.snd, (c.mul d).im.snd⟩
        rw [h1, hsnd, hsnd]; apply Complex.ext <;> simp <;> ring
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [m2ToMat, fstM2, sndM2, M2.mul, Matrix.add_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one]
    · exact hpair X.a00 Y.a00 X.a01 Y.a10
    · exact hpair X.a00 Y.a01 X.a01 Y.a11
    · exact hpair X.a10 Y.a00 X.a11 Y.a10
    · exact hpair X.a10 Y.a01 X.a11 Y.a11

lemma m2_jet_adj (X : M2 (DualNumber ℝ)) :
    m2ToMat (fstM2 (M2.adj X)) = (m2ToMat (fstM2 X)).conjTranspose ∧
    m2ToMat (sndM2 (M2.adj X)) = (m2ToMat (sndM2 X)).conjTranspose := by
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [m2ToMat, fstM2, sndM2, M2.adj, CVal.conj, cvalToC, Matrix.conjTranspose_apply,
      Complex.conj_ofReal])

lemma jet_cocycle_match {G : Type} [Group G] {ρ : G →* SU2}
    {ξ : G → Matrix (Fin 2) (Fin 2) ℂ} (hξ : IsOneCocycle ρ ξ) :
    (∀ (g h : G) (X Y : M2 (DualNumber ℝ)),
      (ρ g).1 = m2ToMat (fstM2 X) → ξ g * (ρ g).1 = m2ToMat (sndM2 X) →
      (ρ h).1 = m2ToMat (fstM2 Y) → ξ h * (ρ h).1 = m2ToMat (sndM2 Y) →
      (ρ (g * h)).1 = m2ToMat (fstM2 (M2.mul X Y)) ∧
        ξ (g * h) * (ρ (g * h)).1 = m2ToMat (sndM2 (M2.mul X Y))) ∧
    (∀ (g : G) (X : M2 (DualNumber ℝ)),
      (ρ g).1 = m2ToMat (fstM2 X) → ξ g * (ρ g).1 = m2ToMat (sndM2 X) →
      (ρ g⁻¹).1 = m2ToMat (fstM2 (M2.adj X)) ∧
        ξ g⁻¹ * (ρ g⁻¹).1 = m2ToMat (sndM2 (M2.adj X))) := by
  refine ⟨fun g h X Y hgX hξX hhY hξY => ?_, fun g X hgX hξX => ?_⟩
  · obtain ⟨h1, h2⟩ := m2_jet_mul X Y
    refine ⟨by rw [map_mul]; change (ρ g).1 * (ρ h).1 = _; rw [h1, hgX, hhY], ?_⟩
    rw [h2, ← hgX, ← hξX, ← hhY, ← hξY, hξ.2, map_mul]
    change (ξ g + (ρ g).1 * ξ h * (ρ g).1.conjTranspose) * ((ρ g).1 * (ρ h).1) = _
    rw [add_mul, Matrix.mul_assoc (ξ g), Matrix.mul_assoc ((ρ g).1 * ξ h),
      ← Matrix.mul_assoc (ρ g).1.conjTranspose, su2_conjTranspose_mul, Matrix.one_mul,
      Matrix.mul_assoc, add_comm]
  · obtain ⟨h1, h2⟩ := m2_jet_adj X
    have hgi : (ρ g⁻¹).1 = (ρ g).1.conjTranspose := by rw [map_inv]; rfl
    refine ⟨by rw [hgi, h1, hgX], ?_⟩
    rw [h2, ← hξX, Matrix.conjTranspose_mul, (hξ.1 g).1, cocycle_inv hξ, adjointAction, hgi,
      Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
      su2_mul_conjTranspose, Matrix.mul_one]

lemma not_twenty_sq_eq_sq {p q : ℤ} (hpq : IsCoprime p q)
    (h : (p : ℝ) ^ 2 = 20 * (q : ℝ) ^ 2) : False := by
  have hZ : p * p = 20 * (q * q) := by
    have : p ^ 2 = 20 * q ^ 2 := by exact_mod_cast h
    linarith
  have hdvd5 : ∀ n : ℤ, (5 : ℤ) ∣ n * n → (5 : ℤ) ∣ n := fun n hn => by
    have hrem : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    have h0 : n * n % 5 = 0 := Int.emod_eq_zero_of_dvd hn
    have hmul : n * n % 5 = (n % 5) * (n % 5) % 5 := Int.mul_emod n n 5
    rcases hrem with h0' | h1 | h2 | h3 | h4
    · exact Int.dvd_of_emod_eq_zero h0'
    · rw [hmul, h1] at h0; omega
    · rw [hmul, h2] at h0; omega
    · rw [hmul, h3] at h0; omega
    · rw [hmul, h4] at h0; omega
  obtain ⟨k, rfl⟩ := hdvd5 p ⟨4 * (q * q), by linarith⟩
  have h5q : (5 : ℤ) ∣ q := hdvd5 q ⟨q * q - k * k, by linarith⟩
  rcases Int.isUnit_iff.mp (hpq.isUnit_of_dvd' ⟨k, rfl⟩ h5q) with h1 | h2 <;> omega

noncomputable def dn (a b : ℝ) : DualNumber ℝ :=
  TrivSqZeroExt.inl a + TrivSqZeroExt.inr b

lemma dn_fst (a b : ℝ) : (dn a b).fst = a := by simp [dn]

lemma dn_snd (a b : ℝ) : (dn a b).snd = b := by simp [dn]

lemma dn_ext {x y : DualNumber ℝ} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  TrivSqZeroExt.ext h1 h2

lemma dn_zero : (0 : DualNumber ℝ) = dn 0 0 :=
  dn_ext (by simp [dn]) (by simp [dn])

lemma dn_one : (1 : DualNumber ℝ) = dn 1 0 :=
  dn_ext (by simp [dn]) (by simp [dn])

lemma dn_ofNat (n : ℕ) : (n : DualNumber ℝ) = dn (n : ℝ) 0 :=
  dn_ext (by simp [dn]) (by simp [dn])

lemma dn_add (a b c d : ℝ) : dn a b + dn c d = dn (a + c) (b + d) :=
  dn_ext (by simp [dn]) (by simp [dn])

lemma dn_neg (a b : ℝ) : -dn a b = dn (-a) (-b) :=
  dn_ext (by simp [dn]) (by simp [dn])

lemma dn_sub (a b c d : ℝ) : dn a b - dn c d = dn (a - c) (b - d) :=
  dn_ext (by simp [dn]) (by simp [dn])

lemma dn_mul (a b c d : ℝ) : dn a b * dn c d = dn (a * c) (a * d + b * c) :=
  dn_ext (by simp [dn]) (by simp [dn])

lemma dn_sq (a b : ℝ) : (dn a b) ^ 2 = dn (a ^ 2) (2 * a * b) := by
  rw [sq, dn_mul]; exact dn_ext (by simp [dn, sq]) (by simp [dn]; ring)

lemma nonabelian_case_finish {p q : ℤ} (hpq : IsCoprime p q)
    {c₁ s₁ c s t dy dt dx : ℝ}
    (hcs : c₁ ^ 2 + s₁ ^ 2 = 1) (hs : 0 < s₁)
    (hc_def : c = 1 - 2 * s₁ ^ 2) (hs_def : s = 1 + 4 * s₁ ^ 2)
    (hc_ge : -1 ≤ c) (hc_le : c ≤ -1 / 2)
    (h2ts_sq : (2 * t - s) ^ 2 = (2 * c + 1) * (2 * c - 3))
    (hP1 : (2 * t - s) * dt + (1 - t) * (8 * c₁ * s₁ * dy) = 0)
    (hdx_re : 2 * c₁ * s₁ * (2 * t - s) * dx = -4 * (4 * c - 1) * c₁ * s₁ * dy)
    (hdx_im : (2 * c ^ 2 - c - 2) * dx =
      -2 * c * (2 * t - s) * dy - 2 * c₁ * s₁ * (2 * dt - 8 * c₁ * s₁ * dy))
    (hslope : (p : ℝ) * dy + (q : ℝ) * dx = 0)
    {μ lam : ℂ}
    (hμ_def : μ = (c₁ : ℂ) + Complex.I * (s₁ : ℂ))
    (hlam_def : lam = ((2 * c ^ 2 - c - 2 : ℝ) : ℂ) +
      Complex.I * ((-2 * c₁ * s₁ * (2 * t - s) : ℝ) : ℂ))
    (hμ : μ * star μ = 1) (hlam : lam * star lam = 1)
    (hml : μ ^ p * lam ^ q = 1) : dy = 0 ∧ dt = 0 := by
  let ds : ℝ := 8 * c₁ * s₁ * dy
  change (2 * t - s) * dt + (1 - t) * ds = 0 at hP1
  change (2 * c ^ 2 - c - 2) * dx =
    -2 * c * (2 * t - s) * dy - 2 * c₁ * s₁ * (2 * dt - ds) at hdx_im
  rcases eq_or_lt_of_le hc_le with hcmh | hclt
  · have h2ts : 2 * t - s = 0 := sq_eq_zero_iff.mp (by rw [h2ts_sq, hcmh]; norm_num)
    have ht2 : t = 2 := by
      have : s = 3 - 2 * c := by rw [hs_def, hc_def]; ring
      linarith
    have hds0 : ds = 0 := by rw [h2ts, ht2] at hP1; linarith
    have hcs_ne : c₁ * s₁ ≠ 0 := by
      have hc12 : c₁ ^ 2 = 1 / 4 := by linarith
      exact mul_ne_zero (fun h => by simp [h] at hc12) (ne_of_gt hs)
    have hdy0 : dy = 0 := by
      have : (8 * (c₁ * s₁)) * dy = 0 := by simp only [ds] at hds0; linarith
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hcs_ne)
    have hq0 : q ≠ 0 := by
      rintro rfl
      have hpu : IsUnit p := isCoprime_zero_right.mp hpq
      rcases Int.isUnit_iff.mp hpu with rfl | rfl
      · simp only [zpow_one, zpow_zero, mul_one] at hml
        have him := congrArg Complex.im hml
        rw [hμ_def] at him; simp at him; linarith
      · simp only [zpow_neg_one, zpow_zero, mul_one, inv_eq_one] at hml
        have him := congrArg Complex.im hml
        rw [hμ_def] at him; simp at him; linarith
    have hdx0 : dx = 0 := by
      rw [hdy0, mul_zero, zero_add] at hslope
      exact (mul_eq_zero.mp hslope).resolve_left (Int.cast_ne_zero.mpr hq0)
    rw [hcmh, hdy0, hds0, hdx0] at hdx_im
    have : (4 * (c₁ * s₁)) * dt = 0 := by linarith
    exact ⟨hdy0, (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hcs_ne)⟩
  · rcases eq_or_lt_of_le hc_ge with hcm1 | hcgt
    · have hc10 : c₁ = 0 := sq_eq_zero_iff.mp (by linarith)
      have hsq5 : (2 * t - s) ^ 2 = 5 := by rw [h2ts_sq, ← hcm1]; norm_num
      have h2ts_ne : 2 * t - s ≠ 0 := fun h => by rw [h] at hsq5; norm_num at hsq5
      have hdx_eq : dx = 2 * (2 * t - s) * dy := by
        rw [← hcm1, hc10] at hdx_im; linarith
      have hdy0 : dy = 0 := by
        by_contra hdy_ne
        rw [hdx_eq] at hslope
        have hlin : (p : ℝ) = -2 * (q : ℝ) * (2 * t - s) := by
          have : ((p : ℝ) + 2 * (q : ℝ) * (2 * t - s)) * dy = 0 := by linarith
          linarith [(mul_eq_zero.mp this).resolve_right hdy_ne]
        have h20eq : (p : ℝ) ^ 2 = 20 * (q : ℝ) ^ 2 := by
          calc (p : ℝ) ^ 2 = 4 * (q : ℝ) ^ 2 * (2 * t - s) ^ 2 := by rw [hlin]; ring
            _ = 20 * (q : ℝ) ^ 2 := by rw [hsq5]; ring
        exact not_twenty_sq_eq_sq hpq h20eq
      have hds0 : ds = 0 := by simp [ds, hdy0]
      rw [hds0, mul_zero, add_zero] at hP1
      exact ⟨hdy0, (mul_eq_zero.mp hP1).resolve_left h2ts_ne⟩
    · have h2ts_pos : 0 < (2 * c + 1) * (2 * c - 3) :=
        mul_pos_of_neg_of_neg (by linarith) (by linarith)
      have h2ts_ne : 2 * t - s ≠ 0 := fun h => by rw [h] at h2ts_sq; linarith
      have hcs_ne : c₁ * s₁ ≠ 0 := by
        have hc12 : 0 < c₁ ^ 2 := by linarith
        exact mul_ne_zero (fun h => by simp [h] at hc12) (ne_of_gt hs)
      have hrel_dx : (2 * t - s) * dx = -2 * (4 * c - 1) * dy := by
        have : (2 * (c₁ * s₁)) * ((2 * t - s) * dx + 2 * (4 * c - 1) * dy) = 0 := by
          linarith [hdx_re]
        linarith [(mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hcs_ne)]
      by_cases hdy0 : dy = 0
      · have hds0 : ds = 0 := by simp [ds, hdy0]
        rw [hds0, mul_zero, add_zero] at hP1
        exact ⟨hdy0, (mul_eq_zero.mp hP1).resolve_left h2ts_ne⟩
      · exfalso
        have hpq_rel : (p : ℝ) * (2 * t - s) = 2 * (q : ℝ) * (4 * c - 1) := by
          have : ((p : ℝ) * (2 * t - s) - 2 * (q : ℝ) * (4 * c - 1)) * dy = 0 := by
            linear_combination (2 * t - s) * hslope - (q : ℝ) * hrel_dx
          linarith [(mul_eq_zero.mp this).resolve_right hdy0]
        have hpq_sq : (p : ℝ) ^ 2 * ((2 * c + 1) * (2 * c - 3)) =
            4 * (q : ℝ) ^ 2 * (4 * c - 1) ^ 2 := by
          calc (p : ℝ) ^ 2 * ((2 * c + 1) * (2 * c - 3))
              = ((p : ℝ) * (2 * t - s)) ^ 2 := by rw [← h2ts_sq]; ring
            _ = 4 * (q : ℝ) ^ 2 * (4 * c - 1) ^ 2 := by rw [hpq_rel]; ring
        have hq_ne : q ≠ 0 := by
          rintro rfl
          have hp20 : (p : ℝ) ^ 2 * ((2 * c + 1) * (2 * c - 3)) = 0 := by
            simpa using hpq_sq
          have hp0 : p = 0 :=
            Int.cast_eq_zero.mp
              (sq_eq_zero_iff.mp ((mul_eq_zero.mp hp20).resolve_right (ne_of_gt h2ts_pos)))
          subst hp0; exact not_isCoprime_zero_zero hpq
        have hgap : 20 * ((2 * c + 1) * (2 * c - 3)) < 4 * (4 * c - 1) ^ 2 := by
          have hpos : 0 < 16 * (1 + c) * (4 - c) :=
            mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
          linarith [show 4 * (4 * c - 1) ^ 2 - 20 * ((2 * c + 1) * (2 * c - 3)) =
            16 * (1 + c) * (4 - c) by ring]
        have h20R : 20 * (q : ℝ) ^ 2 < (p : ℝ) ^ 2 := by
          have hq2 : 0 < (q : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hq_ne)
          have hmul : 20 * (q : ℝ) ^ 2 * ((2 * c + 1) * (2 * c - 3)) <
              (p : ℝ) ^ 2 * ((2 * c + 1) * (2 * c - 3)) := by
            rw [hpq_sq]
            calc 20 * (q : ℝ) ^ 2 * ((2 * c + 1) * (2 * c - 3))
                = (q : ℝ) ^ 2 * (20 * ((2 * c + 1) * (2 * c - 3))) := by ring
              _ < (q : ℝ) ^ 2 * (4 * (4 * c - 1) ^ 2) := mul_lt_mul_of_pos_left hgap hq2
              _ = 4 * (q : ℝ) ^ 2 * (4 * c - 1) ^ 2 := by ring
          exact lt_of_mul_lt_mul_right hmul (le_of_lt h2ts_pos)
        let P : ℕ := p.natAbs
        let Q : ℕ := q.natAbs
        have hPR : (P : ℝ) ^ 2 = (p : ℝ) ^ 2 := by exact_mod_cast Int.natAbs_sq p
        have hQR : (Q : ℝ) ^ 2 = (q : ℝ) ^ 2 := by exact_mod_cast Int.natAbs_sq q
        have h20N : 20 * Q ^ 2 < P ^ 2 := by
          exact_mod_cast (show (20 : ℝ) * (Q : ℝ) ^ 2 < (P : ℝ) ^ 2 by linarith)
        have hQpos : 0 < Q := Int.natAbs_pos.mpr hq_ne
        obtain ⟨a, b, hab⟩ := hpq
        have hPQ : Nat.Coprime P Q := by
          apply Nat.coprime_of_dvd'
          intro k _ hkP hkQ
          have hkp : (k : ℤ) ∣ p := Int.natCast_dvd.mpr hkP
          have hkq : (k : ℤ) ∣ q := Int.natCast_dvd.mpr hkQ
          have hk1 : (k : ℤ) ∣ 1 := hab ▸ dvd_add (dvd_mul_of_dvd_right hkp a)
            (dvd_mul_of_dvd_right hkq b)
          exact Int.ofNat_dvd.mp hk1
        have h4Q : 4 * Q < P := four_mul_lt_of_twenty hQpos h20N
        let z : ℂ := μ ^ b * lam ^ (-a)
        have hμ0 : μ ≠ 0 := fun h => by simp [h] at hμ
        have hlam0 : lam ≠ 0 := fun h => by simp [h] at hlam
        have hz0 : z ≠ 0 := mul_ne_zero (zpow_ne_zero _ hμ0) (zpow_ne_zero _ hlam0)
        have hlam_p : lam ^ (-q) = μ ^ p := by
          rw [zpow_neg]; exact (eq_inv_of_mul_eq_one_left hml).symm
        have hμ_q : μ ^ (-p) = lam ^ q := by
          rw [zpow_neg]; exact (eq_inv_of_mul_eq_one_right hml).symm
        have hzq : z ^ q = μ := by
          calc z ^ q = μ ^ (b * q) * (lam ^ (-q)) ^ a := by
                simp only [z, mul_zpow, ← zpow_mul]; congr 2; ring
            _ = μ ^ (a * p + b * q) := by
                rw [hlam_p, ← zpow_mul, ← zpow_add₀ hμ0]; congr 1; ring
            _ = μ := by rw [hab, zpow_one]
        have hzp : z ^ p = lam⁻¹ := by
          calc z ^ p = (μ ^ (-p)) ^ (-b) * lam ^ (-a * p) := by
                simp only [z, mul_zpow, ← zpow_mul]; congr 2; ring
            _ = lam ^ (-(a * p + b * q)) := by
                rw [hμ_q, ← zpow_mul, ← zpow_add₀ hlam0]; congr 1; ring
            _ = lam⁻¹ := by rw [hab, zpow_neg_one]
        have hsym_add : ∀ n : ℤ,
            z ^ n.natAbs + (z ^ n.natAbs)⁻¹ = z ^ n + (z ^ n)⁻¹ := fun n => by
          rcases Int.natAbs_eq n with hn | hn
          · have hn' : n = (n.natAbs : ℤ) := hn
            conv_rhs => rw [hn']
            simp only [zpow_natCast]
          · have hn' : n = -(n.natAbs : ℤ) := hn
            conv_rhs => rw [hn']
            rw [zpow_neg, zpow_natCast, inv_inv, add_comm]
        have hsym_sub : ∀ n : ℤ,
            (n.natAbs : ℂ) * (z ^ n.natAbs - (z ^ n.natAbs)⁻¹) =
              (n : ℂ) * (z ^ n - (z ^ n)⁻¹) := fun n => by
          rcases Int.natAbs_eq n with hn | hn
          · have hn' : n = (n.natAbs : ℤ) := hn
            conv_rhs => rw [hn']
            simp only [zpow_natCast, Int.cast_natCast]
          · have hn' : n = -(n.natAbs : ℤ) := hn
            conv_rhs => rw [hn']
            rw [zpow_neg, zpow_natCast, inv_inv, Int.cast_neg, Int.cast_natCast]; ring
        have hμi : μ⁻¹ = star μ := (eq_inv_of_mul_eq_one_right hμ).symm
        have hlami : lam⁻¹ = star lam := (eq_inv_of_mul_eq_one_right hlam).symm
        have hμs : star μ = (c₁ : ℂ) - Complex.I * (s₁ : ℂ) := by
          rw [hμ_def]; exact star_add_im c₁ s₁
        have hlams : star lam = ((2 * c ^ 2 - c - 2 : ℝ) : ℂ) -
            Complex.I * ((-2 * c₁ * s₁ * (2 * t - s) : ℝ) : ℂ) := by
          rw [hlam_def]; exact star_add_im _ _
        have hz2Q_add : z ^ (2 * Q) + (z ^ (2 * Q))⁻¹ = 2 * (c : ℂ) := by
          have h := hsym_add (2 * q)
          have habs : (2 * q).natAbs = 2 * Q := by simp [Q, Int.natAbs_mul]
          have hμ2 : μ ^ (2 : ℤ) = μ ^ (2 : ℕ) := rfl
          have hμ2i : (μ ^ (2 : ℕ))⁻¹ = (star μ) ^ (2 : ℕ) := by rw [← inv_pow, hμi]
          rw [habs, mul_comm 2 q, zpow_mul, hzq, hμ2, hμ2i] at h
          rw [h, hμs, hμ_def, hc_def]
          have hC : (c₁ : ℂ) ^ 2 + (s₁ : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
          calc ((c₁ : ℂ) + Complex.I * (s₁ : ℂ)) ^ 2 +
                ((c₁ : ℂ) - Complex.I * (s₁ : ℂ)) ^ 2
              = 2 * ((c₁ : ℂ) ^ 2 + Complex.I ^ 2 * (s₁ : ℂ) ^ 2) := by ring
            _ = 2 * ((c₁ : ℂ) ^ 2 + (s₁ : ℂ) ^ 2 - 2 * (s₁ : ℂ) ^ 2) := by
              rw [Complex.I_sq]; ring
            _ = 2 * ((1 - 2 * s₁ ^ 2 : ℝ) : ℂ) := by rw [hC]; push_cast; ring
        have hz4Q_add : z ^ (4 * Q) + (z ^ (4 * Q))⁻¹ = 4 * (c : ℂ) ^ 2 - 2 := by
          have h4 : z ^ (4 * Q) = (z ^ (2 * Q)) ^ 2 := by rw [← pow_mul]; congr 1; omega
          have huu : z ^ (2 * Q) * (z ^ (2 * Q))⁻¹ = 1 :=
            mul_inv_cancel₀ (pow_ne_zero _ hz0)
          calc z ^ (4 * Q) + (z ^ (4 * Q))⁻¹
              = (z ^ (2 * Q) + (z ^ (2 * Q))⁻¹) ^ 2 -
                  2 * (z ^ (2 * Q) * (z ^ (2 * Q))⁻¹) := by
                rw [h4, ← inv_pow]; ring
            _ = 4 * (c : ℂ) ^ 2 - 2 := by rw [hz2Q_add, huu]; ring
        have hzP_add : z ^ P + (z ^ P)⁻¹ = 2 * (2 * (c : ℂ) ^ 2 - (c : ℂ) - 2) := by
          rw [hsym_add p, hzp, inv_inv, hlami, hlams, hlam_def]; push_cast; ring
        have hz_root : (marchePoly P Q).IsRoot z := by
          change (marchePoly P Q).eval z = 0
          rw [laurent_eval h4Q hz0, hzP_add, hz2Q_add, hz4Q_add]; ring
        have hμ2_sub : μ ^ 2 - (μ ^ 2)⁻¹ = Complex.I * (4 * (c₁ : ℂ) * (s₁ : ℂ)) := by
          rw [← inv_pow, hμi, hμs, hμ_def]; ring
        have hlam_sub : lam⁻¹ - lam =
            Complex.I * (4 * (c₁ : ℂ) * (s₁ : ℂ) * (2 * (t : ℂ) - (s : ℂ))) := by
          rw [hlami, hlams, hlam_def]; push_cast; ring
        have hz_droot : (Polynomial.derivative (marchePoly P Q)).IsRoot z := by
          change (Polynomial.derivative (marchePoly P Q)).eval z = 0
          have hld := laurent_deriv h4Q hz0
          have he0 : (marchePoly P Q).eval z = 0 := hz_root
          rw [he0, mul_zero, sub_zero] at hld
          have h1 : (P : ℂ) * (z ^ P - (z ^ P)⁻¹) = (p : ℂ) * (lam⁻¹ - lam) := by
            simpa [P, hzp] using hsym_sub p
          have h2 : 2 * (Q : ℂ) * (z ^ (2 * Q) - (z ^ (2 * Q))⁻¹) =
              2 * (q : ℂ) * (μ ^ 2 - (μ ^ 2)⁻¹) := by
            have h := hsym_sub (2 * q)
            have habs : (2 * q).natAbs = 2 * Q := by simp [Q, Int.natAbs_mul]
            rw [habs, mul_comm 2 q, zpow_mul, hzq, zpow_two] at h
            push_cast at h; linear_combination h
          have h3 : 4 * (Q : ℂ) * (z ^ (4 * Q) - (z ^ (4 * Q))⁻¹) =
              8 * (q : ℂ) * (c : ℂ) * (μ ^ 2 - (μ ^ 2)⁻¹) := by
            have h4 : z ^ (4 * Q) = (z ^ (2 * Q)) ^ 2 := by rw [← pow_mul]; congr 1; omega
            have hfac : z ^ (4 * Q) - (z ^ (4 * Q))⁻¹ =
                (z ^ (2 * Q) + (z ^ (2 * Q))⁻¹) * (z ^ (2 * Q) - (z ^ (2 * Q))⁻¹) := by
              rw [h4, ← inv_pow]; ring
            rw [hfac, hz2Q_add]
            linear_combination 4 * (c : ℂ) * h2
          have hpqC : (p : ℂ) * (2 * (t : ℂ) - (s : ℂ)) =
              2 * (q : ℂ) * (4 * (c : ℂ) - 1) := by exact_mod_cast hpq_rel
          have hrhs : (P : ℂ) * (z ^ P - (z ^ P)⁻¹) +
              2 * (Q : ℂ) * (z ^ (2 * Q) - (z ^ (2 * Q))⁻¹) -
              4 * (Q : ℂ) * (z ^ (4 * Q) - (z ^ (4 * Q))⁻¹) = 0 := by
            rw [h1, h2, h3, hlam_sub, hμ2_sub]
            linear_combination Complex.I * 4 * (c₁ : ℂ) * (s₁ : ℂ) * hpqC
          rw [hrhs, mul_zero] at hld
          exact (mul_eq_zero.mp hld).resolve_left hz0
        have h2c : 2 * c = (z ^ (2 * Q) + (z ^ (2 * Q))⁻¹).re := by rw [hz2Q_add]; simp
        have hpm1 : ∀ w : ℂ, w ^ 2 = 1 ∨ w ^ 2 = -1 →
            (w ^ (2 * Q) + (w ^ (2 * Q))⁻¹).re = 2 ∨
              (w ^ (2 * Q) + (w ^ (2 * Q))⁻¹).re = -2 := by
          intro w hw
          rw [pow_mul]
          rcases hw with h1 | hm1
          · left; rw [h1, one_pow]; norm_num
          · rw [hm1]
            rcases Nat.even_or_odd Q with he | ho
            · left; rw [he.neg_one_pow]; norm_num
            · right; rw [ho.neg_one_pow]; norm_num
        have hz_sq : z ^ 2 = 1 ∨ z ^ 2 = -1 := by
          rcases marchePoly_simple_roots P Q hPQ hQpos h20N z hz_root hz_droot with
            ⟨_, hz1⟩ | ⟨_, hz1 | hz1⟩
          · left; rw [hz1]; norm_num
          · right; rw [hz1]; exact Complex.I_sq
          · right; rw [hz1]; simp [Complex.I_sq]
        rcases hpm1 z hz_sq with hpos | hneg <;> linarith

lemma nonabelian_case {p q : ℤ} (hpq : IsCoprime p q)
    (ρ : FigureEightFillingGroup p q →* SU2)
    {c₁ s₁ u r : ℝ} (hcs : c₁ ^ 2 + s₁ ^ 2 = 1) (hs : 0 < s₁)
    (hr : 0 < r) (hur : u ^ 2 + r ^ 2 = s₁ ^ 2)
    (hA : ρ (genA p q) = diagSU2 c₁ s₁ hcs)
    (hB : (ρ (genB p q)).1 =
      !![(c₁ : ℂ) + Complex.I * (u : ℂ), -(r : ℂ);
         (r : ℂ), (c₁ : ℂ) - Complex.I * (u : ℂ)]) :
    HasZeroAdjointH1 ρ := by
  intro ξ hξ
  let μ : ℂ := (c₁ : ℂ) + Complex.I * (s₁ : ℂ)
  have hμ : μ * star μ = 1 := norm_mul_star c₁ s₁ hcs
  have hAmat : (ρ (genA p q)).1 = !![μ, 0; 0, star μ] := by
    rw [hA]; ext i j; fin_cases i <;> fin_cases j <;> simp [diagSU2, su2Of, μ]
  have hμ2 : μ ^ 2 - 1 ≠ 0 := fun h0 => by
    have : (μ - 1) * (μ + 1) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp this with h1 | hm1
    · have := congrArg Complex.im (sub_eq_zero.mp h1); simp [μ] at this; linarith
    · have := congrArg Complex.im (eq_neg_of_add_eq_zero_left hm1); simp [μ] at this; linarith
  obtain ⟨dy, za, hξa⟩ := (lieSU2_iff (ξ (genA p q))).mp (hξ.1 _)
  let z₀ : ℂ := za / (μ ^ 2 - 1)
  let X₁ : Matrix (Fin 2) (Fin 2) ℂ := !![0, z₀; -star z₀, 0]
  have hX₁ : IsInLieSU2 X₁ := (lieSU2_iff X₁).mpr ⟨0, z₀, by simp [X₁]⟩
  let η₁ := fun g => ξ g - (adjointAction (ρ g) X₁ - X₁)
  have hη₁ : IsOneCocycle ρ η₁ := cocycle_sub_coboundary ρ hξ hX₁
  have hη₁a : η₁ (genA p q) = !![Complex.I * (dy : ℂ), 0; 0, -Complex.I * (dy : ℂ)] := by
    have htz : μ * z₀ * μ - z₀ = za := by
      calc μ * z₀ * μ - z₀ = (μ ^ 2 - 1) * (za / (μ ^ 2 - 1)) := by ring
        _ = za := mul_div_cancel₀ za hμ2
    have htzs : -(star μ * star z₀ * star μ) + star z₀ = -star za := by
      have := congrArg star htz; simp only [star_sub, star_mul] at this
      linear_combination -this
    simp only [η₁, hξa, adjointAction, hAmat, X₁]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.zero_eta, Fin.mk_one,
        mul_zero, zero_mul, add_zero, zero_add, star_zero, star_star, sub_zero]
    · linear_combination -htz
    · linear_combination -htzs
  let a₀ : ℝ := ((η₁ (genB p q) * (ρ (genB p q)).1) 0 1).im / (2 * r)
  let X₂ : Matrix (Fin 2) (Fin 2) ℂ :=
    !![Complex.I * (a₀ : ℂ), 0; 0, -Complex.I * (a₀ : ℂ)]
  have hX₂ : IsInLieSU2 X₂ := (lieSU2_iff X₂).mpr ⟨a₀, 0, by simp [X₂]⟩
  let η := fun g => η₁ g - (adjointAction (ρ g) X₂ - X₂)
  have hη : IsOneCocycle ρ η := cocycle_sub_coboundary ρ hη₁ hX₂
  have hηa : η (genA p q) = !![Complex.I * (dy : ℂ), 0; 0, -Complex.I * (dy : ℂ)] := by
    have hadj : adjointAction (ρ (genA p q)) X₂ = X₂ := by
      simp only [adjointAction, hAmat, X₂]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Fin.zero_eta, Fin.mk_one,
          mul_zero, zero_mul, add_zero, zero_add, star_zero, star_star]
      · linear_combination Complex.I * (a₀ : ℂ) * hμ
      · linear_combination -Complex.I * (a₀ : ℂ) * hμ
    simp [η, hadj, hη₁a]
  let B₁ : Matrix (Fin 2) (Fin 2) ℂ := η (genB p q) * (ρ (genB p q)).1
  have hB₁_01_im : (B₁ 0 1).im = 0 := by
    have hsub : B₁ = η₁ (genB p q) * (ρ (genB p q)).1 -
        ((ρ (genB p q)).1 * X₂ - X₂ * (ρ (genB p q)).1) := by
      simp only [B₁, η, adjointAction, sub_mul, Matrix.mul_assoc,
        su2_conjTranspose_mul, Matrix.mul_one]
    have hcomm : (((ρ (genB p q)).1 * X₂ - X₂ * (ρ (genB p q)).1) 0 1).im = 2 * r * a₀ := by
      simp [hB, X₂]; ring
    rw [hsub, Matrix.sub_apply, Complex.sub_im, hcomm]
    have hr0 : (2 * r : ℝ) ≠ 0 := by linarith
    simp only [a₀]; field_simp; ring
  obtain ⟨kb, zb, hηb_form⟩ := (lieSU2_iff (η (genB p q))).mp (hη.1 _)
  let db : ℝ := (B₁ 0 0).re
  let du : ℝ := (B₁ 0 0).im
  let dr : ℝ := -(B₁ 0 1).re
  have hB₁_eq : B₁ =
      !![(db : ℂ) + Complex.I * (du : ℂ), -(dr : ℂ);
         (dr : ℂ), (db : ℂ) - Complex.I * (du : ℂ)] := by
    have h11 : B₁ 1 1 = star (B₁ 0 0) := by
      simp only [B₁, hηb_form, hB, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        star_add, star_mul, Complex.star_def,
        Complex.conj_I, Complex.conj_ofReal]
      ring
    have h10 : B₁ 1 0 = -star (B₁ 0 1) := by
      simp only [B₁, hηb_form, hB, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        star_add, star_sub, star_mul, star_neg, Complex.star_def,
        Complex.conj_I, Complex.conj_ofReal]
      ring
    have h00 : B₁ 0 0 = (db : ℂ) + Complex.I * (du : ℂ) := by apply Complex.ext <;> simp [db, du]
    have h01 : B₁ 0 1 = -(dr : ℂ) := by apply Complex.ext <;> simp [dr, hB₁_01_im]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11, sub_eq_add_neg]
  have hdb : db = -s₁ * dy := by
    have hrel := congrArg η (filling_rel1 p q)
    rw [hη.2, hη.2] at hrel
    have hBconj : (ρ (genB p q)).1 =
        (ρ (wordW p q)).1.conjTranspose * (ρ (genA p q)).1 * (ρ (wordW p q)).1 := by
      have this : (ρ (genA p q)).1 * (ρ (wordW p q)).1 = (ρ (wordW p q)).1 * (ρ (genB p q)).1 := by
        have h : ρ (genA p q) * ρ (wordW p q) = ρ (wordW p q) * ρ (genB p q) := by
          simpa only [map_mul] using congrArg ρ (filling_rel1 p q)
        exact congrArg Subtype.val h
      calc (ρ (genB p q)).1
            = (ρ (wordW p q)).1.conjTranspose * ((ρ (wordW p q)).1 * (ρ (genB p q)).1) := by
              rw [← Matrix.mul_assoc, su2_conjTranspose_mul, Matrix.one_mul]
          _ = (ρ (wordW p q)).1.conjTranspose * (ρ (genA p q)).1 * (ρ (wordW p q)).1 := by
              rw [← this, Matrix.mul_assoc]
    have htr : B₁.trace = (η (genA p q) * (ρ (genA p q)).1).trace := by
      let W₀ := (ρ (wordW p q)).1
      have hWW1 : W₀.conjTranspose * W₀ = 1 := su2_conjTranspose_mul _
      have hWW2 : W₀ * W₀.conjTranspose = 1 := su2_mul_conjTranspose _
      have hsub : W₀ * η (genB p q) * W₀.conjTranspose =
          η (genA p q) + adjointAction (ρ (genA p q)) (η (wordW p q)) - η (wordW p q) := by
        have hrel' : η (genA p q) + adjointAction (ρ (genA p q)) (η (wordW p q)) =
            η (wordW p q) + W₀ * η (genB p q) * W₀.conjTranspose := by
          have _ := hrel
          have h := congrArg η (filling_rel1 p q)
          rw [hη.2 (genA p q) (wordW p q), hη.2 (wordW p q) (genB p q)] at h
          exact h
        rw [eq_sub_iff_add_eq, add_comm]; exact hrel'.symm
      have h1 : η (genB p q) = W₀.conjTranspose *
          (η (genA p q) + adjointAction (ρ (genA p q)) (η (wordW p q)) - η (wordW p q)) * W₀ := by
        rw [← hsub]
        calc η (genB p q) = (W₀.conjTranspose * W₀) * η (genB p q) * (W₀.conjTranspose * W₀) := by
              rw [hWW1, Matrix.one_mul, Matrix.mul_one]
          _ = W₀.conjTranspose * (W₀ * η (genB p q) * W₀.conjTranspose) * W₀ := by
              simp only [Matrix.mul_assoc]
      change (η (genB p q) * (ρ (genB p q)).1).trace = _
      rw [h1, hBconj]
      have hassoc : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
          (W₀.conjTranspose * X * W₀ * (W₀.conjTranspose * Y * W₀)).trace = (X * Y).trace := by
        intro X Y
        have heq : W₀.conjTranspose * X * W₀ * (W₀.conjTranspose * Y * W₀) =
            W₀.conjTranspose * (X * Y) * W₀ := by
          calc W₀.conjTranspose * X * W₀ * (W₀.conjTranspose * Y * W₀)
              = W₀.conjTranspose * X * (W₀ * W₀.conjTranspose) * Y * W₀ := by
                simp only [Matrix.mul_assoc]
            _ = W₀.conjTranspose * (X * Y) * W₀ := by
                rw [hWW2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        rw [heq, Matrix.trace_mul_cycle, hWW2, Matrix.one_mul]
      rw [hassoc, sub_mul, add_mul, Matrix.trace_sub, Matrix.trace_add]
      have hcancel : (adjointAction (ρ (genA p q)) (η (wordW p q)) * (ρ (genA p q)).1).trace =
          (η (wordW p q) * (ρ (genA p q)).1).trace := by
        simp only [adjointAction, Matrix.mul_assoc, su2_conjTranspose_mul, Matrix.mul_one]
        exact Matrix.trace_mul_comm _ _
      rw [hcancel]; ring
    have := congrArg Complex.re htr
    simp [hB₁_eq, hηa, hAmat, μ, Matrix.trace, Fin.sum_univ_two] at this
    linarith
  have hlin_ur : u * du + r * dr = c₁ * s₁ * dy := by
    have hsk : B₁.conjTranspose * (ρ (genB p q)).1 + (ρ (genB p q)).1.conjTranspose * B₁ = 0 := by
      simp only [B₁, Matrix.conjTranspose_mul, (hη.1 _).1, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_assoc, neg_add_cancel]
    have := congrArg Complex.re (congrFun (congrFun hsk 0) 0)
    simp [hB₁_eq, hB, hdb, Matrix.mul_apply, Fin.sum_univ_two] at this
    nlinarith
  let cD : DualNumber ℝ := dn c₁ (-s₁ * dy)
  let sD₁ : DualNumber ℝ := dn s₁ (c₁ * dy)
  let uD : DualNumber ℝ := dn u du
  let rD : DualNumber ℝ := dn r dr
  have hcsD : cD ^ 2 + sD₁ ^ 2 = 1 := by
    simp only [cD, sD₁, dn_sq, dn_add, dn_one]
    exact dn_ext (by simp [dn, hcs]) (by simp [dn]; ring)
  have hurD : uD ^ 2 + rD ^ 2 = sD₁ ^ 2 := by
    simp only [uD, rD, sD₁, dn_sq, dn_add]
    exact dn_ext (by simp [dn, hur]) (by simp [dn]; linarith)
  let AD : M2 (DualNumber ℝ) := M2.matA cD sD₁
  let BD : M2 (DualNumber ℝ) := M2.matB cD uD rD
  have hA_jet : (ρ (genA p q)).1 = m2ToMat (fstM2 AD) ∧
      η (genA p q) * (ρ (genA p q)).1 = m2ToMat (sndM2 AD) := by
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [hAmat, μ, AD, M2.matA, fstM2, m2ToMat, cvalToC, cD, sD₁,
          dn_neg, dn_fst, dn_zero]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [hηa, hAmat, μ, AD, M2.matA, sndM2, m2ToMat, cvalToC, cD, sD₁,
          dn_neg, dn_snd, dn_zero, Matrix.mul_apply, Fin.sum_univ_two] <;>
        (apply Complex.ext <;> simp <;> ring)
  have hB_jet : (ρ (genB p q)).1 = m2ToMat (fstM2 BD) ∧
      η (genB p q) * (ρ (genB p q)).1 = m2ToMat (sndM2 BD) := by
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [hB, BD, M2.matB, fstM2, m2ToMat, cvalToC, cD, uD, rD,
          dn_neg, dn_fst, sub_eq_add_neg]
    · change B₁ = _
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hB₁_eq, hdb, BD, M2.matB, sndM2, m2ToMat, cvalToC, cD, uD, rD,
          dn_neg, dn_snd, sub_eq_add_neg]
  obtain ⟨jmul_raw, jinv_raw⟩ := jet_cocycle_match hη
  let jmul : ∀ {g h : FigureEightFillingGroup p q} {X Y : M2 (DualNumber ℝ)},
      ((ρ g).1 = m2ToMat (fstM2 X) ∧ η g * (ρ g).1 = m2ToMat (sndM2 X)) →
      ((ρ h).1 = m2ToMat (fstM2 Y) ∧ η h * (ρ h).1 = m2ToMat (sndM2 Y)) →
      (ρ (g * h)).1 = m2ToMat (fstM2 (M2.mul X Y)) ∧
        η (g * h) * (ρ (g * h)).1 = m2ToMat (sndM2 (M2.mul X Y)) :=
    fun hX hY => jmul_raw _ _ _ _ hX.1 hX.2 hY.1 hY.2
  let jinv : ∀ {g : FigureEightFillingGroup p q} {X : M2 (DualNumber ℝ)},
      ((ρ g).1 = m2ToMat (fstM2 X) ∧ η g * (ρ g).1 = m2ToMat (sndM2 X)) →
      (ρ g⁻¹).1 = m2ToMat (fstM2 (M2.adj X)) ∧
        η g⁻¹ * (ρ g⁻¹).1 = m2ToMat (sndM2 (M2.adj X)) :=
    fun hX => jinv_raw _ _ hX.1 hX.2
  have hBi := jinv hB_jet
  have hAi := jinv hA_jet
  have hW_jet : (ρ (wordW p q)).1 = m2ToMat (fstM2 (M2.matW cD sD₁ uD rD)) ∧
      η (wordW p q) * (ρ (wordW p q)).1 = m2ToMat (sndM2 (M2.matW cD sD₁ uD rD)) :=
    jmul (jmul (jmul hBi hA_jet) hB_jet) hAi
  have hAW_jet := jmul hA_jet hW_jet
  have hWB_jet := jmul hW_jet hB_jet
  have hrel0 : (ρ (genA p q * wordW p q)).1 = (ρ (wordW p q * genB p q)).1 :=
    congrArg Subtype.val (congrArg ρ (filling_rel1 p q))
  have hrel1 : η (genA p q * wordW p q) * (ρ (genA p q * wordW p q)).1 =
      η (wordW p q * genB p q) * (ρ (wordW p q * genB p q)).1 := by
    rw [filling_rel1 p q]
  let sD : DualNumber ℝ := 1 + 4 * sD₁ ^ 2
  let tD : DualNumber ℝ := 2 * sD₁ * (sD₁ - uD)
  let PD : DualNumber ℝ := tD ^ 2 - sD * tD + sD
  let s : ℝ := 1 + 4 * s₁ ^ 2
  let t : ℝ := 2 * s₁ * (s₁ - u)
  let ds : ℝ := 8 * c₁ * s₁ * dy
  let dt : ℝ := 2 * c₁ * (2 * s₁ - u) * dy - 2 * s₁ * du
  have hdt_eq : dt = 2 * c₁ * (2 * s₁ - u) * dy - 2 * s₁ * du := rfl
  have h2dn : (2 : DualNumber ℝ) = dn 2 0 := dn_ofNat 2
  have h4dn : (4 : DualNumber ℝ) = dn 4 0 := dn_ofNat 4
  have hsD_eq : sD = dn s ds := by
    simp only [sD, sD₁, dn_one, h4dn, dn_sq, dn_mul, dn_add]
    exact dn_ext (by simp [dn, s]) (by simp [dn, ds]; ring)
  have htD_eq : tD = dn t dt := by
    simp only [tD, sD₁, uD, h2dn, dn_sub, dn_mul]
    exact dn_ext (by simp [dn, t]) (by simp [dn, dt]; ring)
  have hPD_eq : PD = dn (t ^ 2 - s * t + s) ((2 * t - s) * dt + (1 - t) * ds) := by
    simp only [PD, hsD_eq, htD_eq, dn_sq, dn_mul, dn_sub, dn_add]
    exact dn_ext (by simp [dn]) (by simp [dn]; ring)
  have hrP : rD * PD = 0 := by
    have hriley := M2.riley_identity cD sD₁ uD rD hcsD hurD
    have hf0 : (M2.mul AD (M2.matW cD sD₁ uD rD)).a01.re.fst =
        (M2.mul (M2.matW cD sD₁ uD rD) BD).a01.re.fst := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).re)
        (hAW_jet.1.symm.trans (hrel0.trans hWB_jet.1))
      simpa [m2ToMat, fstM2, cvalToC] using h
    have hf1 : (M2.mul AD (M2.matW cD sD₁ uD rD)).a01.re.snd =
        (M2.mul (M2.matW cD sD₁ uD rD) BD).a01.re.snd := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).re)
        (hAW_jet.2.symm.trans (hrel1.trans hWB_jet.2))
      simpa [m2ToMat, sndM2, cvalToC] using h
    have hdiff : ((M2.mul AD (M2.matW cD sD₁ uD rD)).a01.re -
        (M2.mul (M2.matW cD sD₁ uD rD) BD).a01.re) = 0 :=
      dn_ext (by simp [sub_eq_zero.mpr hf0]) (by simp [sub_eq_zero.mpr hf1])
    exact hriley.symm.trans hdiff
  have hP0 : t ^ 2 - s * t + s = 0 := by
    have h0 : r * (t ^ 2 - s * t + s) = 0 := by
      have := congrArg TrivSqZeroExt.fst hrP
      simpa only [rD, hPD_eq, dn_mul, dn_fst, dn_zero] using this
    exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt hr)
  have hP1 : (2 * t - s) * dt + (1 - t) * ds = 0 := by
    have h1 : r * ((2 * t - s) * dt + (1 - t) * ds) + dr * (t ^ 2 - s * t + s) = 0 := by
      have := congrArg TrivSqZeroExt.snd hrP
      simpa only [rD, hPD_eq, dn_mul, dn_snd, dn_zero] using this
    rw [hP0, mul_zero, add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (ne_of_gt hr)
  have hPD : PD = 0 := by rw [hPD_eq, hP0, hP1, ← dn_zero]
  let c : ℝ := 1 - 2 * s₁ ^ 2
  have hc_ge : -1 ≤ c := by
    have : s₁ ^ 2 ≤ 1 := by nlinarith [sq_nonneg c₁]
    simp only [c]; linarith
  have h2ts_sq : (2 * t - s) ^ 2 = (2 * c + 1) * (2 * c - 3) := by
    have hs_c : s = 3 - 2 * c := by simp only [s, c]; ring
    calc (2 * t - s) ^ 2 = 4 * (t ^ 2 - s * t + s) + s * (s - 4) := by ring
      _ = 0 + (3 - 2 * c) * ((3 - 2 * c) - 4) := by rw [hP0, hs_c]; ring
      _ = (2 * c + 1) * (2 * c - 3) := by ring
  have hc_le : c ≤ -1 / 2 := by
    have hnn : 0 ≤ (2 * c + 1) * (2 * c - 3) := by rw [← h2ts_sq]; exact sq_nonneg _
    have hneg : 2 * c - 3 < 0 := by
      have : c < 1 := by simp only [c]; nlinarith [sq_pos_of_pos hs]
      linarith
    nlinarith
  have hL_jet : (ρ (wordL p q)).1 = m2ToMat (fstM2 (M2.matL cD sD₁ uD rD)) ∧
      η (wordL p q) * (ρ (wordL p q)).1 = m2ToMat (sndM2 (M2.matL cD sD₁ uD rD)) := by
    have hAi2 : (ρ (((genA p q)⁻¹) ^ (2 : ℕ))).1 = m2ToMat (fstM2 (M2.mul (M2.adj AD)
          (M2.adj AD))) ∧
        η (((genA p q)⁻¹) ^ (2 : ℕ)) * (ρ (((genA p q)⁻¹) ^ (2 : ℕ))).1 =
          m2ToMat (sndM2 (M2.mul (M2.adj AD) (M2.adj AD))) := by
      rw [sq]; exact jmul hAi hAi
    exact jmul (jmul (jmul (jmul (jmul (jmul hBi hA_jet) hB_jet) hAi2) hB_jet) hA_jet) hBi
  obtain ⟨hLr, hLi, hL01r, hL01i, hL10r, hL10i, hL11r, hL11i⟩ :=
    M2.longitude_identity cD sD₁ uD rD hcsD hurD hPD
  let lr : ℝ := 2 * c ^ 2 - c - 2
  let li : ℝ := -2 * c₁ * s₁ * (2 * t - s)
  let lam : ℂ := (lr : ℂ) + Complex.I * (li : ℂ)
  have hlam : lam * star lam = 1 := by
    apply norm_mul_star
    have hc1s1 : 4 * c₁ ^ 2 * s₁ ^ 2 = 1 - c ^ 2 := by
      simp only [c]; linear_combination 4 * s₁ ^ 2 * hcs
    calc lr ^ 2 + li ^ 2
        = lr ^ 2 + (4 * c₁ ^ 2 * s₁ ^ 2) * (2 * t - s) ^ 2 := by simp only [li]; ring
      _ = (2 * c ^ 2 - c - 2) ^ 2 + (1 - c ^ 2) * ((2 * c + 1) * (2 * c - 3)) := by
        rw [hc1s1, h2ts_sq]
      _ = 1 := by ring
  have hLr_pair : (M2.matL cD sD₁ uD rD).a00.re = dn lr (-4 * (4 * c - 1) * c₁ * s₁ * dy) := by
    let cDual : DualNumber ℝ := 1 - 2 * sD₁ ^ 2
    have hLr' : (M2.matL cD sD₁ uD rD).a00.re = 2 * cDual ^ 2 - cDual - 2 := hLr
    have hcDual : cDual = dn c (-4 * c₁ * s₁ * dy) := by
      simp only [cDual, sD₁, dn_one, h2dn, dn_sq, dn_mul, dn_sub]
      exact dn_ext (by simp [dn, c]) (by simp [dn]; ring)
    rw [hLr', hcDual, h2dn, dn_sq, dn_mul, dn_sub, dn_sub]
    exact dn_ext (by simp [dn, lr]) (by simp [dn]; ring)
  have hLi_pair : (M2.matL cD sD₁ uD rD).a00.im =
      dn li (-2 * c * (2 * t - s) * dy - 2 * c₁ * s₁ * (2 * dt - ds)) := by
    have hLi' : (M2.matL cD sD₁ uD rD).a00.im = -(2 * cD * sD₁) * (2 * tD - sD) := by
      change _ = -2 * cD * sD₁ * (2 * tD - sD) at hLi; rw [hLi]; ring
    have hcc : c₁ ^ 2 - s₁ ^ 2 = c := by simp only [c]; linear_combination hcs
    rw [hLi', htD_eq, hsD_eq]
    simp only [cD, sD₁, h2dn, dn_mul, dn_neg, dn_sub]
    refine dn_ext (by simp [dn, li]) ?_
    simp only [dn_snd]
    linear_combination (-2 * (2 * t - s) * dy) * hcc
  have hL11r_pair : (M2.matL cD sD₁ uD rD).a11.re =
      dn lr (-4 * (4 * c - 1) * c₁ * s₁ * dy) := (hL11r.trans hLr.symm).trans hLr_pair
  have hL11i_pair : (M2.matL cD sD₁ uD rD).a11.im =
      dn (-li) (-(-2 * c * (2 * t - s) * dy - 2 * c₁ * s₁ * (2 * dt - ds))) := by
    have hneg : (M2.matL cD sD₁ uD rD).a11.im = -(M2.matL cD sD₁ uD rD).a00.im := by
      change _ = 2 * cD * sD₁ * (2 * tD - sD) at hL11i
      change _ = -2 * cD * sD₁ * (2 * tD - sD) at hLi
      rw [hL11i, hLi]; ring
    rw [hneg, hLi_pair, dn_neg]
  have hρL_mat : (ρ (wordL p q)).1 = !![lam, 0; 0, star lam] := by
    rw [hL_jet.1]
    have hlams : star lam = (lr : ℂ) - Complex.I * (li : ℂ) := star_add_im lr li
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [m2ToMat, fstM2, cvalToC, lam, hlams, hLr_pair, hLi_pair, hL11r_pair, hL11i_pair,
        hL01r, hL01i, hL10r, hL10i, dn_zero, dn_fst, sub_eq_add_neg]
  obtain ⟨dx, hηL⟩ : ∃ dx : ℝ,
      η (wordL p q) = !![Complex.I * (dx : ℂ), 0; 0, -Complex.I * (dx : ℂ)] := by
    obtain ⟨dx, zL, hform⟩ := (lieSU2_iff _).mp (hη.1 (wordL p q))
    have h01 : zL * star lam = 0 := by
      have h1 : (η (wordL p q) * (ρ (wordL p q)).1) 0 1 = zL * star lam := by
        rw [hform, hρL_mat]; simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [← h1, hL_jet.2]
      simp [m2ToMat, sndM2, cvalToC, hL01r, hL01i, dn_zero, dn_snd]
    have hlam0 : star lam ≠ 0 := fun h => by simp [h] at hlam
    have hzL0 : zL = 0 := (mul_eq_zero.mp h01).resolve_right hlam0
    exact ⟨dx, by rw [hform, hzL0]; simp⟩
  have hL00_snd : Complex.I * (dx : ℂ) * lam =
      ((-4 * (4 * c - 1) * c₁ * s₁ * dy : ℝ) : ℂ) +
        Complex.I * ((-2 * c * (2 * t - s) * dy - 2 * c₁ * s₁ * (2 * dt - ds) : ℝ) : ℂ) := by
    have h1 : (η (wordL p q) * (ρ (wordL p q)).1) 0 0 = Complex.I * (dx : ℂ) * lam := by
      rw [hηL, hρL_mat]; simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [← h1, hL_jet.2]
    simp [m2ToMat, sndM2, cvalToC, hLr_pair, hLi_pair, dn_snd]
  have hdx_re : 2 * c₁ * s₁ * (2 * t - s) * dx = -4 * (4 * c - 1) * c₁ * s₁ * dy := by
    have h := congrArg Complex.re hL00_snd
    have hlhs : (Complex.I * (dx : ℂ) * lam).re = -dx * li := by
      simp [lam, mul_assoc]
    have hrhs : (((-4 * (4 * c - 1) * c₁ * s₁ * dy : ℝ) : ℂ) +
        Complex.I * ((-2 * c * (2 * t - s) * dy - 2 * c₁ * s₁ * (2 * dt - ds) : ℝ) : ℂ)).re =
        -4 * (4 * c - 1) * c₁ * s₁ * dy := by simp
    rw [hlhs, hrhs] at h; simp only [li] at h; linarith
  have hdx_im : (2 * c ^ 2 - c - 2) * dx =
      -2 * c * (2 * t - s) * dy - 2 * c₁ * s₁ * (2 * dt - ds) := by
    have h := congrArg Complex.im hL00_snd
    have hlhs : (Complex.I * (dx : ℂ) * lam).im = dx * lr := by
      simp [lam, mul_assoc]
    have hrhs : (((-4 * (4 * c - 1) * c₁ * s₁ * dy : ℝ) : ℂ) +
        Complex.I * ((-2 * c * (2 * t - s) * dy - 2 * c₁ * s₁ * (2 * dt - ds) : ℝ) : ℂ)).im =
        -2 * c * (2 * t - s) * dy - 2 * c₁ * s₁ * (2 * dt - ds) := by simp
    rw [hlhs, hrhs] at h; simp only [lr] at h; linarith
  have hml : μ ^ p * lam ^ q = 1 := by
    have h1 := congrArg ρ (filling_rel2 p q)
    rw [map_mul, map_one] at h1
    have h : (ρ ((genA p q) ^ p)).1 * (ρ ((wordL p q) ^ q)).1 =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := congrArg Subtype.val h1
    rw [diag_zpow_mat ρ (genA p q) hμ hAmat p, diag_zpow_mat ρ (wordL p q) hlam hρL_mat q] at h
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 0
  have hslope : (p : ℝ) * dy + (q : ℝ) * dx = 0 := by
    have h2 := congrArg η (filling_rel2 p q)
    rw [cocycle_one hη, hη.2,
      diag_cocycle_zpow hη (genA p q) hμ hAmat hηa p,
      diag_cocycle_zpow hη (wordL p q) hlam hρL_mat hηL q] at h2
    have h00 := congrFun (congrFun h2 0) 0
    simp only [adjointAction, diag_zpow_mat ρ (genA p q) hμ hAmat p, Matrix.add_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, zero_mul, add_zero, Matrix.zero_apply] at h00
    rw [star_zpow₀ μ p] at h00
    have hzn : μ ^ p * (star μ) ^ p = 1 := by rw [← mul_zpow, hμ, one_zpow]
    have h00' : Complex.I * (((p : ℝ) * dy : ℝ) : ℂ) +
        Complex.I * (((q : ℝ) * dx : ℝ) : ℂ) = 0 := by
      linear_combination h00 - Complex.I * (((q : ℝ) * dx : ℝ) : ℂ) * hzn
    have := congrArg Complex.im h00'
    simp at this; linarith
  have hzero : dy = 0 ∧ dt = 0 :=
    nonabelian_case_finish hpq hcs hs rfl rfl hc_ge hc_le h2ts_sq hP1 hdx_re hdx_im
      hslope rfl rfl hμ hlam hml
  obtain ⟨hdy0, hdt0⟩ := hzero
  have hdu0 : du = 0 := by
    rw [hdy0, hdt0] at hdt_eq
    have : s₁ * du = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hs)
  have hdr0 : dr = 0 := by
    rw [hdy0, hdu0] at hlin_ur
    have : r * dr = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hr)
  have hηa0 : η (genA p q) = 0 := by
    rw [hηa, hdy0]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hηb0 : η (genB p q) = 0 := by
    have hB10 : B₁ = 0 := by
      rw [hB₁_eq, hdb, hdy0, hdu0, hdr0]; ext i j; fin_cases i <;> fin_cases j <;> simp
    calc η (genB p q) = B₁ * (ρ (genB p q)).1.conjTranspose := by
          simp [B₁, Matrix.mul_assoc, su2_mul_conjTranspose]
      _ = 0 := by rw [hB10, Matrix.zero_mul]
  have hη0 := cocycle_eq_zero_of_gens p q ρ hη hηa0 hηb0
  refine ⟨X₁ + X₂, lieSU2_add hX₁ hX₂, fun g => ?_⟩
  have hg : η₁ g = adjointAction (ρ g) X₂ - X₂ := sub_eq_zero.mp (hη0 g)
  have hg' : ξ g = adjointAction (ρ g) X₁ - X₁ + (adjointAction (ρ g) X₂ - X₂) :=
    eq_add_of_sub_eq' hg
  rw [hg', adjoint_add]; abel

/-! ### Section 5: Assembly of the main theorem -/

lemma isAbelian_of_eq_gens {p q : ℤ} (ρ : FigureEightFillingGroup p q →* SU2)
    (X : SU2) (hA : ρ (genA p q) = X) (hB : ρ (genB p q) = X) : IsAbelianRep ρ := by
  let S : Subgroup (FigureEightFillingGroup p q) :=
    { carrier := {g | ∃ n : ℤ, ρ g = X ^ n}
      one_mem' := ⟨0, by rw [map_one, zpow_zero]⟩
      mul_mem' := fun ⟨m, hm⟩ ⟨n, hn⟩ => ⟨m + n, by rw [map_mul, hm, hn, zpow_add]⟩
      inv_mem' := fun ⟨m, hm⟩ => ⟨-m, by rw [map_inv, hm, zpow_neg]⟩ }
  have hof : ∀ i : Fin 2, (QuotientGroup.mk (FreeGroup.of i) :
      FigureEightFillingGroup p q) ∈ S := fun i =>
    match i with
    | ⟨0, _⟩ => ⟨1, hA.trans (zpow_one X).symm⟩
    | ⟨1, _⟩ => ⟨1, hB.trans (zpow_one X).symm⟩
  have hmem : ∀ g : FigureEightFillingGroup p q, g ∈ S := fun g => by
    induction g using QuotientGroup.induction_on with
    | H w =>
      exact FreeGroup.induction_on (C := fun v => (QuotientGroup.mk v :
        FigureEightFillingGroup p q) ∈ S) w S.one_mem hof
        (fun i _ => S.inv_mem (hof i)) (fun _ _ hx hy => S.mul_mem hx hy)
  intro g h
  obtain ⟨m, hm⟩ := hmem g
  obtain ⟨n, hn⟩ := hmem h
  rw [hm, hn, ← zpow_add, ← zpow_add, add_comm]

theorem filling_adjoint_rigidity (p q : ℤ) (hpq : IsCoprime p q)
    (ρ : FigureEightFillingGroup p q →* SU2) (hnc : ¬ IsCentralRep ρ)
    (hpa : p ≠ 0 ∨ ¬ IsAbelianRep ρ) : HasZeroAdjointH1 ρ := by
  obtain ⟨hA1, hAm1⟩ := genA_not_central hnc
  obtain ⟨U, c₁, s₁, hcs, hs, hUA⟩ := su2_diagonalize (ρ (genA p q)) hA1 hAm1
  let ρ₁ := conjRep U ρ
  suffices HasZeroAdjointH1 ρ₁ from hasZeroAdjointH1_of_conj U ρ this
  have hρ₁A : ρ₁ (genA p q) = diagSU2 c₁ s₁ hcs := hUA
  have htr : (ρ₁ (genB p q)).1.trace = (diagSU2 c₁ s₁ hcs).1.trace := by
    have hrel : (ρ₁ (genA p q)).1 * (ρ₁ (wordW p q)).1 =
        (ρ₁ (wordW p q)).1 * (ρ₁ (genB p q)).1 := by
      have h : ρ₁ (genA p q) * ρ₁ (wordW p q) = ρ₁ (wordW p q) * ρ₁ (genB p q) := by
        simpa only [map_mul] using congrArg ρ₁ (filling_rel1 p q)
      exact congrArg Subtype.val h
    have hB : (ρ₁ (genB p q)).1 =
        (ρ₁ (wordW p q)).1.conjTranspose * (ρ₁ (genA p q)).1 * (ρ₁ (wordW p q)).1 := by
      calc (ρ₁ (genB p q)).1
          = (ρ₁ (wordW p q)).1.conjTranspose * ((ρ₁ (wordW p q)).1 * (ρ₁ (genB p q)).1) := by
            rw [← Matrix.mul_assoc, su2_conjTranspose_mul, Matrix.one_mul]
        _ = (ρ₁ (wordW p q)).1.conjTranspose * (ρ₁ (genA p q)).1 * (ρ₁ (wordW p q)).1 := by
            rw [← hrel, Matrix.mul_assoc]
    rw [hB, Matrix.trace_mul_cycle, su2_mul_conjTranspose, Matrix.one_mul, hρ₁A]
  rcases su2_second_normal_form hcs (ρ₁ (genB p q)) htr with
    hBA | hBAi | ⟨D, u, r, hDA, hr, hur, hDB⟩
  · have hab1 : IsAbelianRep ρ₁ := isAbelian_of_eq_gens ρ₁ _ hρ₁A hBA
    have hab : IsAbelianRep ρ := fun g h => by
      have h12 : U * ρ g * U⁻¹ * (U * ρ h * U⁻¹) = U * ρ h * U⁻¹ * (U * ρ g * U⁻¹) := hab1 g h
      have hc : ∀ x y : SU2, U⁻¹ * (U * x * U⁻¹ * (U * y * U⁻¹)) * U = x * y := fun x y => by
        calc U⁻¹ * (U * x * U⁻¹ * (U * y * U⁻¹)) * U
            = (U⁻¹ * U) * x * ((U⁻¹ * U) * y * (U⁻¹ * U)) := by simp only [mul_assoc]
          _ = x * y := by rw [inv_mul_cancel, one_mul, one_mul, mul_one]
      exact (hc (ρ g) (ρ h)).symm.trans
        ((congrArg (fun z => U⁻¹ * z * U) h12).trans (hc (ρ h) (ρ g)))
    exact abelian_case (hpa.resolve_right (not_not.mpr hab)) ρ₁ hcs hs hρ₁A hBA
  · exfalso
    let X : SU2 := diagSU2 c₁ s₁ hcs
    have hW1 : ρ₁ (wordW p q) = 1 := by
      change ρ₁ ((genB p q)⁻¹ * genA p q * genB p q * (genA p q)⁻¹) = 1
      simp only [map_mul, map_inv, hρ₁A, hBAi]
      change (X⁻¹)⁻¹ * X * X⁻¹ * X⁻¹ = 1
      simp only [inv_inv, mul_assoc, mul_inv_cancel, mul_one]
    have hrel : ρ₁ (genA p q) * ρ₁ (wordW p q) = ρ₁ (wordW p q) * ρ₁ (genB p q) := by
      simpa only [map_mul] using congrArg ρ₁ (filling_rel1 p q)
    rw [hW1, mul_one, one_mul, hρ₁A, hBAi] at hrel
    have h00 := congrArg Complex.im (congrFun (congrFun (congrArg Subtype.val hrel) 0) 0)
    have hl : ((diagSU2 c₁ s₁ hcs).1 0 0).im = s₁ := by simp [diagSU2, su2Of]
    have hr : ((diagSU2 c₁ s₁ hcs).1.conjTranspose 0 0).im = -s₁ := by
      simp [diagSU2, su2Of, Matrix.conjTranspose_apply]
    change ((diagSU2 c₁ s₁ hcs).1 0 0).im =
      ((diagSU2 c₁ s₁ hcs).1.conjTranspose 0 0).im at h00
    linarith
  · let ρ₂ := conjRep D ρ₁
    suffices HasZeroAdjointH1 ρ₂ from hasZeroAdjointH1_of_conj D ρ₁ this
    have hA2 : ρ₂ (genA p q) = diagSU2 c₁ s₁ hcs := by
      change D * ρ₁ (genA p q) * D⁻¹ = _; rw [hρ₁A]; exact hDA
    exact nonabelian_case hpq ρ₂ hcs hs hr hur hA2 hDB

end Mathoverflow62389

theorem OMA.solution : type_of% @OMA.S_mo_62389.main :=
  ⟨Mathoverflow62389.filling_adjoint_rigidity, Mathoverflow62389.marchePoly_simple_roots⟩
