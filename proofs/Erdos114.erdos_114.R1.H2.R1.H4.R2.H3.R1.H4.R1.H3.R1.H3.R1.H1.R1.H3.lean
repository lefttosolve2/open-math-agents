import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @chaselario
open Polynomial Complex Set
open scoped ENNReal

private noncomputable def imagPoly (p : ℂ[X]) : ℝ[X] :=
  Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.im (by simp)⟩

private lemma imag_coeff (p : ℂ[X]) (n : ℕ) :
    (imagPoly p).coeff n = (p.coeff n).im := rfl

private lemma imag_degree (p : ℂ[X]) : (imagPoly p).natDegree ≤ p.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [imag_coeff, coeff_eq_zero_of_natDegree_lt hn, Complex.zero_im]

private lemma imag_eval (p : ℂ[X]) (x : ℝ) :
    (imagPoly p).eval x = (p.eval (x : ℂ)).im := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (imag_degree p)),
    eval_eq_sum_range' (Nat.lt_succ_self p.natDegree), Complex.im_sum]
  simp only [imag_coeff, ← Complex.ofReal_pow, Complex.im_mul_ofReal]

-- Differentiate in the real line coordinate, then project to the imaginary part.
private lemma imag_deriv (q : ℂ[X]) (b : ℂ) :
    imagPoly (taylor b (C ((7 : ℂ)⁻¹) * hasseDeriv 1 q)) =
      C ((7 : ℝ)⁻¹) * (imagPoly (taylor b q)).derivative := by
  have ht : (taylor b q).derivative = taylor b q.derivative := by
    simp [taylor_apply, derivative_comp]
  rw [hasseDeriv_one, taylor_mul, taylor_C, ← ht]
  ext n
  rw [imag_coeff, coeff_C_mul, coeff_C_mul, coeff_derivative, coeff_derivative, imag_coeff]
  simp [Complex.mul_im]

-- Strip every real linear factor. A nonsplit polynomial must have a residual
-- factor of degree at least two, even when the extracted roots repeat.
private lemma nonsplit_bound (g : ℝ[X]) (hg : ¬ g.Splits) (hd : g.natDegree ≤ 6) :
    g.roots.card ≤ 4 := by
  obtain ⟨q, he, hdeg, _⟩ := g.exists_prod_multiset_X_sub_C_mul
  by_contra! hc
  have hq : q.Splits := Splits.of_natDegree_le_one (by omega)
  apply hg
  rw [← he]
  refine Splits.mul (Splits.multisetProd ?_) hq
  intro p hp
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hp
  exact Splits.X_sub_C a

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro F _ hd _ θ h hbad
  classical
  let a := Complex.exp ((θ : ℂ) * I)
  let b := (h : ℂ) * I
  let q := F.comp (C a * X)
  let p := imagPoly (taylor b q)
  change ¬ (imagPoly (taylor b (C ((7 : ℂ)⁻¹) * hasseDeriv 1 q))).Splits at hbad
  rw [imag_deriv] at hbad
  have hns : ¬ p.derivative.Splits := fun hs => hbad ((Splits.C _).mul hs)
  have hp : p ≠ 0 := by
    intro he
    apply hns
    rw [he, map_zero]
    exact Splits.zero
  have hdeg : p.natDegree ≤ 7 := by
    refine (imag_degree _).trans ?_
    rw [natDegree_taylor]
    unfold q
    rw [natDegree_comp, hd, natDegree_C_mul (Complex.exp_ne_zero _), natDegree_X, mul_one]
  have hder := nonsplit_bound p.derivative hns (p.natDegree_derivative_le.trans (by omega))
  have hcard : p.roots.toFinset.card ≤ 5 :=
    p.roots.toFinset_card_le.trans (p.card_roots_le_derivative.trans (by omega))
  -- Recover each point from its real coordinate in the rotated frame.
  let line := fun x : ℝ => a * ((x : ℂ) + b)
  have hsub : {z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ : ℂ) * I) * z).im = h}
      ⊆ line '' (↑p.roots.toFinset : Set ℝ) := by
    rintro z ⟨hz, hh⟩
    let w := Complex.exp (-(θ : ℂ) * I) * z
    have hw : w.im = h := hh
    have he : line w.re = z := by
      change a * ((w.re : ℂ) + (h : ℂ) * I) = z
      rw [← hw, Complex.re_add_im]
      unfold a w
      rw [← mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_mul]
    refine ⟨w.re, ?_, he⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp]
    change (imagPoly (taylor b q)).eval w.re = 0
    rw [imag_eval, taylor_eval]
    unfold q
    rw [eval_comp, eval_mul, eval_C, eval_X]
    change (F.eval (line w.re)).im = 0
    rwa [he]
  have hle := (encard_mono hsub).trans (encard_image_le _ _)
  rw [encard_coe_eq_coe_finsetCard] at hle
  refine (ENat.toENNReal_mono hle).trans ?_
  rw [ENat.toENNReal_coe]
  exact_mod_cast hcard
