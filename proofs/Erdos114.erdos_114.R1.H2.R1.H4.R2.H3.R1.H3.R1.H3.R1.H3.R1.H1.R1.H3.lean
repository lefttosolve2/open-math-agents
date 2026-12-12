import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1

-- Step Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H3.R1.H3.R1.H1.R1.H3
-- Credit: @para1lel

/-! The real slice argument of Zhang, arXiv:2611.12830, §§10–11.
After removal of all real roots a nonsplit polynomial has a factor of
at least degree two. Rolle's theorem transfers this deficit to the slice. -/

open Polynomial Set
open scoped ENNReal

private noncomputable def imag (p : ℂ[X]) : ℝ[X] :=
  Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.im (by simp)⟩

private lemma imag_coeff (p : ℂ[X]) (n : ℕ) : (imag p).coeff n = (p.coeff n).im := rfl

private lemma imag_degree (p : ℂ[X]) : (imag p).natDegree ≤ p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [imag_coeff, coeff_eq_zero_of_natDegree_lt hn, Complex.zero_im]

private lemma imag_eval (p : ℂ[X]) (x : ℝ) :
    (imag p).eval x = (p.eval (x : ℂ)).im := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (imag_degree p)), eval_eq_sum_range, Complex.im_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [imag_coeff, ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_add]

private lemma imag_derivative (p : ℂ[X]) : derivative (imag p) = imag (derivative p) := by
  ext n
  rw [coeff_derivative, imag_coeff, imag_coeff, coeff_derivative, Complex.mul_im]
  simp

private lemma real_root_deficit (p : ℝ[X]) (h : ¬p.Splits) :
    p.roots.card + 2 ≤ p.natDegree := by
  have hp : p ≠ 0 := by rintro rfl; exact h Splits.zero
  obtain ⟨q,hq⟩ := prod_multiset_X_sub_C_dvd p
  have qne : q ≠ 0 := by intro e; exact hp (by simpa [e] using hq)
  have hdeg : p.natDegree = p.roots.card + q.natDegree := by
    have he := congrArg Polynomial.natDegree hq
    rwa [natDegree_mul (monic_multisetProd_X_sub_C _).ne_zero qne,
      natDegree_multiset_prod_X_sub_C_eq_card] at he
  have hn : ¬ q.natDegree ≤ 1 := by
    intro hlow
    apply h
    rw [hq]
    apply Splits.mul _ (Splits.of_natDegree_le_one hlow)
    apply Splits.multisetProd
    intro f hf
    obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hf
    exact Splits.X_sub_C x
  omega

private lemma slice_bound (p : ℝ[X]) (hd : p.natDegree ≤ 6) (hs : ¬(derivative p).Splits)
    {T : Set ℂ} {x : ℂ → ℝ} (hi : InjOn x T) (hr : ∀ z ∈ T, p.eval (x z) = 0) :
    (T.encard : ℝ≥0∞) ≤ 4 := by
  have hne : p ≠ 0 := by rintro rfl; apply hs; rw [map_zero]; exact Splits.zero
  have hm : MapsTo x T (p.roots.toFinset : Set ℝ) := by
    intro z hz
    exact Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (hr z hz))
  have hc : p.roots.toFinset.card ≤ 4 := by
    have h₁ := real_root_deficit (derivative p) hs
    have h₂ := natDegree_derivative_le p
    have h₃ := card_roots_le_derivative p
    have h₄ := p.roots.toFinset_card_le
    omega
  have hT := encard_le_encard_of_injOn hm hi
  rw [encard_coe_eq_coe_finsetCard] at hT
  apply (ENat.toENNReal_mono hT).trans
  rw [ENat.toENNReal_coe]
  exact_mod_cast hc

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro F _ hF _ θ h hs
  let w := Complex.exp ((θ:ℂ)*Complex.I)
  let v := Complex.exp (-(θ:ℂ)*Complex.I)
  let g := F.comp (C w * X)
  let p := taylor ((h:ℂ) * Complex.I) (C ((6:ℂ)⁻¹) * g)
  have hd : (imag p).natDegree ≤ 6 := by
    apply (imag_degree p).trans
    unfold p g
    rw [natDegree_taylor, natDegree_C_mul (by norm_num : (6 : ℂ)⁻¹ ≠ 0),
      natDegree_comp, natDegree_C_mul (Complex.exp_ne_zero _), natDegree_X, mul_one, hF]
  have hn : ¬ (derivative (imag p)).Splits := by
    change ¬ (imag (taylor ((h:ℂ) * Complex.I) (C ((6:ℂ)⁻¹) * hasseDeriv 1 g))).Splits at hs
    rw [imag_derivative]
    unfold p
    rw [taylor_apply, derivative_comp, derivative_add, derivative_X, derivative_C,
      add_zero, one_mul, derivative_C_mul]
    rwa [taylor_apply, hasseDeriv_one] at hs
  have undo (z : ℂ) (hz : (v * z).im = h) :
      w * ((↑(v * z).re : ℂ) + (h:ℂ) * Complex.I) = z := by
    rw [← hz, Complex.re_add_im]
    unfold v w
    rw [neg_mul, Complex.exp_neg, mul_inv_cancel_left₀ (Complex.exp_ne_zero _)]
  apply slice_bound (imag p) hd hn (x := fun z => (v * z).re)
  · intro x hx y hy he
    change (v * x).re = (v * y).re at he
    have h₁ := undo x hx.2
    rw [he] at h₁
    exact h₁.symm.trans (undo y hy.2)
  · intro z hz
    unfold p g
    rw [imag_eval, taylor_eval, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X,
      undo z hz.2, show (6 : ℂ)⁻¹ = ((6 : ℝ)⁻¹ : ℝ) by norm_num, Complex.im_ofReal_mul,
      hz.1, mul_zero]
