import OMAStatements.S_mo_172342
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-172342`: Taylor expansion of the reciprocal Gamma function at `0`

Let `f z := (Complex.Gamma z)⁻¹`, `g z := f (z + 1)`, and `gn z := f (1 - z)`. By
`Complex.differentiable_one_div_Gamma`, `f` is entire (hence smooth of all orders on `ℂ`).
From `Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one`, we have `f z = z * g z` for
all `z : ℂ`, which immediately yields `f 0 = 0`, `f' 0 = g 0 = 1`, `f'' 0 = 2 * g' 0`, and
`f''' 0 = 3 * g'' 0`. Using `Complex.hasDerivAt_Gamma_one` we compute `g' 0 = f' 1 = γ`,
giving the first three Taylor coefficients `0`, `1`, and `γ`.

For the cubic coefficient, Euler's reflection formula (`Complex.Gamma_mul_Gamma_one_sub`)
gives the entire identity `f z * gn z = Complex.sin (π * z) / π` for all `z : ℂ`.
Differentiating both sides three times at `0` yields `6 * g'' 0 - 6 * γ ^ 2 = -π ^ 2`, so
`f''' 0 / 3! = g'' 0 / 2 = γ ^ 2 / 2 - π ^ 2 / 12`.
-/

private lemma differentiable_iteratedDeriv_complex {u : ℂ → ℂ} (hu : Differentiable ℂ u) (m : ℕ) :
    Differentiable ℂ (iteratedDeriv m u) :=
  (hu.contDiff : ContDiff ℂ (m + 1) u).differentiable_iteratedDeriv' m

theorem OMA.solution : type_of% @OMA.S_mo_172342.main := by
  let f : ℂ → ℂ := fun z => (Complex.Gamma z)⁻¹
  let g : ℂ → ℂ := fun z => f (z + 1)
  let gn : ℂ → ℂ := fun z => f (1 - z)
  let h : ℂ → ℂ := fun z => f z * gn z
  have hf_diff : Differentiable ℂ f := Complex.differentiable_one_div_Gamma
  have hf1_diff : Differentiable ℂ (deriv f) := by
    have h1 := differentiable_iteratedDeriv_complex hf_diff 1
    rwa [iteratedDeriv_succ, iteratedDeriv_zero] at h1
  have hf2_diff : Differentiable ℂ (deriv (deriv f)) := by
    have h2 := differentiable_iteratedDeriv_complex hf_diff 2
    rwa [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero] at h2
  have hg_diff : Differentiable ℂ g :=
    hf_diff.comp (differentiable_id.add (differentiable_const (1 : ℂ)))
  have hgn_diff : Differentiable ℂ gn :=
    hf_diff.comp ((differentiable_const (1 : ℂ)).sub differentiable_id)
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    rw [Complex.Gamma_zero, inv_zero]
  have hg0 : g 0 = 1 := by
    dsimp only [g, f]
    rw [zero_add, Complex.Gamma_one, inv_one]
  have hgn0 : gn 0 = 1 := by
    dsimp only [gn, f]
    rw [sub_zero, Complex.Gamma_one, inv_one]
  have hderiv_f_one : deriv f 1 = (Real.eulerMascheroniConstant : ℂ) := by
    have hinv :=
      Complex.hasDerivAt_Gamma_one.inv (by rw [Complex.Gamma_one]; exact one_ne_zero)
    have hEq : deriv f 1 = _ := hinv.deriv
    rw [hEq, Complex.Gamma_one]
    ring
  have hderiv_g_eq : deriv g = fun z => deriv f (z + 1) := by
    ext z
    have hadd : HasDerivAt (fun w : ℂ => w + 1) 1 z := (hasDerivAt_id z).add_const (1 : ℂ)
    have h1 : HasDerivAt (f ∘ fun w : ℂ => w + 1) (deriv f (z + 1) * 1) z :=
      (hf_diff (z + 1)).hasDerivAt.comp z hadd
    change deriv (f ∘ fun w : ℂ => w + 1) z = deriv f (z + 1)
    rw [h1.deriv, mul_one]
  have hg1_diff : Differentiable ℂ (deriv g) := by
    rw [hderiv_g_eq]
    exact hf1_diff.comp (differentiable_id.add (differentiable_const (1 : ℂ)))
  have hderiv2_g_eq : deriv (deriv g) = fun z => deriv (deriv f) (z + 1) := by
    ext z
    rw [hderiv_g_eq]
    have hadd : HasDerivAt (fun w : ℂ => w + 1) 1 z := (hasDerivAt_id z).add_const (1 : ℂ)
    have h1 : HasDerivAt ((deriv f) ∘ fun w : ℂ => w + 1) (deriv (deriv f) (z + 1) * 1) z :=
      (hf1_diff (z + 1)).hasDerivAt.comp z hadd
    change deriv ((deriv f) ∘ fun w : ℂ => w + 1) z = deriv (deriv f) (z + 1)
    rw [h1.deriv, mul_one]
  have hg2_diff : Differentiable ℂ (deriv (deriv g)) := by
    rw [hderiv2_g_eq]
    exact hf2_diff.comp (differentiable_id.add (differentiable_const (1 : ℂ)))
  have hderiv_gn_eq : deriv gn = fun z => -deriv f (1 - z) := by
    ext z
    have h1 : HasDerivAt gn (deriv f (1 - z) * (0 - 1)) z :=
      (hf_diff (1 - z)).hasDerivAt.comp z ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z))
    rw [h1.deriv]
    ring
  have hgn1_diff : Differentiable ℂ (deriv gn) := by
    rw [hderiv_gn_eq]
    exact (hf1_diff.comp ((differentiable_const (1 : ℂ)).sub differentiable_id)).neg
  have hderiv2_gn_eq : deriv (deriv gn) = fun z => deriv (deriv f) (1 - z) := by
    ext z
    rw [hderiv_gn_eq]
    have h1 : HasDerivAt (fun w : ℂ => -deriv f (1 - w)) (-(deriv (deriv f) (1 - z) * (0 - 1))) z :=
      ((hf1_diff (1 - z)).hasDerivAt.comp z
        ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z))).neg
    rw [h1.deriv]
    ring
  have hgn2_diff : Differentiable ℂ (deriv (deriv gn)) := by
    rw [hderiv2_gn_eq]
    exact hf2_diff.comp ((differentiable_const (1 : ℂ)).sub differentiable_id)
  have hdg0 : deriv g 0 = (Real.eulerMascheroniConstant : ℂ) := by
    rw [hderiv_g_eq]
    dsimp only
    rw [zero_add, hderiv_f_one]
  have hdgn0 : deriv gn 0 = -(Real.eulerMascheroniConstant : ℂ) := by
    rw [hderiv_gn_eq]
    dsimp only
    rw [sub_zero, hderiv_f_one]
  have hd2gn0 : deriv (deriv gn) 0 = deriv (deriv g) 0 := by
    rw [hderiv2_gn_eq, hderiv2_g_eq]
    dsimp only
    rw [sub_zero, zero_add]
  have hf_eq : f = fun z => z * g z := by
    ext z
    exact Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one z
  have hderiv_f_eq : deriv f = fun z => g z + z * deriv g z := by
    ext z
    rw [hf_eq]
    have h1 : HasDerivAt (fun w : ℂ => w * g w) (1 * g z + z * deriv g z) z :=
      (hasDerivAt_id z).mul (hg_diff z).hasDerivAt
    rw [h1.deriv, one_mul]
  have hdf0 : deriv f 0 = 1 := by
    rw [hderiv_f_eq]
    dsimp only
    rw [hg0, zero_mul, add_zero]
  have hderiv2_f_eq : deriv (deriv f) = fun z => 2 * deriv g z + z * deriv (deriv g) z := by
    ext z
    rw [hderiv_f_eq]
    have h1 : HasDerivAt (fun w : ℂ => g w + w * deriv g w)
        (deriv g z + (1 * deriv g z + z * deriv (deriv g) z)) z :=
      (hg_diff z).hasDerivAt.add ((hasDerivAt_id z).mul (hg1_diff z).hasDerivAt)
    rw [h1.deriv]
    ring
  have hd2f0 : deriv (deriv f) 0 = 2 * (Real.eulerMascheroniConstant : ℂ) := by
    rw [hderiv2_f_eq]
    dsimp only
    rw [hdg0, zero_mul, add_zero]
  have hd3f0 : deriv (deriv (deriv f)) 0 = 3 * deriv (deriv g) 0 := by
    rw [hderiv2_f_eq]
    have h1 : HasDerivAt (fun w : ℂ => 2 * deriv g w + w * deriv (deriv g) w)
        (2 * deriv (deriv g) 0 + (1 * deriv (deriv g) 0 + 0 * deriv (deriv (deriv g)) 0)) 0 :=
      (HasDerivAt.const_mul (2 : ℂ) (hg1_diff 0).hasDerivAt).add
        ((hasDerivAt_id (0 : ℂ)).mul (hg2_diff 0).hasDerivAt)
    rw [h1.deriv]
    ring
  have hh_prod1 : deriv h = fun z => deriv f z * gn z + f z * deriv gn z := by
    ext z
    have h1 : HasDerivAt h (deriv f z * gn z + f z * deriv gn z) z :=
      (hf_diff z).hasDerivAt.mul (hgn_diff z).hasDerivAt
    exact h1.deriv
  have hh_prod2 : deriv (deriv h) = fun z =>
      deriv (deriv f) z * gn z + 2 * (deriv f z * deriv gn z) + f z * deriv (deriv gn) z := by
    ext z
    rw [hh_prod1]
    have h1 : HasDerivAt (fun w : ℂ => deriv f w * gn w + f w * deriv gn w)
        ((deriv (deriv f) z * gn z + deriv f z * deriv gn z) +
          (deriv f z * deriv gn z + f z * deriv (deriv gn) z)) z :=
      ((hf1_diff z).hasDerivAt.mul (hgn_diff z).hasDerivAt).add
        ((hf_diff z).hasDerivAt.mul (hgn1_diff z).hasDerivAt)
    rw [h1.deriv]
    ring
  have hh_prod3_zero : deriv (deriv (deriv h)) 0 =
      6 * deriv (deriv g) 0 - 6 * (Real.eulerMascheroniConstant : ℂ) ^ 2 := by
    rw [hh_prod2]
    have h1 : HasDerivAt
        (fun w : ℂ => deriv (deriv f) w * gn w + 2 * (deriv f w * deriv gn w) +
          f w * deriv (deriv gn) w)
        (((deriv (deriv (deriv f)) 0 * gn 0 + deriv (deriv f) 0 * deriv gn 0) +
          2 * (deriv (deriv f) 0 * deriv gn 0 + deriv f 0 * deriv (deriv gn) 0)) +
          (deriv f 0 * deriv (deriv gn) 0 + f 0 * deriv (deriv (deriv gn)) 0)) 0 :=
      (((hf2_diff 0).hasDerivAt.mul (hgn_diff 0).hasDerivAt).add
        (HasDerivAt.const_mul (2 : ℂ)
          ((hf1_diff 0).hasDerivAt.mul (hgn1_diff 0).hasDerivAt))).add
        ((hf_diff 0).hasDerivAt.mul (hgn2_diff 0).hasDerivAt)
    rw [h1.deriv, hf0, hgn0, hdf0, hd2f0, hd3f0, hdgn0, hd2gn0]
    ring
  have hh_sin : h = fun z => Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ) := by
    ext z
    dsimp only [h, f, gn]
    rw [← mul_inv, Complex.Gamma_mul_Gamma_one_sub, inv_div]
  have hπ_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hh_sin1 : deriv h = fun z => Complex.cos ((Real.pi : ℂ) * z) := by
    ext z
    rw [hh_sin]
    have h1 : HasDerivAt (fun w : ℂ => Complex.sin ((Real.pi : ℂ) * w) / (Real.pi : ℂ))
        (Complex.cos ((Real.pi : ℂ) * z) * ((Real.pi : ℂ) * 1) / (Real.pi : ℂ)) z :=
      ((Complex.hasDerivAt_sin ((Real.pi : ℂ) * z)).comp z
        (HasDerivAt.const_mul (Real.pi : ℂ) (hasDerivAt_id z))).div_const (Real.pi : ℂ)
    rw [h1.deriv, mul_one, mul_div_cancel_right₀ _ hπ_ne]
  have hh_sin2 : deriv (deriv h) = fun z => -(Real.pi : ℂ) * Complex.sin ((Real.pi : ℂ) * z) := by
    ext z
    rw [hh_sin1]
    have h1 : HasDerivAt (fun w : ℂ => Complex.cos ((Real.pi : ℂ) * w))
        (-Complex.sin ((Real.pi : ℂ) * z) * ((Real.pi : ℂ) * 1)) z :=
      (Complex.hasDerivAt_cos ((Real.pi : ℂ) * z)).comp z
        (HasDerivAt.const_mul (Real.pi : ℂ) (hasDerivAt_id z))
    rw [h1.deriv]
    ring
  have hh_sin3_zero : deriv (deriv (deriv h)) 0 = -((Real.pi : ℂ) ^ 2) := by
    rw [hh_sin2]
    have h1 : HasDerivAt (fun w : ℂ => -(Real.pi : ℂ) * Complex.sin ((Real.pi : ℂ) * w))
        (-(Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * 0) * ((Real.pi : ℂ) * 1))) 0 :=
      HasDerivAt.const_mul (-(Real.pi : ℂ))
        ((Complex.hasDerivAt_sin ((Real.pi : ℂ) * 0)).comp 0
          (HasDerivAt.const_mul (Real.pi : ℂ) (hasDerivAt_id (0 : ℂ))))
    rw [h1.deriv, mul_zero, Complex.cos_zero]
    ring
  have hdg2_val : deriv (deriv g) 0 =
      (Real.eulerMascheroniConstant : ℂ) ^ 2 - (Real.pi : ℂ) ^ 2 / 6 := by
    have heq : 6 * deriv (deriv g) 0 - 6 * (Real.eulerMascheroniConstant : ℂ) ^ 2 =
        -((Real.pi : ℂ) ^ 2) := hh_prod3_zero.symm.trans hh_sin3_zero
    linear_combination heq / 6
  refine ⟨?_, ?_, ?_, ?_⟩
  · change iteratedDeriv 0 f 0 / (Nat.factorial 0 : ℂ) = 0
    rw [iteratedDeriv_zero, hf0, zero_div]
  · change iteratedDeriv 1 f 0 / (Nat.factorial 1 : ℂ) = 1
    rw [iteratedDeriv_succ, iteratedDeriv_zero, hdf0,
      show (Nat.factorial 1 : ℂ) = 1 by norm_num, div_one]
  · change iteratedDeriv 2 f 0 / (Nat.factorial 2 : ℂ) = (Real.eulerMascheroniConstant : ℂ)
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, hd2f0,
      show (Nat.factorial 2 : ℂ) = 2 by norm_num]
    ring
  · change iteratedDeriv 3 f 0 / (Nat.factorial 3 : ℂ) =
      (Real.eulerMascheroniConstant : ℂ) ^ 2 / 2 - (Real.pi : ℂ) ^ 2 / 12
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,
      hd3f0, hdg2_val, show (Nat.factorial 3 : ℂ) = 6 by norm_num]
    ring
