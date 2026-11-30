import OMAStatements.S_mo_300154

open Matrix OMA.S_mo_300154
open scoped ComplexOrder

private lemma cost_formula (s : ℝ) (X : Matrix (Fin 5) (Fin 5) ℂ) (hX : X.IsHermitian) :
    (trace (cost s * X)).re = (X 0 0).re + s^2 * (X 3 3).re - s * (X 1 2).im := by
  have h := congrFun (congrFun hX.eq 2) 1
  change star (X 1 2) = X 2 1 at h
  have hexpand : trace (cost s * X) =
      X 0 0 + (-Complex.I * (s : ℂ) / 2) * X 2 1 +
      (Complex.I * (s : ℂ) / 2) * X 1 2 + (s : ℂ)^2 * X 3 3 := by
    simp [trace, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, cost]
    ring
  rw [hexpand, ← h]
  norm_num [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, pow_two]
  ring

private lemma minor_bound (X : Matrix (Fin 5) (Fin 5) ℂ)
    (hX : X.PosSemidef) (htrace : (X 1 1 + X 2 2).re = 1) :
    |(X 1 2).im| ≤ 1/2 := by
  have hs := congrFun (congrFun hX.1.eq 2) 1
  change star (X 1 2) = X 2 1 at hs
  have hquad (v : ℂ) :
      0 ≤ (star (![0, 1, v, 0, 0] : Fin 5 → ℂ) ⬝ᵥ
        (X *ᵥ (![0, 1, v, 0, 0] : Fin 5 → ℂ))).re :=
    (Complex.nonneg_iff.mp (hX.dotProduct_mulVec_nonneg _)).1
  have h₁ := hquad Complex.I
  have h₂ := hquad (-Complex.I)
  simp [dotProduct, mulVec, Fin.sum_univ_succ, Pi.star_apply, Complex.add_re,
    Complex.mul_re, Complex.mul_im, Matrix.cons_val_two] at h₁ h₂
  have hr : (X 2 1).re = (X 1 2).re := by rw [← hs]; simp
  have hi : (X 2 1).im = -(X 1 2).im := by rw [← hs]; simp
  simp only [hr, hi] at h₁ h₂
  simp only [Complex.add_re] at htrace
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private noncomputable def witness (s : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  let v : Fin 5 → ℂ := ![0, 1, if 0 ≤ s then -Complex.I else Complex.I, 0, 0]
  (1/2 : ℝ) • vecMulVec v (star v)

private lemma witness_feasible (s : ℝ) : witness s ∈ feasible := by
  refine ⟨?_, ?_, ?_⟩
  · unfold witness
    exact (posSemidef_vecMulVec_self_star _).smul (by norm_num : (0 : ℝ) ≤ 1/2)
  · norm_num [witness, vecMulVec, Matrix.smul_apply, Pi.star_apply, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  · by_cases hs : 0 ≤ s <;>
      norm_num [witness, hs, vecMulVec, Matrix.smul_apply, Pi.star_apply, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
        Complex.smul_re, Complex.mul_re, Complex.mul_im, Complex.add_re]

theorem OMA.solution : type_of% @OMA.S_mo_300154.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    have hW := witness_feasible s
    have hWval : (trace (cost s * witness s)).re = -|s| / 2 := by
      rw [cost_formula s _ hW.1.1]
      by_cases hs : 0 ≤ s
      · rw [abs_of_nonneg hs]
        norm_num [witness, hs, vecMulVec, Matrix.smul_apply, Pi.star_apply, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
          Complex.smul_re, Complex.smul_im, Complex.mul_im]
        ring
      · rw [abs_of_neg (lt_of_not_ge hs)]
        norm_num [witness, hs, vecMulVec, Matrix.smul_apply, Pi.star_apply, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
          Complex.smul_re, Complex.smul_im, Complex.mul_im]
        ring
    refine ⟨⟨witness s, hW, hWval⟩, ?_⟩
    rintro _ ⟨X, hX, rfl⟩
    obtain ⟨hpos, h0, h1⟩ := hX
    have hd0 := (Complex.nonneg_iff.mp (hpos.diag_nonneg (i := 0))).1
    have hd3 := (Complex.nonneg_iff.mp (hpos.diag_nonneg (i := 3))).1
    simp only [Complex.add_re] at h0
    have hdiag0 : (X 0 0).re = 0 := by linarith
    have hdiag3 : (X 3 3).re = 0 := by linarith
    change -|s| / 2 ≤ (trace (cost s * X)).re
    rw [cost_formula s X hpos.1, hdiag0, hdiag3]
    have h := mul_le_mul_of_nonneg_left (minor_bound X hpos h1) (abs_nonneg s)
    rw [← abs_mul] at h
    linarith [le_abs_self (s * (X 1 2).im)]
  · intro h
    have hcv := h.2
    have hm := @hcv (-1 : ℝ) (Set.mem_univ _) 1 (Set.mem_univ _)
      (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
    norm_num [smul_eq_mul] at hm
  · intro E S a b d f hd hf
    have he (s : ℝ) : f s = f 0 + b*s + d*s^2 := by
      obtain ⟨X, hX, hx⟩ := (hf 0).1
      obtain ⟨Y, hY, hy⟩ := (hf s).1
      have hl := (hf s).2 (Set.mem_image_of_mem (fun X ↦ a X + b*s + d*s^2) hX)
      have hr := (hf 0).2 (Set.mem_image_of_mem (fun X ↦ a X + b*0 + d*0^2) hY)
      linarith
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ u v hu hv huv
    change f (u*x+v*y) ≤ u*f x + v*f y
    rw [he (u*x+v*y), he x, he y]
    have hsq := mul_nonneg (mul_nonneg (mul_nonneg hd hu) hv) (sq_nonneg (x-y))
    have hid :
        u * (f 0 + b*x + d*x^2) + v * (f 0 + b*y + d*y^2) -
        (f 0 + b*(u*x+v*y) + d*(u*x+v*y)^2) = d*u*v*(x-y)^2 := by
      linear_combination (f 0 - d * (u*x^2 + v*y^2)) * huv
    linarith only [hid, hsq]
