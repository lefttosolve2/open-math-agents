import OMAStatements.S_mo_450695

open OMA.S_mo_450695
open Set
open scoped Matrix.Norms.Elementwise

namespace OMA.P_mo_450695

lemma constant_of_zero {f : ℝ → ℝ} (h : ∀ t, HasDerivAt f 0 t) (t : ℝ) :
    f t = f 0 :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0

lemma no_trajectory (γ : ℝ → V × Mat) (h0 : γ 0 = initialFrame)
    (h : IsIntegralCurve γ (cartan exampleA exampleV)) : False := by
  let x : ℝ → ℝ := fun t => (γ t).1 0
  let a : ℝ → ℝ := fun t => (γ t).2 0 0
  let b : ℝ → ℝ := fun t => (γ t).2 0 1
  let c : ℝ → ℝ := fun t => (γ t).2 1 0
  let d : ℝ → ℝ := fun t => (γ t).2 1 1
  have x0 : x 0 = 1 := by simp [x, h0, initialFrame]
  have a0 : a 0 = 1 := by simp [a, h0, initialFrame]
  have b0 : b 0 = 2 := by simp [b, h0, initialFrame]
  have c0 : c 0 = 1 := by simp [c, h0, initialFrame]
  have d0 : d 0 = 0 := by simp [d, h0, initialFrame]
  have hx (t : ℝ) : HasDerivAt x (a t) t := by
    have H : HasDerivAt (fun s => (γ s).1) (cartan exampleA exampleV t (γ t)).1 t :=
      by simpa using (h t).hasFDerivAt.fst.hasDerivAt
    simpa [x, a, cartan, exampleV, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      (hasDerivAt_pi.mp H 0)
  have he (i j : Fin 2) (t : ℝ) :
      HasDerivAt (fun s => (γ s).2 i j) ((cartan exampleA exampleV t (γ t)).2 i j) t := by
    have H : HasDerivAt (fun s => ((γ s).2 : Fin 2 → Fin 2 → ℝ))
        (cartan exampleA exampleV t (γ t)).2 t :=
      by simpa using! (h t).hasFDerivAt.snd.hasDerivAt
    exact hasDerivAt_pi.mp (hasDerivAt_pi.mp H i) j
  have hd (t : ℝ) : HasDerivAt d 0 t := by
    simpa [d, cartan, exampleA, exampleV, christoffel, Matrix.mul_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Pi.smul_apply] using he 1 1 t
  have dz (t : ℝ) : d t = 0 := (constant_of_zero hd t).trans d0
  have hc (t : ℝ) : HasDerivAt c 0 t := by
    simpa [c, cartan, exampleA, exampleV, christoffel, Matrix.mul_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Pi.smul_apply, show (γ t).2 1 1 = 0 from dz t] using he 1 0 t
  have co (t : ℝ) : c t = 1 := (constant_of_zero hc t).trans c0
  have ha (t : ℝ) : HasDerivAt a (b t) t := by
    convert he 0 0 t using 1
    simp [a, b, cartan, exampleA, exampleV, christoffel, Matrix.mul_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Pi.smul_apply, mul_comm]
  have hb (t : ℝ) : HasDerivAt b (3 * x t * b t) t := by
    convert he 0 1 t using 1
    simp [cartan, exampleA, exampleV, christoffel, Matrix.mul_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Pi.smul_apply, x, a, b, show (γ t).2 1 0 = 1 from co t,
      show (γ t).2 1 1 = 0 from dz t]
  let p : ℝ → ℝ := fun t => a t - x t ^ 2
  let q : ℝ → ℝ := fun t => b t - 2 * (x t * a t)
  let r : ℝ → ℝ := fun t => (1 - t) * x t - 1
  have hp (t : ℝ) : HasDerivAt p (q t) t := by
    have H : HasDerivAt p (b t - 2 * x t * a t) t := by
      simpa [p] using! (ha t).sub ((hx t).pow 2)
    rw [show q t = b t - 2 * x t * a t by unfold q; ring]
    exact H
  have hq (t : ℝ) : HasDerivAt q (x t * q t - 2 * a t * p t) t := by
    have H : HasDerivAt q (3 * x t * b t - 2 * (a t * a t + x t * b t)) t :=
      (hb t).sub (HasDerivAt.const_mul 2 ((hx t).mul (ha t)))
    rw [show x t * q t - 2 * a t * p t =
      3 * x t * b t - 2 * (a t * a t + x t * b t) by unfold p q; ring]
    exact H
  have hr (t : ℝ) : HasDerivAt r (x t * r t + (1-t) * p t) t := by
    have H : HasDerivAt r (-1 * x t + (1-t) * a t) t :=
      (((hasDerivAt_id' t).const_sub 1).mul (hx t)).sub_const 1
    rw [show x t * r t + (1-t) * p t = -1 * x t + (1-t) * a t by unfold p r; ring]
    exact H
  let f : ℝ → ℝ × ℝ × ℝ := fun t => (p t, q t, r t)
  let g : ℝ → ℝ × ℝ × ℝ := fun t =>
    (q t, x t * q t - 2 * a t * p t, x t * r t + (1-t) * p t)
  have hf (t : ℝ) : HasDerivAt f (g t) t := (hp t).prodMk ((hq t).prodMk (hr t))
  have hf0 : f 0 = 0 := by norm_num [f, p, q, r, x0, a0, b0]
  have hbound : Continuous (fun t => ‖x t‖ + 2 * ‖a t‖) :=
    (continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt).norm.add
      (continuous_const.mul (continuous_iff_continuousAt.mpr fun t => (ha t).continuousAt).norm)
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image
    (K := Icc (0 : ℝ) 1) hbound.continuousOn
  have hnon : 0 ≤ B := (by positivity : 0 ≤ ‖x 0‖ + 2 * ‖a 0‖).trans
    (hB ⟨0, by norm_num, rfl⟩)
  have hnorm (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : ‖g t‖ ≤ (B+1) * ‖f t‖ := by
    have H : ‖x t‖ + 2 * ‖a t‖ ≤ B := hB ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
    have hP : ‖p t‖ ≤ ‖f t‖ := norm_fst_le (f t)
    have hQ : ‖q t‖ ≤ ‖f t‖ := (norm_fst_le (f t).2).trans (norm_snd_le (f t))
    have hR : ‖r t‖ ≤ ‖f t‖ := (norm_snd_le (f t).2).trans (norm_snd_le (f t))
    have ht' : ‖1-t‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    change ‖(q t, x t * q t - 2 * a t * p t, x t * r t + (1-t) * p t)‖ ≤ _
    rw [norm_prod_le_iff, norm_prod_le_iff]
    refine ⟨hQ.trans ?_, ?_, ?_⟩
    · nlinarith [norm_nonneg (f t)]
    · calc
        _ ≤ ‖x t * q t‖ + ‖2 * a t * p t‖ := norm_sub_le _ _
        _ = ‖x t‖ * ‖q t‖ + 2 * ‖a t‖ * ‖p t‖ := by
          rw [norm_mul, norm_mul, norm_mul]
          norm_num
        _ ≤ (‖x t‖ + 2 * ‖a t‖) * ‖f t‖ := by
          rw [add_mul]
          gcongr
        _ ≤ (B+1) * ‖f t‖ := by
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    · calc
        _ ≤ ‖x t * r t‖ + ‖(1-t) * p t‖ := norm_add_le _ _
        _ = ‖x t‖ * ‖r t‖ + ‖1-t‖ * ‖p t‖ := by rw [norm_mul, norm_mul]
        _ ≤ (‖x t‖ + ‖1-t‖) * ‖f t‖ := by
          rw [add_mul]
          gcongr
        _ ≤ (B+1) * ‖f t‖ := by
          exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (a t)]) (norm_nonneg _)
  have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := f) (f' := g) (a := 0) (b := 1) (K := B+1)
    (fun t _ => (hf t).continuousAt.continuousWithinAt)
    (fun t _ => (hf t).hasDerivWithinAt) hf0 hnorm 1 (by norm_num)
  have H := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) hz
  norm_num [f, r] at H

end OMA.P_mo_450695

theorem OMA.solution : type_of% @OMA.S_mo_450695.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    refine ⟨fun t => (z.1 + t • z.2, z.2), by simp, ?_⟩
    intro t
    have H : HasDerivAt (fun t : ℝ => z.1 + t • z.2) z.2 t := by
      simpa using (hasDerivAt_id' t).smul_const z.2 |>.const_add z.1
    simpa [geodesic, christoffel, mul_comm (z.2 0) (z.2 1)] using H.prodMk (hasDerivAt_const t z.2)
  · norm_num [initialFrame, Matrix.det_fin_two]
  · rintro ⟨γ, h0, h, _⟩
    exact OMA.P_mo_450695.no_trajectory γ h0 h
