import OMAStatements.S_mo_285251
import Mathlib

/-!
Each part is a direct computation: derivatives of exponentials through `HasDerivAt`,
entrywise evaluation of 2 x 2 matrix products, the derivative of `w * (exp u - 1) / u`
at `u = 1` (which is `w`, while the naive ansatz gives `w * (e - 1)`), and the
`sl_2` relations `[e, f] = h`, `[h, e] = 2 e`, `[h, f] = -2 f`.
-/

open OMA.S_mo_285251 in
theorem OMA.solution : type_of% @OMA.S_mo_285251.main := by
  have e00 : ∀ u v w t : ℝ, expUT2 u v w t 0 0 = Real.exp (t * u) := by
    intro u v w t; simp [expUT2]
  have e01 : ∀ u v w t : ℝ, expUT2 u v w t 0 1
      = w * (Real.exp (t * u) - Real.exp (t * v)) / (u - v) := by
    intro u v w t; simp [expUT2]
  have e10 : ∀ u v w t : ℝ, expUT2 u v w t 1 0 = 0 := by
    intro u v w t; simp [expUT2]
  have e11 : ∀ u v w t : ℝ, expUT2 u v w t 1 1 = Real.exp (t * v) := by
    intro u v w t; simp [expUT2]
  have m00 : ∀ u v w : ℝ, matUT2 u v w 0 0 = u := by
    intro u v w; simp [matUT2]
  have m01 : ∀ u v w : ℝ, matUT2 u v w 0 1 = w := by
    intro u v w; simp [matUT2]
  have m10 : ∀ u v w : ℝ, matUT2 u v w 1 0 = 0 := by
    intro u v w; simp [matUT2]
  have m11 : ∀ u v w : ℝ, matUT2 u v w 1 1 = v := by
    intro u v w; simp [matUT2]
  have hexp : ∀ k t : ℝ, HasDerivAt (fun t' : ℝ => Real.exp (t' * k))
      (k * Real.exp (t * k)) t := by
    intro k t
    have h1 : HasDerivAt (fun t' : ℝ => t' * k) k t :=
      ((hasDerivAt_id t).mul_const k).congr_deriv (one_mul k)
    exact (h1.exp).congr_deriv (mul_comm _ _)
  have hc : ∀ (X Y : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2), matComm X Y i j
      = X i 0 * Y 0 j + X i 1 * Y 1 j - (Y i 0 * X 0 j + Y i 1 * X 1 j) := by
    intro X Y i j
    simp only [matComm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have ent : ∀ (p q r s : ℝ),
      (!![p, q; r, s] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = p ∧
      (!![p, q; r, s] : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = q ∧
      (!![p, q; r, s] : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = r ∧
      (!![p, q; r, s] : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = s :=
    fun p q r s => ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x0 a b t w
    unfold OMA.S_mo_285251.gbmCoord
    have hw : HasDerivAt (fun w' : ℝ => (a - b ^ 2 / 2) * t + b * w') b w :=
      (((hasDerivAt_id w).const_mul b).const_add ((a - b ^ 2 / 2) * t)).congr_deriv
        (mul_one b)
    have hw2 : HasDerivAt (fun w' : ℝ => x0 * Real.exp ((a - b ^ 2 / 2) * t + b * w'))
        (b * (x0 * Real.exp ((a - b ^ 2 / 2) * t + b * w))) w :=
      ((hw.exp).const_mul x0).congr_deriv (by ring)
    have ht : HasDerivAt (fun t' : ℝ => (a - b ^ 2 / 2) * t' + b * w) (a - b ^ 2 / 2) t :=
      (((hasDerivAt_id t).const_mul (a - b ^ 2 / 2)).add_const (b * w)).congr_deriv
        (mul_one _)
    refine ⟨hw2, ?_, ?_, ?_⟩
    · exact (hw2.const_mul b).congr_deriv (by ring)
    · exact ((ht.exp).const_mul x0).congr_deriv (by ring)
    · ring
  · intro N B
    ext i j
    have hE : ∀ r s : Fin N, ((B r s • elemMat r s) * (B r s • elemMat r s)) i j
        = if i = r ∧ j = s ∧ r = s then B r s ^ 2 else 0 := by
      intro r s
      rw [Matrix.mul_apply]
      by_cases h : i = r ∧ j = s ∧ r = s
      · obtain ⟨h1, h2, h3⟩ := h
        subst h1
        subst h2
        subst h3
        rw [if_pos ⟨rfl, rfl, rfl⟩, Finset.sum_eq_single i]
        · have e : elemMat i i i i = (1 : ℝ) := if_pos ⟨rfl, rfl⟩
          simp only [Matrix.smul_apply, e, smul_eq_mul]
          ring
        · intro k _ hk
          have e : elemMat i i i k = (0 : ℝ) := if_neg (fun h => hk h.2)
          simp only [Matrix.smul_apply, e, smul_eq_mul]
          ring
        · intro h
          exact absurd (Finset.mem_univ i) h
      · rw [if_neg h]
        apply Finset.sum_eq_zero
        intro k _
        simp only [Matrix.smul_apply, elemMat, smul_eq_mul]
        by_cases h1 : i = r ∧ k = s
        · by_cases h2 : k = r ∧ j = s
          · exact absurd ⟨h1.1, h2.2, h2.1.symm.trans h1.2⟩ h
          · rw [if_neg h2]
            ring
        · rw [if_neg h1]
          ring
    have hsum : (∑ r, ∑ s, (B r s • elemMat r s) * (B r s • elemMat r s)) i j
        = ∑ r, ∑ s, if i = r ∧ j = s ∧ r = s then B r s ^ 2 else 0 := by
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.sum_apply]
      exact Finset.sum_congr rfl fun s _ => hE r s
    rw [hsum, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · exact if_pos ⟨rfl, rfl, rfl⟩
        · intro s _ hs
          exact if_neg (fun h => hs h.2.2.symm)
        · intro h
          exact absurd (Finset.mem_univ i) h
      · intro r _ hr
        exact Finset.sum_eq_zero fun s _ => if_neg (fun h => hr h.1.symm)
      · intro h
        exact absurd (Finset.mem_univ i) h
    · rw [if_neg hij]
      exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ =>
        if_neg (fun h => hij (h.1.trans (h.2.2.trans h.2.1.symm)))
  · intro u v w huv
    have hne : u - v ≠ 0 := sub_ne_zero.mpr huv
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j
      · show expUT2 u v w 0 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
        rw [e00, Matrix.one_apply_eq, zero_mul, Real.exp_zero]
      · show expUT2 u v w 0 0 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1
        rw [e01, Matrix.one_apply_ne (by decide), zero_mul, zero_mul, Real.exp_zero,
          sub_self, mul_zero, zero_div]
      · show expUT2 u v w 0 1 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0
        rw [e10, Matrix.one_apply_ne (by decide)]
      · show expUT2 u v w 0 1 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1
        rw [e11, Matrix.one_apply_eq, zero_mul, Real.exp_zero]
    · intro t i j
      fin_cases i <;> fin_cases j
      · have hf : (fun t' => expUT2 u v w t' 0 0) = fun t' => Real.exp (t' * u) :=
          funext fun t' => e00 u v w t'
        have hv : (matUT2 u v w * expUT2 u v w t) 0 0 = u * Real.exp (t * u) := by
          rw [Matrix.mul_apply, Fin.sum_univ_two, m00, m01, e00, e10]
          ring
        show HasDerivAt (fun t' => expUT2 u v w t' 0 0)
          ((matUT2 u v w * expUT2 u v w t) 0 0) t
        rw [hf, hv]
        exact hexp u t
      · have hf : (fun t' => expUT2 u v w t' 0 1)
            = fun t' => w * (Real.exp (t' * u) - Real.exp (t' * v)) / (u - v) :=
          funext fun t' => e01 u v w t'
        have hv : (matUT2 u v w * expUT2 u v w t) 0 1
            = w * (u * Real.exp (t * u) - v * Real.exp (t * v)) / (u - v) := by
          rw [Matrix.mul_apply, Fin.sum_univ_two, m00, m01, e01, e11]
          linear_combination (-(w * Real.exp (t * v))) * mul_inv_cancel₀ hne
        show HasDerivAt (fun t' => expUT2 u v w t' 0 1)
          ((matUT2 u v w * expUT2 u v w t) 0 1) t
        rw [hf, hv]
        exact ((((hexp u t).sub (hexp v t)).const_mul w).div_const (u - v))
      · have hf : (fun t' => expUT2 u v w t' 1 0) = fun _ => (0 : ℝ) :=
          funext fun t' => e10 u v w t'
        have hv : (matUT2 u v w * expUT2 u v w t) 1 0 = 0 := by
          rw [Matrix.mul_apply, Fin.sum_univ_two, m10, m11, e00, e10]
          ring
        show HasDerivAt (fun t' => expUT2 u v w t' 1 0)
          ((matUT2 u v w * expUT2 u v w t) 1 0) t
        rw [hf, hv]
        exact hasDerivAt_const t 0
      · have hf : (fun t' => expUT2 u v w t' 1 1) = fun t' => Real.exp (t' * v) :=
          funext fun t' => e11 u v w t'
        have hv : (matUT2 u v w * expUT2 u v w t) 1 1 = v * Real.exp (t * v) := by
          rw [Matrix.mul_apply, Fin.sum_univ_two, m10, m11, e01, e11]
          ring
        show HasDerivAt (fun t' => expUT2 u v w t' 1 1)
          ((matUT2 u v w * expUT2 u v w t) 1 1) t
        rw [hf, hv]
        exact hexp v t
  · intro w hw
    have hfun : (fun u => expUT2 u 0 w 1 0 1) = fun u : ℝ => w * (Real.exp u - 1) / u := by
      funext u
      rw [e01, one_mul, one_mul, Real.exp_zero, sub_zero]
    have hg : HasDerivAt (fun u : ℝ => w * (Real.exp u - 1) / u) w 1 := by
      have h2 : HasDerivAt (fun x : ℝ => w * (Real.exp x - 1)) (w * Real.exp 1) 1 :=
        ((Real.hasDerivAt_exp 1).sub_const 1).const_mul w
      have h3 := h2.div (hasDerivAt_id (1 : ℝ)) (one_ne_zero : (1 : ℝ) ≠ 0)
      refine h3.congr_deriv ?_
      show (w * Real.exp 1 * 1 - w * (Real.exp 1 - 1) * 1) / (1 : ℝ) ^ 2 = w
      ring
    have E00 : elemMat (0 : Fin 2) 0 0 0 = (1 : ℝ) := if_pos ⟨rfl, rfl⟩
    have E01 : elemMat (0 : Fin 2) 0 0 1 = (0 : ℝ) := if_neg (by decide)
    have hv : (elemMat (0 : Fin 2) 0 * expUT2 1 0 w 1) 0 1 = w * (Real.exp 1 - 1) := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, E00, E01, e01, e11, mul_one, mul_zero,
        Real.exp_zero]
      ring
    refine ⟨w, ?_, ?_⟩
    · rw [hfun]
      exact hg
    · intro h
      rw [hv] at h
      have h2 : w * (Real.exp 1 - 2) = 0 := by linear_combination -h
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact hw h3
      · have h4 := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
        linarith
  · intro A B C D hA hB hC hD
    have hA' : A 1 0 = 0 := hA
    have hB' : B 1 0 = 0 := hB
    have hC' : C 1 0 = 0 := hC
    have hD' : D 1 0 = 0 := hD
    have h5 : ∀ i j : Fin 2, matComm (matComm A B) (matComm C D) i j = 0 := by
      simp only [hc, Fin.forall_fin_two, hA', hB', hC', hD']
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring
    ext i j
    rw [h5 i j]
    rfl
  · intro A hA
    have hA' : A 0 0 + A 1 1 = 0 := hA
    refine ⟨!![0, 1; 0, 0], !![0, 0; A 0 0, 0], !![1, 0; 0, -1], !![0, A 0 1 / 2; 0, 0],
      !![1, 0; 0, -1], !![0, 0; -(A 1 0) / 2, 0], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [IsTraceless2]
    · simp [IsTraceless2]
    · simp [IsTraceless2]
    · simp [IsTraceless2]
    · simp [IsTraceless2]
    · simp [IsTraceless2]
    · have h6 : ∀ i j : Fin 2, A i j = (matComm !![0, 1; 0, 0] !![0, 0; A 0 0, 0]
          + matComm !![1, 0; 0, -1] !![0, A 0 1 / 2; 0, 0]
          + matComm !![1, 0; 0, -1] !![0, 0; -(A 1 0) / 2, 0]) i j := by
        simp only [Matrix.add_apply, hc, Fin.forall_fin_two, ent]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · ring
        · ring
        · ring
        · linear_combination hA'
      ext i j
      exact h6 i j
