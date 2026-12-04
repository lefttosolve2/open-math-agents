import OMAStatements.S_mo_447003
import Mathlib

/-!
Write a and g for the bilinear forms of A and of a competitor G. Both are symmetric and have the
same zeros. For a(x, x) ≠ 0, testing g against y - (a(x, y) / a(x, x)) x gives
g(x, y) a(x, x) = g(x, x) a(x, y); with symmetry (and the vector x + y when a(x, y) = 0) the ratio
g(x, x) / a(x, x) is the same for all basis vectors, so G = μ A, and the determinant forces
μ ^ d = v ^ 2 / det A. Conversely c A with c = (v ^ 2 / det A) ^ (1 / d) is a solution.
-/

theorem OMA.solution : type_of% @OMA.S_mo_447003.main := by
  intro d hd orth ⟨A, hA, hAo⟩ v hv
  have hsymm : ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsHermitian →
      ∀ x y, Matrix.toBilin' M x y = Matrix.toBilin' M y x := by
    intro M hM x y
    rw [Matrix.toBilin'_apply, Matrix.toBilin'_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have h := hM.apply i j
    rw [star_trivial] at h
    rw [h]
    ring
  have hdet : 0 < A.det := hA.det_pos
  have hq : 0 < v ^ 2 / A.det := div_pos (pow_pos hv 2) hdet
  obtain ⟨c, hc, hcd⟩ : ∃ c : ℝ, 0 < c ∧ c ^ d = v ^ 2 / A.det := by
    refine ⟨(v ^ 2 / A.det) ^ ((1 : ℝ) / d), Real.rpow_pos_of_pos hq _, ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hd.ne'), Real.rpow_one]
  refine ⟨c • A, ⟨hA.smul hc, ?_, ?_⟩, ?_⟩
  · rw [Matrix.det_smul, Fintype.card_fin, hcd, div_mul_cancel₀ _ hdet.ne']
  · intro x y
    rw [hAo, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero,
      or_iff_right hc.ne']
  rintro G ⟨hG, hGdet, hGo⟩
  have hAG : ∀ x y, Matrix.toBilin' A x y = 0 ↔ Matrix.toBilin' G x y = 0 :=
    fun x y => (hAo x y).symm.trans (hGo x y)
  have step1 : ∀ x y, Matrix.toBilin' A x x ≠ 0 →
      Matrix.toBilin' G x y * Matrix.toBilin' A x x
        = Matrix.toBilin' G x x * Matrix.toBilin' A x y := by
    intro x y hx
    have h0 : Matrix.toBilin' A x
        (y - (Matrix.toBilin' A x y / Matrix.toBilin' A x x) • x) = 0 := by
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hx, sub_self]
    have h1 := (hAG _ _).1 h0
    rw [map_sub, map_smul, smul_eq_mul] at h1
    linear_combination Matrix.toBilin' A x x * h1
      + Matrix.toBilin' A x y * Matrix.toBilin' G x x * mul_inv_cancel₀ hx
  have hR1 : ∀ x y, Matrix.toBilin' A x x ≠ 0 → Matrix.toBilin' A y y ≠ 0 →
      Matrix.toBilin' A x y ≠ 0 →
      Matrix.toBilin' G x x * Matrix.toBilin' A y y
        = Matrix.toBilin' G y y * Matrix.toBilin' A x x := by
    intro x y hx hy hxy
    have h1 := step1 x y hx
    have h2 := step1 y x hy
    rw [hsymm G hG.isHermitian y x, hsymm A hA.isHermitian y x] at h2
    refine mul_left_cancel₀ hxy ?_
    linear_combination Matrix.toBilin' A x x * h2 - Matrix.toBilin' A y y * h1
  have hR : ∀ x y, 0 < Matrix.toBilin' A x x → 0 < Matrix.toBilin' A y y →
      Matrix.toBilin' G x x * Matrix.toBilin' A y y
        = Matrix.toBilin' G y y * Matrix.toBilin' A x x := by
    intro x y hx hy
    by_cases hxy : Matrix.toBilin' A x y = 0
    · have hxz : Matrix.toBilin' A x (x + y) = Matrix.toBilin' A x x := by
        rw [map_add (Matrix.toBilin' A x) x y, hxy, add_zero]
      have hyz : Matrix.toBilin' A y (x + y) = Matrix.toBilin' A y y := by
        rw [map_add (Matrix.toBilin' A y) x y, hsymm A hA.isHermitian y x, hxy, zero_add]
      have hzz : Matrix.toBilin' A (x + y) (x + y)
          = Matrix.toBilin' A x x + Matrix.toBilin' A y y := by
        rw [map_add (Matrix.toBilin' A) x y, LinearMap.add_apply, hxz, hyz]
      have hz : Matrix.toBilin' A (x + y) (x + y) ≠ 0 := by
        rw [hzz]
        exact (add_pos hx hy).ne'
      have h1 := hR1 x (x + y) hx.ne' hz (by rw [hxz]; exact hx.ne')
      have h2 := hR1 y (x + y) hy.ne' hz (by rw [hyz]; exact hy.ne')
      refine mul_left_cancel₀ hz ?_
      linear_combination Matrix.toBilin' A y y * h1 - Matrix.toBilin' A x x * h2
    · exact hR1 x y hx.ne' hy.ne' hxy
  have hAii : ∀ i, 0 < Matrix.toBilin' A (Pi.single i 1) (Pi.single i 1) := by
    intro i
    rw [Matrix.toBilin'_single]
    exact hA.diag_pos
  obtain ⟨i0⟩ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hGA : G = (G i0 i0 / A i0 i0) • A := by
    ext i j
    have h1 := step1 (Pi.single i 1) (Pi.single j 1) (hAii i).ne'
    have h2 := hR (Pi.single i 1) (Pi.single i0 1) (hAii i) (hAii i0)
    simp only [Matrix.toBilin'_single] at h1 h2
    rw [Matrix.smul_apply, smul_eq_mul]
    have hA0 : A i0 i0 ≠ 0 := hA.diag_pos.ne'
    have hAi : A i i ≠ 0 := hA.diag_pos.ne'
    refine mul_right_cancel₀ (mul_ne_zero hAi hA0) ?_
    linear_combination A i0 i0 * h1 + A i j * h2 - G i0 i0 * A i j * A i i * mul_inv_cancel₀ hA0
  obtain ⟨μ, hμ, hGμ⟩ : ∃ μ : ℝ, 0 < μ ∧ G = μ • A :=
    ⟨_, div_pos hG.diag_pos hA.diag_pos, hGA⟩
  subst hGμ
  rw [Matrix.det_smul, Fintype.card_fin] at hGdet
  have hpow : μ ^ d = c ^ d := by
    rw [hcd, eq_div_iff hdet.ne', hGdet]
  rw [(pow_left_inj₀ hμ.le hc.le hd.ne').1 hpow]
