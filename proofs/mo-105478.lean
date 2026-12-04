import OMAStatements.S_mo_105478

-- Disproof against a statement another account has sent (pull request 129506); not merged yet.
-- On R^2 = C the product x o y = conj(x y) is bilinear, commutative and has no zero divisors,
-- but it is not associative: (i o 1) o 1 = i while i o (1 o 1) = -i.

noncomputable def OMA.mul_105478 (x y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 * y 0 - x 1 * y 1, -(x 0 * y 1 + x 1 * y 0)]

noncomputable def OMA.m_105478 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearMap.mk₂ ℝ OMA.mul_105478
    (fun x x' y => by
      ext i; fin_cases i <;> simp [OMA.mul_105478] <;> ring)
    (fun c x y => by
      ext i; fin_cases i <;> simp [OMA.mul_105478] <;> ring)
    (fun x y y' => by
      ext i; fin_cases i <;> simp [OMA.mul_105478] <;> ring)
    (fun c x y => by
      ext i; fin_cases i <;> simp [OMA.mul_105478] <;> ring)

theorem OMA.m_apply_105478 (x y : Fin 2 → ℝ) : OMA.m_105478 x y = OMA.mul_105478 x y := rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_105478.main) := by
  intro h
  obtain ⟨hassoc, _⟩ := h 2 OMA.m_105478
    (fun x y => by
      rw [OMA.m_apply_105478, OMA.m_apply_105478]
      ext i; fin_cases i <;> simp [OMA.mul_105478] <;> ring)
    (fun x y hxy => by
      rw [OMA.m_apply_105478] at hxy
      have h0 := congrFun hxy 0
      have h1 := congrFun hxy 1
      simp [OMA.mul_105478] at h0 h1
      have key : (x 0 ^ 2 + x 1 ^ 2) * (y 0 ^ 2 + y 1 ^ 2) = 0 := by
        have e : (x 0 ^ 2 + x 1 ^ 2) * (y 0 ^ 2 + y 1 ^ 2) =
            (x 0 * y 0 - x 1 * y 1) ^ 2 + (x 0 * y 1 + x 1 * y 0) ^ 2 := by ring
        rw [e]
        have h1' : x 0 * y 1 + x 1 * y 0 = 0 := by linarith
        rw [h0, h1']; ring
      rcases mul_eq_zero.mp key with hx | hy
      · left
        have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
        have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
        ext i; fin_cases i <;> simp [hx0, hx1]
      · right
        have hy0 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
        have hy1 : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
        ext i; fin_cases i <;> simp [hy0, hy1])
  have := congrFun (hassoc ![0, 1] ![1, 0] ![1, 0]) 1
  simp [OMA.m_apply_105478, OMA.mul_105478] at this
  norm_num at this
