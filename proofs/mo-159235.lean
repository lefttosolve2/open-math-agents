import OMAStatements.S_mo_159235

open Polynomial Matrix OMA.S_mo_159235

theorem OMA.solution : type_of% @OMA.S_mo_159235.main := by
  classical
  intro V _ _ _ A p q e k d hp hq hpq hreg hd P heq
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  let t : ℚ := p⁻¹
  have ht0 : 0 < t := inv_pos.mpr hp0
  have htp : t * p = 1 := inv_mul_cancel₀ hp0.ne'
  have hscalar : 1 + p * t ^ 2 - t * (p + 1) = 0 := by
    linear_combination (t - 1) * htp
  let w : V → ℚ := fun _ => 1
  have hw : w ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty V›
    intro h
    have hi := congrFun h i
    norm_num [w] at hi
  have hAw : A *ᵥ w = fun _ => p + 1 := by
    funext i
    simpa [Matrix.mulVec, dotProduct, w] using hreg i
  have hdet :
      ((1 + p * t ^ 2) • (1 : Matrix V V ℚ) - t • A).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨w, hw, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAw]
    funext i
    simpa [w] using hscalar
  have hmap : (evalRingHom t).mapMatrix
      ((1 + C p * X ^ 2) • (1 : Matrix V V ℚ[X]) - (X : ℚ[X]) • A.map C) =
        (1 + p * t ^ 2) • (1 : Matrix V V ℚ) - t • A := by
    change (((1 + C p * X ^ 2) • (1 : Matrix V V ℚ[X]) - (X : ℚ[X]) • A.map C).map
      (evalRingHom t)) = _
    ext i j
    by_cases hij : i = j <;> simp [hij] <;> ring
  have hgraph : (bassDenominator A p e).eval t = 0 := by
    rw [bassDenominator, eval_mul, ← coe_evalRingHom, RingHom.map_det, hmap, hdet, mul_zero]
  have htn : t ≠ 1 := by
    intro ht
    rw [ht, one_mul] at htp
    exact hp.ne' htp
  have hqtn : q * t ≠ 1 := by
    intro ht
    apply hpq
    calc
      p = (q * t) * p := by rw [ht, one_mul]
      _ = q := by rw [mul_assoc, htp, mul_one]
  have factor_ne (a : ℚ) (ha : 0 ≤ a) (ha1 : a ≠ 1) (n : ℕ) (hn : 0 < n) :
      1 - a ^ n ≠ 0 := by
    intro h
    have he : a ^ n = (1 : ℚ) ^ n := by simpa using (sub_eq_zero.mp h).symm
    exact ha1 ((pow_left_inj₀ ha zero_le_one hn.ne').mp he)
  have hcurve : (curveDenominator q d).eval t ≠ 0 := by
    change (evalRingHom t) (curveDenominator q d) ≠ 0
    rw [curveDenominator, map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    simp only [map_mul, map_sub, map_one, map_pow, coe_evalRingHom, eval_X, eval_C]
    exact mul_ne_zero (factor_ne t ht0.le htn _ (hd j))
      (factor_ne (q * t) (mul_nonneg hq.le ht0.le) hqtn _ (hd j))
  exact hcurve (by rw [heq, eval_mul, hgraph, mul_zero])
