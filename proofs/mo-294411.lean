import OMAStatements.S_mo_294411

-- Problem: Periodicity of density of laminated lattices
-- Statement: statements/mo-294411.lean (declaration OMA.S_mo_294411.main)
-- Credit: @mjkang-estrella

open MeasureTheory Module

theorem OMA.solution : type_of% @OMA.S_mo_294411.main := by
  intro lam b h0 hcov hmin hid
  -- the identity, iterated at n = 0, 24, ..., 192, forces lam 216 = 2^(-864)
  have h216 : lam 216 = (1:ℝ) / 2 ^ 864 := by
    have e24 : lam 24 = 1 / 2 ^ (0 : ℕ) := by rw [hid 0, h0]
    have e48 : lam 48 = 1 / 2 ^ (0 + 24) := by
      simp only [hid 24, e24, div_div, ← pow_add]
    have e72 : lam 72 = 1 / 2 ^ (0 + 24 + 48) := by
      simp only [hid 48, e48, div_div, ← pow_add]
    have e96 : lam 96 = 1 / 2 ^ (0 + 24 + 48 + 72) := by
      simp only [hid 72, e72, div_div, ← pow_add]
    have e120 : lam 120 = 1 / 2 ^ (0 + 24 + 48 + 72 + 96) := by
      simp only [hid 96, e96, div_div, ← pow_add]
    have e144 : lam 144 = 1 / 2 ^ (0 + 24 + 48 + 72 + 96 + 120) := by
      simp only [hid 120, e120, div_div, ← pow_add]
    have e168 : lam 168 = 1 / 2 ^ (0 + 24 + 48 + 72 + 96 + 120 + 144) := by
      simp only [hid 144, e144, div_div, ← pow_add]
    have e192 : lam 192 = 1 / 2 ^ (0 + 24 + 48 + 72 + 96 + 120 + 144 + 168) := by
      simp only [hid 168, e168, div_div, ← pow_add]
    have e216 : lam 216 =
        1 / 2 ^ (0 + 24 + 48 + 72 + 96 + 120 + 144 + 168 + 192) := by
      simp only [hid 192, e192, div_div, ← pow_add]
    rw [e216]
  -- c is the covolume of the laminated lattice in dimension 216
  let c : ℝ := (volume (ZSpan.fundamentalDomain (b 192))).toReal
  have hc2 : c ^ 2 = (1:ℝ) / 2 ^ 864 := by
    have h := hcov 192
    rw [h216] at h
    exact h.symm
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  -- c is smaller than the volume of the unit ball in dimension 216
  have hcV : c < Real.pi ^ 108 / (Nat.factorial 108 : ℝ) := by
    have hfac : (Nat.factorial 108 : ℝ) < (2:ℝ) ^ 432 * (3:ℝ) ^ 108 := by
      have h : Nat.factorial 108 < 2 ^ 432 * 3 ^ 108 := by decide
      exact_mod_cast h
    have hpi : (3:ℝ) ^ 108 < Real.pi ^ 108 :=
      pow_lt_pow_left₀ Real.pi_gt_three (by norm_num) (by norm_num)
    have hpow : (Nat.factorial 108 : ℝ) < (2:ℝ) ^ 432 * Real.pi ^ 108 := by
      calc (Nat.factorial 108 : ℝ) < (2:ℝ) ^ 432 * (3:ℝ) ^ 108 := hfac
        _ < (2:ℝ) ^ 432 * Real.pi ^ 108 :=
              mul_lt_mul_of_pos_left hpi (by positivity)
    have hV : (1:ℝ) / 2 ^ 432 < Real.pi ^ 108 / (Nat.factorial 108 : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      simpa [mul_comm] using hpow
    have hVpos : 0 < Real.pi ^ 108 / (Nat.factorial 108 : ℝ) := by
      apply div_pos (by positivity)
      exact_mod_cast Nat.factorial_pos 108
    have h432 : ((1:ℝ) / 2 ^ 432) ^ 2 = (1:ℝ) / 2 ^ 864 := by
      rw [div_pow, one_pow, ← pow_mul]
    have hsq : c ^ 2 < (Real.pi ^ 108 / (Nat.factorial 108 : ℝ)) ^ 2 := by
      rw [hc2, ← h432]
      exact pow_lt_pow_left₀ hV (by positivity) (by norm_num)
    have hs := sq_lt_sq.mp hsq
    rwa [abs_of_nonneg hc, abs_of_nonneg hVpos.le] at hs
  -- a fundamental domain of the lattice has finite volume
  have hvol_lt : volume (ZSpan.fundamentalDomain (b 192)) ≠ ⊤ := by
    intro htop
    have hc0 : c = 0 := by
      rw [show c = (volume (ZSpan.fundamentalDomain (b 192))).toReal from rfl, htop]
      exact ENNReal.toReal_top
    rw [hc0] at hc2
    have h0sq : (0:ℝ) ^ 2 = 0 := by norm_num
    rw [h0sq] at hc2
    have hpos : (0:ℝ) < 1 / 2 ^ 864 := by positivity
    linarith
  have hvol : volume (ZSpan.fundamentalDomain (b 192)) = ENNReal.ofReal c := by
    exact (ENNReal.ofReal_toReal hvol_lt).symm
  have hball : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 216)) 2) =
      ENNReal.ofReal ((2:ℝ) ^ 216 * (Real.pi ^ 108 / (Nat.factorial 108 : ℝ))) := by
    rw [InnerProductSpace.volume_ball_of_dim_even (k := 108) (by simp) (0) 2]
    rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 216)) = 216 from by simp]
    rw [← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2)]
    rw [← ENNReal.ofReal_mul (by positivity)]
  -- Minkowski's convex body theorem on the ball of radius 2
  haveI : Countable (Submodule.span ℤ (Set.range (b 192))).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range (b 192)))
    infer_instance
  have hminkH : volume (ZSpan.fundamentalDomain (b 192)) *
        (2:ENNReal) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 216))
      < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 216)) 2) := by
    rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 216)) = 216 from by simp]
    rw [hvol, hball]
    have h2 : (2:ENNReal) ^ 216 = ENNReal.ofReal ((2:ℝ) ^ 216) := by norm_num
    rw [h2, ← ENNReal.ofReal_mul hc]
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    rw [mul_comm ((2:ℝ) ^ 216) (Real.pi ^ 108 / (Nat.factorial 108 : ℝ))]
    exact mul_lt_mul_of_pos_right hcV (by positivity)
  obtain ⟨x, hxne, hxmem⟩ := MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (E := EuclideanSpace ℝ (Fin 216)) (μ := (volume : Measure (EuclideanSpace ℝ (Fin 216))))
      (L := (Submodule.span ℤ (Set.range (b 192))).toAddSubgroup)
      (F := ZSpan.fundamentalDomain (b 192))
      (s := Metric.ball (0 : EuclideanSpace ℝ (Fin 216)) 2)
      (ZSpan.isAddFundamentalDomain' (b 192) volume)
      (by intro y hy; simpa [Metric.mem_ball, dist_eq_norm] using hy)
      (convex_ball (0 : EuclideanSpace ℝ (Fin 216)) 2) hminkH
  have hnorm_lt : ‖(x : EuclideanSpace ℝ (Fin 216))‖ < 2 := by
    have h := hxmem
    simpa [Metric.mem_ball, dist_eq_norm] using h
  have hx0 : (x : EuclideanSpace ℝ (Fin 216)) ≠ 0 := by
    intro hzero
    exact hxne (Subtype.coe_injective hzero)
  have hge : 2 ≤ ‖(x : EuclideanSpace ℝ (Fin 216))‖ := hmin 192 x x.2 hx0
  linarith
