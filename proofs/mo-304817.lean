import OMAStatements.S_mo_304817

open scoped BigOperators

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304817.main) := by
  intro hmain
  let s : ℝ := Real.sqrt 141
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 141 := Real.sq_sqrt (by norm_num)
  let x : Fin 4 → ℝ := ![10 / s, 4 / s, 4 / s, 3 / s]
  have hx_norm : (∑ i : Fin 4, x i ^ 2) = 1 := by
    rw [Fin.sum_univ_four]
    change (10 / s) ^ 2 + (4 / s) ^ 2 + (4 / s) ^ 2 + (3 / s) ^ 2 = 1
    simp_rw [div_pow, hs_sq]
    norm_num
  let y₀ : Fin 4 → ℤ := ![1, 1, 1, 1]
  have hy₀_adm : OMA.S_mo_304817.admissible 2 y₀ := by
    unfold OMA.S_mo_304817.admissible OMA.S_mo_304817.normSq
    rw [Fin.sum_univ_four]
    change (0 : ℤ) < 1 ^ 2 + 1 ^ 2 + 1 ^ 2 + 1 ^ 2 ∧
      (((1 ^ 2 + 1 ^ 2 + 1 ^ 2 + 1 ^ 2 : ℤ) : ℝ) ≤ 2 ^ 2)
    norm_num
  obtain ⟨y, hy_adm, hy_max, ⟨t, ht0, ht_bound⟩⟩ :=
    hmain 4 x 2 hx_norm (by norm_num) ⟨y₀, hy₀_adm⟩
  -- Compute score x y₀ = 21 / (2 * s)
  have hscore_y₀ : OMA.S_mo_304817.score x y₀ = 21 / (2 * s) := by
    unfold OMA.S_mo_304817.score OMA.S_mo_304817.normSq
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    change ((10 / s) * (1 : ℤ) + (4 / s) * (1 : ℤ) + (4 / s) * (1 : ℤ) + (3 / s) * (1 : ℤ)) /
        Real.sqrt (((1 : ℤ) ^ 2 + (1 : ℤ) ^ 2 + (1 : ℤ) ^ 2 + (1 : ℤ) ^ 2 : ℤ) : ℝ) = 21 / (2 * s)
    have h4 : Real.sqrt (((1 : ℤ) ^ 2 + (1 : ℤ) ^ 2 + (1 : ℤ) ^ 2 + (1 : ℤ) ^ 2 : ℤ) : ℝ) = 2 := by
      have : (((1 : ℤ) ^ 2 + (1 : ℤ) ^ 2 + (1 : ℤ) ^ 2 + (1 : ℤ) ^ 2 : ℤ) : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    rw [h4]
    push_cast
    field_simp [hs_pos.ne']
    ring
  -- Show that y MUST equal y₀ (every other admissible z has strictly smaller score!)
  have hy_eq : y = y₀ := by
    have hge : 21 / (2 * s) ≤ OMA.S_mo_304817.score x y := by
      rw [← hscore_y₀]
      exact hy_max y₀ hy₀_adm
    have hnorm_pos : (0 : ℤ) < OMA.S_mo_304817.normSq y := hy_adm.1
    have hnorm_le : OMA.S_mo_304817.normSq y ≤ 4 := by
      have h := hy_adm.2
      have h' : (OMA.S_mo_304817.normSq y : ℝ) ≤ (4 : ℤ) := by norm_num at h ⊢; linarith
      exact_mod_cast h'
    have hsum_y : OMA.S_mo_304817.normSq y = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
      unfold OMA.S_mo_304817.normSq
      rw [Fin.sum_univ_four]
    have hyi_le : ∀ i : Fin 4, -2 ≤ y i ∧ y i ≤ 2 := by
      intro i
      have hsq : y i ^ 2 ≤ 4 := by
        have hle : y i ^ 2 ≤ OMA.S_mo_304817.normSq y :=
          Finset.single_le_sum (f := fun j : Fin 4 => y j ^ 2)
            (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
        linarith
      constructor <;> nlinarith
    have hdot_eq : (∑ i : Fin 4, x i * (y i : ℝ)) =
        (10 * (y 0 : ℝ) + 4 * (y 1 : ℝ) + 4 * (y 2 : ℝ) + 3 * (y 3 : ℝ)) / s := by
      rw [Fin.sum_univ_four]
      change (10 / s) * (y 0 : ℝ) + (4 / s) * (y 1 : ℝ) + (4 / s) * (y 2 : ℝ) + (3 / s) * (y 3 : ℝ) = _
      ring
    -- Use integer inequality: (21 / 2)^2 * normSq y ≤ (10 y₀ + 4 y₁ + 4 y₂ + 3 y₃)^2 and dot ≥ 0
    have hnum_ge : (21 : ℝ) * Real.sqrt (OMA.S_mo_304817.normSq y : ℝ) ≤
        2 * (10 * (y 0 : ℝ) + 4 * (y 1 : ℝ) + 4 * (y 2 : ℝ) + 3 * (y 3 : ℝ)) := by
      unfold OMA.S_mo_304817.score at hge
      rw [hdot_eq] at hge
      have hsqrt_pos : 0 < Real.sqrt (OMA.S_mo_304817.normSq y : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast hnorm_pos)
      have h1 : 21 / (2 * s) ≤ (10 * (y 0 : ℝ) + 4 * (y 1 : ℝ) + 4 * (y 2 : ℝ) + 3 * (y 3 : ℝ)) /
          (s * Real.sqrt (OMA.S_mo_304817.normSq y : ℝ)) := by
        rwa [div_div] at hge
      have h2 := (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * s)
        (by positivity : (0 : ℝ) < s * Real.sqrt (OMA.S_mo_304817.normSq y : ℝ))).mp h1
      nlinarith
    have hdot_pos : 0 ≤ 10 * y 0 + 4 * y 1 + 4 * y 2 + 3 * y 3 := by
      have : (0 : ℝ) ≤ 10 * (y 0 : ℝ) + 4 * (y 1 : ℝ) + 4 * (y 2 : ℝ) + 3 * (y 3 : ℝ) := by
        have := Real.sqrt_nonneg (OMA.S_mo_304817.normSq y : ℝ)
        linarith
      exact_mod_cast this
    have hsq_ineq : 441 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) ≤
        4 * (10 * y 0 + 4 * y 1 + 4 * y 2 + 3 * y 3) ^ 2 := by
      have hR : (441 : ℝ) * (OMA.S_mo_304817.normSq y : ℝ) ≤
          4 * (10 * (y 0 : ℝ) + 4 * (y 1 : ℝ) + 4 * (y 2 : ℝ) + 3 * (y 3 : ℝ)) ^ 2 := by
        have hsq' : (21 * Real.sqrt (OMA.S_mo_304817.normSq y : ℝ)) ^ 2 ≤
            (2 * (10 * (y 0 : ℝ) + 4 * (y 1 : ℝ) + 4 * (y 2 : ℝ) + 3 * (y 3 : ℝ))) ^ 2 := by
          have hlhs_nn : 0 ≤ 21 * Real.sqrt (OMA.S_mo_304817.normSq y : ℝ) := by positivity
          nlinarith
        have hns : (0 : ℝ) ≤ (OMA.S_mo_304817.normSq y : ℝ) := by exact_mod_cast hnorm_pos.le
        rw [mul_pow, Real.sq_sqrt hns] at hsq'
        linarith
      rw [hsum_y] at hR
      exact_mod_cast hR
    -- Finite check over y 0, y 1, y 2, y 3 ∈ [-2, 2] via Fin 5 + decide!
    have hcheck : ∀ a b c d : Fin 5,
        let u0 : ℤ := (a : ℤ) - 2
        let u1 : ℤ := (b : ℤ) - 2
        let u2 : ℤ := (c : ℤ) - 2
        let u3 : ℤ := (d : ℤ) - 2
        0 < u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 →
        u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 ≤ 4 →
        0 ≤ 10 * u0 + 4 * u1 + 4 * u2 + 3 * u3 →
        441 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2) ≤
          4 * (10 * u0 + 4 * u1 + 4 * u2 + 3 * u3) ^ 2 →
        u0 = 1 ∧ u1 = 1 ∧ u2 = 1 ∧ u3 = 1 := by decide
    have hy0_range := hyi_le 0
    have hy1_range := hyi_le 1
    have hy2_range := hyi_le 2
    have hy3_range := hyi_le 3
    let a : Fin 5 := ⟨(y 0 + 2).toNat, by omega⟩
    let b : Fin 5 := ⟨(y 1 + 2).toNat, by omega⟩
    let c : Fin 5 := ⟨(y 2 + 2).toNat, by omega⟩
    let d : Fin 5 := ⟨(y 3 + 2).toNat, by omega⟩
    have ha : (a : ℤ) - 2 = y 0 := by dsimp [a]; omega
    have hb : (b : ℤ) - 2 = y 1 := by dsimp [b]; omega
    have hc : (c : ℤ) - 2 = y 2 := by dsimp [c]; omega
    have hd : (d : ℤ) - 2 = y 3 := by dsimp [d]; omega
    have hall : y 0 = 1 ∧ y 1 = 1 ∧ y 2 = 1 ∧ y 3 = 1 := by
      have hres := hcheck a b c d
      simp only [ha, hb, hc, hd] at hres
      exact hres (by omega) (by omega) hdot_pos hsq_ineq
    ext i
    fin_cases i <;> simp [y₀, hall]
  -- Now contradict ht_bound at i = 0 and i = 3!
  have hb0 := ht_bound 0
  have hb3 := ht_bound 3
  rw [hy_eq] at hb0 hb3
  simp only [x, y₀, Matrix.cons_val_zero, Matrix.cons_val, Int.cast_one, abs_le] at hb0 hb3
  -- From hb0: t * (10 / s) - 1 ≤ 1 / 2 → t / s ≤ 3 / 20
  -- From hb3: -1 / 2 ≤ t * (3 / s) - 1 → 1 / 6 ≤ t / s
  have h1 : t * (10 / s) ≤ 3 / 2 := by linarith [hb0.2]
  have h2 : 1 / 2 ≤ t * (3 / s) := by linarith [hb3.1]
  have hts1 : 20 * t ≤ 3 * s := by
    have := (mul_le_mul_iff_left₀ hs_pos).mpr h1
    have hmul : t * (10 / s) * s = 10 * t := by field_simp [hs_pos.ne']
    linarith
  have hts2 : s ≤ 6 * t := by
    have := (mul_le_mul_iff_left₀ hs_pos).mpr h2
    have hmul : t * (3 / s) * s = 3 * t := by field_simp [hs_pos.ne']
    linarith
  linarith
