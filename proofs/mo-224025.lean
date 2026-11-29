import OMAStatements.S_mo_224025

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_224025.main) := by
  intro hmain
  let f : ℝ → ℝ := fun t =>
    2 * t - 24 + Real.sqrt ((t - 3) ^ 2 + 16) + Real.sqrt ((t + 3) ^ 2 + 16)
  have hf_cont : Continuous f := by
    dsimp only [f]
    refine (((continuous_const.mul continuous_id).sub continuous_const).add ?_).add ?_
    · exact Real.continuous_sqrt.comp (((continuous_id.sub continuous_const).pow 2).add continuous_const)
    · exact Real.continuous_sqrt.comp (((continuous_id.add continuous_const).pow 2).add continuous_const)
  have hf5 : f 5 < 0 := by
    have h80 : Real.sqrt 80 = 2 * Real.sqrt 20 := by
      rw [show (80 : ℝ) = 2 ^ 2 * 20 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have hval : f 5 = 3 * Real.sqrt 20 - 14 := by
      dsimp only [f]
      rw [show (5 - 3 : ℝ) ^ 2 + 16 = 20 by norm_num,
        show (5 + 3 : ℝ) ^ 2 + 16 = 80 by norm_num, h80]
      ring
    rw [hval]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 20), Real.sqrt_nonneg 20]
  have hf6 : 0 < f 6 := by
    have h25 : Real.sqrt 25 = 5 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hval : f 6 = Real.sqrt 97 - 7 := by
      dsimp only [f]
      rw [show (6 - 3 : ℝ) ^ 2 + 16 = 25 by norm_num,
        show (6 + 3 : ℝ) ^ 2 + 16 = 97 by norm_num, h25]
      ring
    rw [hval]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 97), Real.sqrt_nonneg 97]
  obtain ⟨t, ht_mem, hft⟩ := intermediate_value_Icc (by norm_num : (5 : ℝ) ≤ 6) hf_cont.continuousOn
    ⟨hf5.le, hf6.le⟩
  have ht5 : 5 < t := lt_of_le_of_ne ht_mem.1 fun h => by rw [← h] at hft; linarith
  let A : Fin 6 → ℝ × ℝ := ![(3, 4), (3, -4), (-3, 4), (-3, -4), (t, 0), (-t, 0)]
  have hA_inj : Function.Injective A := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢ <;> linarith
  have hdist_sq : ∀ p q : ℝ × ℝ, ∀ d : ℝ, 0 ≤ d →
      (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = d ^ 2 → OMA.S_mo_224025.planeDist p q = d :=
    fun p q d hd h => by rw [OMA.S_mo_224025.planeDist, h, Real.sqrt_sq hd]
  have hdist_eq : ∀ p q : ℝ × ℝ, ∀ s : ℝ,
      (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = s → OMA.S_mo_224025.planeDist p q = Real.sqrt s :=
    fun p q s h => by rw [OMA.S_mo_224025.planeDist, h]
  have hsum6 : ∀ g : Fin 6 → ℝ, ∑ j : Fin 6, g j = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 :=
    fun g => by simp [Fin.sum_univ_succ]; ring
  let d1 : ℝ := Real.sqrt ((t - 3) ^ 2 + 16)
  let d2 : ℝ := Real.sqrt ((t + 3) ^ 2 + 16)
  have hft' : 2 * t + d1 + d2 = 24 := by dsimp only [f, d1, d2] at hft ⊢; linarith
  have hall : ∀ i : Fin 6, OMA.S_mo_224025.distanceSum A i = 24 + d1 + d2 := by
    intro i
    rw [OMA.S_mo_224025.distanceSum, hsum6]
    fin_cases i
    · change OMA.S_mo_224025.planeDist (3, 4) (3, 4) + OMA.S_mo_224025.planeDist (3, 4) (3, -4) +
        OMA.S_mo_224025.planeDist (3, 4) (-3, 4) + OMA.S_mo_224025.planeDist (3, 4) (-3, -4) +
        OMA.S_mo_224025.planeDist (3, 4) (t, 0) + OMA.S_mo_224025.planeDist (3, 4) (-t, 0) = _
      rw [hdist_sq _ _ 0 le_rfl (by norm_num), hdist_sq _ _ 8 (by norm_num) (by norm_num),
        hdist_sq _ _ 6 (by norm_num) (by norm_num), hdist_sq _ _ 10 (by norm_num) (by norm_num),
        hdist_eq _ _ ((t - 3) ^ 2 + 16) (by ring), hdist_eq _ _ ((t + 3) ^ 2 + 16) (by ring)]
      dsimp only [d1, d2]; ring
    · change OMA.S_mo_224025.planeDist (3, -4) (3, 4) + OMA.S_mo_224025.planeDist (3, -4) (3, -4) +
        OMA.S_mo_224025.planeDist (3, -4) (-3, 4) + OMA.S_mo_224025.planeDist (3, -4) (-3, -4) +
        OMA.S_mo_224025.planeDist (3, -4) (t, 0) + OMA.S_mo_224025.planeDist (3, -4) (-t, 0) = _
      rw [hdist_sq _ _ 8 (by norm_num) (by norm_num), hdist_sq _ _ 0 le_rfl (by norm_num),
        hdist_sq _ _ 10 (by norm_num) (by norm_num), hdist_sq _ _ 6 (by norm_num) (by norm_num),
        hdist_eq _ _ ((t - 3) ^ 2 + 16) (by ring), hdist_eq _ _ ((t + 3) ^ 2 + 16) (by ring)]
      dsimp only [d1, d2]; ring
    · change OMA.S_mo_224025.planeDist (-3, 4) (3, 4) + OMA.S_mo_224025.planeDist (-3, 4) (3, -4) +
        OMA.S_mo_224025.planeDist (-3, 4) (-3, 4) + OMA.S_mo_224025.planeDist (-3, 4) (-3, -4) +
        OMA.S_mo_224025.planeDist (-3, 4) (t, 0) + OMA.S_mo_224025.planeDist (-3, 4) (-t, 0) = _
      rw [hdist_sq _ _ 6 (by norm_num) (by norm_num), hdist_sq _ _ 10 (by norm_num) (by norm_num),
        hdist_sq _ _ 0 le_rfl (by norm_num), hdist_sq _ _ 8 (by norm_num) (by norm_num),
        hdist_eq _ _ ((t + 3) ^ 2 + 16) (by ring), hdist_eq _ _ ((t - 3) ^ 2 + 16) (by ring)]
      dsimp only [d1, d2]; ring
    · change OMA.S_mo_224025.planeDist (-3, -4) (3, 4) + OMA.S_mo_224025.planeDist (-3, -4) (3, -4) +
        OMA.S_mo_224025.planeDist (-3, -4) (-3, 4) + OMA.S_mo_224025.planeDist (-3, -4) (-3, -4) +
        OMA.S_mo_224025.planeDist (-3, -4) (t, 0) + OMA.S_mo_224025.planeDist (-3, -4) (-t, 0) = _
      rw [hdist_sq _ _ 10 (by norm_num) (by norm_num), hdist_sq _ _ 6 (by norm_num) (by norm_num),
        hdist_sq _ _ 8 (by norm_num) (by norm_num), hdist_sq _ _ 0 le_rfl (by norm_num),
        hdist_eq _ _ ((t + 3) ^ 2 + 16) (by ring), hdist_eq _ _ ((t - 3) ^ 2 + 16) (by ring)]
      dsimp only [d1, d2]; ring
    · change OMA.S_mo_224025.planeDist (t, 0) (3, 4) + OMA.S_mo_224025.planeDist (t, 0) (3, -4) +
        OMA.S_mo_224025.planeDist (t, 0) (-3, 4) + OMA.S_mo_224025.planeDist (t, 0) (-3, -4) +
        OMA.S_mo_224025.planeDist (t, 0) (t, 0) + OMA.S_mo_224025.planeDist (t, 0) (-t, 0) = _
      rw [hdist_eq _ _ ((t - 3) ^ 2 + 16) (by ring), hdist_eq _ _ ((t - 3) ^ 2 + 16) (by ring),
        hdist_eq _ _ ((t + 3) ^ 2 + 16) (by ring), hdist_eq _ _ ((t + 3) ^ 2 + 16) (by ring),
        hdist_sq _ _ 0 le_rfl (by ring), hdist_sq _ _ (2 * t) (by linarith) (by ring)]
      dsimp only [d1, d2] at hft' ⊢; linarith
    · change OMA.S_mo_224025.planeDist (-t, 0) (3, 4) + OMA.S_mo_224025.planeDist (-t, 0) (3, -4) +
        OMA.S_mo_224025.planeDist (-t, 0) (-3, 4) + OMA.S_mo_224025.planeDist (-t, 0) (-3, -4) +
        OMA.S_mo_224025.planeDist (-t, 0) (t, 0) + OMA.S_mo_224025.planeDist (-t, 0) (-t, 0) = _
      rw [hdist_eq _ _ ((t + 3) ^ 2 + 16) (by ring), hdist_eq _ _ ((t + 3) ^ 2 + 16) (by ring),
        hdist_eq _ _ ((t - 3) ^ 2 + 16) (by ring), hdist_eq _ _ ((t - 3) ^ 2 + 16) (by ring),
        hdist_sq _ _ (2 * t) (by linarith) (by ring), hdist_sq _ _ 0 le_rfl (by ring)]
      dsimp only [d1, d2] at hft' ⊢; linarith
  obtain ⟨⟨cx, cy⟩, r, _, hcirc⟩ := hmain 6 A hA_inj (fun i j _ => (hall i).trans (hall j).symm)
  have hsq : ∀ i : Fin 6, ((A i).1 - cx) ^ 2 + ((A i).2 - cy) ^ 2 = r ^ 2 := fun i => by
    have h := congrArg (fun x : ℝ => x ^ 2) (hcirc i)
    dsimp only [OMA.S_mo_224025.planeDist] at h
    rwa [Real.sq_sqrt (by positivity)] at h
  have h0 : (3 - cx) ^ 2 + (4 - cy) ^ 2 = r ^ 2 := hsq 0
  have h1 : (3 - cx) ^ 2 + (-4 - cy) ^ 2 = r ^ 2 := hsq 1
  have h2 : (-3 - cx) ^ 2 + (4 - cy) ^ 2 = r ^ 2 := hsq 2
  have h4 : (t - cx) ^ 2 + (0 - cy) ^ 2 = r ^ 2 := hsq 4
  have hcy : cy = 0 := by
    have : 16 * cy = 0 := by linear_combination h1 - h0
    linarith
  have hcx : cx = 0 := by
    have : 12 * cx = 0 := by linear_combination h2 - h0
    linarith
  rw [hcx, hcy] at h0 h4
  nlinarith
