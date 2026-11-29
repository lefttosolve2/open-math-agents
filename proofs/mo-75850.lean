import OMAStatements.S_mo_75850

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75850.main) := by
  intro hmain
  have hbdd : Bornology.IsBounded (Set.univ : Set (Set.Icc (0 : ℝ) 1)) := by
    rw [Metric.isBounded_iff]
    refine ⟨1, fun x _ y _ => ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    have hx := x.2
    have hy := y.2
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have htop := hmain ℕ (Set.Icc (0 : ℝ) 1) hbdd
  let f0 : C(ℕ, Set.Icc (0 : ℝ) 1) := ContinuousMap.const ℕ ⟨0, by norm_num⟩
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let S : Set C(ℕ, Set.Icc (0 : ℝ) 1) := {g | ∀ n, dist (f0 n) (g n) < t n}
  have hS_fine : @IsOpen C(ℕ, Set.Icc (0 : ℝ) 1)
      (OMA.S_mo_75850.fineTopology ℕ (Set.Icc (0 : ℝ) 1)) S :=
    TopologicalSpace.isOpen_generateFrom_of_mem
      ⟨f0, t, continuous_of_discreteTopology, fun n => by dsimp only [t]; positivity, rfl⟩
  rw [htop] at hS_fine
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hS_fine
  have hf0_S : f0 ∈ S := fun n => by
    rw [dist_self]
    dsimp only [t]
    positivity
  have hf0_U : UniformFun.ofFun (⇑f0) ∈ U := by
    rwa [← hU_eq] at hf0_S
  obtain ⟨r, hr0, hball⟩ := EMetric.isOpen_iff.mp hU_open (UniformFun.ofFun (⇑f0)) hf0_U
  have hmin_pos : 0 < min r 1 := lt_min hr0 zero_lt_one
  have hmin_ne : min r 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right r 1)
  have hm_pos : 0 < (min r 1).toReal := ENNReal.toReal_pos hmin_pos.ne' hmin_ne
  have hm_le1 : (min r 1).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right r 1)
  let δ : ℝ := (min r 1).toReal / 2
  have hδ_pos : 0 < δ := half_pos hm_pos
  have hδ_le1 : δ ≤ 1 := by dsimp only [δ]; linarith
  let g : C(ℕ, Set.Icc (0 : ℝ) 1) := ContinuousMap.const ℕ ⟨δ, ⟨hδ_pos.le, hδ_le1⟩⟩
  have hg_ball : UniformFun.ofFun (⇑g) ∈ Metric.eball (UniformFun.ofFun (⇑f0)) r := by
    rw [Metric.mem_eball]
    have hed : edist (UniformFun.ofFun (⇑g)) (UniformFun.ofFun (⇑f0)) ≤ ENNReal.ofReal δ := by
      rw [UniformFun.edist_le]
      intro _
      rw [edist_dist]
      change ENNReal.ofReal (dist (⟨δ, ⟨hδ_pos.le, hδ_le1⟩⟩ : Set.Icc (0 : ℝ) 1)
        ⟨0, by norm_num⟩) ≤ ENNReal.ofReal δ
      rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    have hlt : ENNReal.ofReal δ < r := by
      calc ENNReal.ofReal δ
          < ENNReal.ofReal (min r 1).toReal :=
            (ENNReal.ofReal_lt_ofReal_iff hm_pos).mpr (by dsimp only [δ]; linarith)
        _ = min r 1 := ENNReal.ofReal_toReal hmin_ne
        _ ≤ r := min_le_left r 1
    exact lt_of_le_of_lt hed hlt
  have hg_S : g ∈ S := by
    have hmem : g ∈ (fun f : C(ℕ, Set.Icc (0 : ℝ) 1) => UniformFun.ofFun (⇑f)) ⁻¹' U :=
      hball hg_ball
    rwa [hU_eq] at hmem
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hSN : dist (f0 N) (g N) < t N := hg_S N
  have hdist : dist (f0 N) (g N) = δ := by
    change dist (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ⟨δ, ⟨hδ_pos.le, hδ_le1⟩⟩ = δ
    rw [Subtype.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hδ_pos]
  rw [hdist] at hSN
  have hposN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h1 : 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN
  have h2 : δ * ((N : ℝ) + 1) < 1 := by
    have hm := mul_lt_mul_of_pos_right hSN hposN
    dsimp only [t] at hm
    rwa [one_div_mul_cancel hposN.ne'] at hm
  nlinarith
