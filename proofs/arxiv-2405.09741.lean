import OMAStatements.S_arxiv_2405_09741

-- Problem: Infinite differentiability of the free energy for a Derrida-Retaux system
-- Upstream: formal-conjectures statements/arxiv-2405.09741.lean:0 (declaration OMA.S_arxiv_2405_09741.main)
-- Credit: @pich (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped ENNReal NNReal

theorem dr_pmf_le_one (μ : PMF ℕ) (k : ℕ) : μ k ≤ 1 := by
  first
    | exact PMF.coe_le_one μ k
    | exact (ENNReal.le_tsum k).trans (PMF.tsum_coe μ).le

theorem dr_mass_nonneg (μ : PMF ℕ) (k : ℕ) :
    0 ≤ OMA.S_arxiv_2405_09741.mass μ k :=
  ENNReal.toReal_nonneg

theorem dr_mass_le_one (μ : PMF ℕ) (k : ℕ) :
    OMA.S_arxiv_2405_09741.mass μ k ≤ 1 := by
  unfold OMA.S_arxiv_2405_09741.mass
  have h := ENNReal.toReal_mono ENNReal.one_ne_top (dr_pmf_le_one μ k)
  simpa using h

theorem dr_map_zero (μ : PMF ℕ) (x : ℕ) (hx : 3 ≤ x) :
    (μ.map fun y => x + y - 1) 1 = 0 := by
  have hne : ∀ a : ℕ, ¬ ((1 : ℕ) = x + a - 1) := fun a => by omega
  rw [PMF.map_apply]
  first
    | simp [hne]
    | (refine (tsum_congr fun a => ?_).trans tsum_zero; split_ifs with h; exact absurd h (hne a); rfl)

theorem dr_map_zero_zero (μ : PMF ℕ) : (μ.map fun y => 0 + y - 1) 1 = μ 2 := by
  rw [PMF.map_apply, tsum_eq_single 2]
  · simp
  · intro a ha
    split_ifs with h
    · exact absurd h (by omega)
    all_goals rfl

theorem dr_map_one_one (μ : PMF ℕ) : (μ.map fun y => 1 + y - 1) 1 = μ 1 := by
  rw [PMF.map_apply, tsum_eq_single 1]
  · simp
  · intro a ha
    split_ifs with h
    · exact absurd h (by omega)
    all_goals rfl

theorem dr_map_two_zero (μ : PMF ℕ) : (μ.map fun y => 2 + y - 1) 1 = μ 0 := by
  rw [PMF.map_apply, tsum_eq_single 0]
  · simp
  · intro a ha
    split_ifs with h
    · exact absurd h (by omega)
    all_goals rfl

theorem dr_step_ennreal (μ : PMF ℕ) :
    OMA.S_arxiv_2405_09741.binaryStep μ 1 = μ 1 * μ 1 + μ 0 * μ 2 + μ 2 * μ 0 := by
  unfold OMA.S_arxiv_2405_09741.binaryStep
  simp only [PMF.bind_apply]
  rw [tsum_eq_sum (s := Finset.range 3)]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, dr_map_two_zero, dr_map_one_one, dr_map_zero_zero]
    ring
  · intro x hx
    have hx' : 3 ≤ x := by simpa using hx
    simp only [dr_map_zero μ x hx', mul_zero]

theorem dr_initial_one (ν : PMF ℕ) (p : NNReal) (hp : p ≤ 1) :
    OMA.S_arxiv_2405_09741.initial ν p hp 1 = (p : ENNReal) * ν 1 := by
  dsimp only [OMA.S_arxiv_2405_09741.initial]
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp

theorem dr_step_real (μ : PMF ℕ) :
    OMA.S_arxiv_2405_09741.mass (OMA.S_arxiv_2405_09741.binaryStep μ) 1
      ≤ OMA.S_arxiv_2405_09741.mass μ 1 ^ 2
        + (1 - OMA.S_arxiv_2405_09741.mass μ 1) ^ 2 / 2 := by
  have hfin : ∀ k, μ k ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (dr_pmf_le_one μ k)
  have hsum : μ 0 + μ 1 + μ 2 ≤ 1 := by
    have h : ∑ x ∈ Finset.range 3, μ x ≤ ∑' x, μ x := ENNReal.sum_le_tsum _
    rw [PMF.tsum_coe] at h
    simpa [Finset.sum_range_succ] using h
  have hr : OMA.S_arxiv_2405_09741.mass μ 0 + OMA.S_arxiv_2405_09741.mass μ 1
      + OMA.S_arxiv_2405_09741.mass μ 2 ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hsum
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hfin 0, hfin 1⟩) (hfin 2),
      ENNReal.toReal_add (hfin 0) (hfin 1), ENNReal.toReal_one] at h
    exact h
  have hkey : OMA.S_arxiv_2405_09741.mass (OMA.S_arxiv_2405_09741.binaryStep μ) 1
      = OMA.S_arxiv_2405_09741.mass μ 1 * OMA.S_arxiv_2405_09741.mass μ 1
        + OMA.S_arxiv_2405_09741.mass μ 0 * OMA.S_arxiv_2405_09741.mass μ 2
        + OMA.S_arxiv_2405_09741.mass μ 2 * OMA.S_arxiv_2405_09741.mass μ 0 := by
    unfold OMA.S_arxiv_2405_09741.mass
    rw [dr_step_ennreal μ,
      ENNReal.toReal_add
        (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (hfin 1) (hfin 1),
          ENNReal.mul_ne_top (hfin 0) (hfin 2)⟩)
        (ENNReal.mul_ne_top (hfin 2) (hfin 0)),
      ENNReal.toReal_add (ENNReal.mul_ne_top (hfin 1) (hfin 1))
        (ENNReal.mul_ne_top (hfin 0) (hfin 2)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]
  rw [hkey]
  have h0nn : 0 ≤ OMA.S_arxiv_2405_09741.mass μ 0 := dr_mass_nonneg μ 0
  have h2nn : 0 ≤ OMA.S_arxiv_2405_09741.mass μ 2 := dr_mass_nonneg μ 2
  have hs : OMA.S_arxiv_2405_09741.mass μ 0 + OMA.S_arxiv_2405_09741.mass μ 2
      ≤ 1 - OMA.S_arxiv_2405_09741.mass μ 1 := by linarith
  have hsq : (OMA.S_arxiv_2405_09741.mass μ 0 + OMA.S_arxiv_2405_09741.mass μ 2) ^ 2
      ≤ (1 - OMA.S_arxiv_2405_09741.mass μ 1) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hs)
      (by linarith : (0 : ℝ) ≤ 1 - OMA.S_arxiv_2405_09741.mass μ 1
        + (OMA.S_arxiv_2405_09741.mass μ 0 + OMA.S_arxiv_2405_09741.mass μ 2))]
  nlinarith [sq_nonneg (OMA.S_arxiv_2405_09741.mass μ 0 - OMA.S_arxiv_2405_09741.mass μ 2), hsq]

theorem dr_init_bound (ν : PMF ℕ) (p : NNReal) (hp : p ≤ 1) :
    OMA.S_arxiv_2405_09741.mass (OMA.S_arxiv_2405_09741.initial ν p hp) 1
      ≤ 1 - OMA.S_arxiv_2405_09741.tailMass ν := by
  have hm : OMA.S_arxiv_2405_09741.mass (OMA.S_arxiv_2405_09741.initial ν p hp) 1
      = (p : ℝ) * OMA.S_arxiv_2405_09741.mass ν 1 := by
    unfold OMA.S_arxiv_2405_09741.mass
    rw [dr_initial_one, ENNReal.toReal_mul, ENNReal.coe_toReal]
  have hdisj : Disjoint (Set.Ici 2) ({1} : Set ℕ) := by
    rw [Set.disjoint_singleton_right]
    simp
  have hu : ν.toMeasure (Set.Ici 2 ∪ {1})
      = ν.toMeasure (Set.Ici 2) + ν.toMeasure {1} :=
    MeasureTheory.measure_union hdisj (measurableSet_singleton 1)
  have hle : ν.toMeasure (Set.Ici 2) + ν.toMeasure {1} ≤ 1 := by
    rw [← hu]
    exact MeasureTheory.prob_le_one
  rw [PMF.toMeasure_apply_singleton ν 1 (measurableSet_singleton 1)] at hle
  have hfin1 : ν.toMeasure (Set.Ici 2) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans le_self_add hle)
  have hfin2 : ν 1 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans le_add_self hle)
  have hr := ENNReal.toReal_mono ENNReal.one_ne_top hle
  rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_one] at hr
  have hr' : OMA.S_arxiv_2405_09741.tailMass ν + OMA.S_arxiv_2405_09741.mass ν 1 ≤ 1 := hr
  have hm1 : 0 ≤ OMA.S_arxiv_2405_09741.mass ν 1 := dr_mass_nonneg ν 1
  have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast hp
  rw [hm]
  nlinarith [mul_nonneg (sub_nonneg.2 hp1) hm1]

theorem dr_log_bound (c : ℝ) (hc : 0 < c) :
    (1 : ℝ) < (5 / 4 : ℝ) ^ (⌊Real.logb (5 / 4) (1 / c)⌋₊ + 1) * c := by
  have hL : Real.logb (5 / 4) (1 / c) < ((⌊Real.logb (5 / 4) (1 / c)⌋₊ : ℕ) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have h2 : 1 / c < (5 / 4 : ℝ) ^ (((⌊Real.logb (5 / 4) (1 / c)⌋₊ : ℕ) : ℝ) + 1) :=
    (Real.logb_lt_iff_lt_rpow (by norm_num) (one_div_pos.mpr hc)).1 hL
  have h3 : ((⌊Real.logb (5 / 4) (1 / c)⌋₊ : ℕ) : ℝ) + 1
      = ((⌊Real.logb (5 / 4) (1 / c)⌋₊ + 1 : ℕ) : ℝ) := (Nat.cast_succ _).symm
  rw [h3, Real.rpow_natCast] at h2
  exact (div_lt_iff₀ hc).1 h2

theorem dr_core (β : ℕ → ℝ) (c : ℝ) (N : ℕ)
    (h01 : ∀ n, 0 ≤ β n ∧ β n ≤ 1)
    (hstep : ∀ n, β (n + 1) ≤ β n ^ 2 + (1 - β n) ^ 2 / 2)
    (h0 : β 0 ≤ 1 - c)
    (hN : (1 : ℝ) < (5 / 4 : ℝ) ^ (N + 1) * c) :
    ∀ n, N + 1 ≤ n → β n ≤ 1 / 2 := by
  have hinv : ∀ n, β n ≤ 1 / 2 → β (n + 1) ≤ 1 / 2 := by
    intro n hn
    have h1 := hstep n
    have h2 := (h01 n).1
    nlinarith [mul_nonneg h2 (by linarith : (0 : ℝ) ≤ 2 - 3 * β n)]
  have hgrow : ∀ n, 1 / 2 ≤ β n → (5 / 4 : ℝ) * (1 - β n) ≤ 1 - β (n + 1) := by
    intro n hn
    have h1 := hstep n
    have h2 := (h01 n).2
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - β n)
      (by linarith : (0 : ℝ) ≤ β n - 1 / 2)]
  have hfwd : ∀ k, β k ≤ 1 / 2 ∨ (5 / 4 : ℝ) ^ k * c ≤ 1 - β k := by
    intro k
    induction k with
    | zero =>
      right
      rw [pow_zero, one_mul]
      linarith
    | succ k ih =>
      by_cases hb : β k ≤ 1 / 2
      · exact Or.inl (hinv k hb)
      · right
        have hk : 1 / 2 ≤ β k := (not_le.1 hb).le
        rcases ih with h | h
        · exact absurd h hb
        · have hg := hgrow k hk
          rw [pow_succ]
          nlinarith [h, hg]
  have hM : β (N + 1) ≤ 1 / 2 := by
    rcases hfwd (N + 1) with h | h
    · exact h
    · exfalso
      linarith [(h01 (N + 1)).1]
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hM
  | succ k _ ih => exact hinv k ih

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_09741.main := by
  intro ν p hp _ hc n hn
  have hstep : ∀ m,
      OMA.S_arxiv_2405_09741.mass
          (OMA.S_arxiv_2405_09741.binaryStep^[m + 1]
            (OMA.S_arxiv_2405_09741.initial ν p hp)) 1
        ≤ OMA.S_arxiv_2405_09741.mass
              (OMA.S_arxiv_2405_09741.binaryStep^[m]
                (OMA.S_arxiv_2405_09741.initial ν p hp)) 1 ^ 2
          + (1 - OMA.S_arxiv_2405_09741.mass
              (OMA.S_arxiv_2405_09741.binaryStep^[m]
                (OMA.S_arxiv_2405_09741.initial ν p hp)) 1) ^ 2 / 2 := by
    intro m
    rw [Function.iterate_succ_apply']
    exact dr_step_real _
  have h0 : OMA.S_arxiv_2405_09741.mass
      (OMA.S_arxiv_2405_09741.binaryStep^[0]
        (OMA.S_arxiv_2405_09741.initial ν p hp)) 1
      ≤ 1 - OMA.S_arxiv_2405_09741.tailMass ν := by
    rw [Function.iterate_zero_apply]
    exact dr_init_bound ν p hp
  have hcore := dr_core
    (fun m => OMA.S_arxiv_2405_09741.mass
      (OMA.S_arxiv_2405_09741.binaryStep^[m]
        (OMA.S_arxiv_2405_09741.initial ν p hp)) 1)
    (OMA.S_arxiv_2405_09741.tailMass ν)
    ⌊Real.logb (5 / 4) (1 / OMA.S_arxiv_2405_09741.tailMass ν)⌋₊
    (fun m => ⟨dr_mass_nonneg _ _, dr_mass_le_one _ _⟩)
    hstep h0 (dr_log_bound _ hc)
  exact hcore n hn
