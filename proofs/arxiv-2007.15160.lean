import OMAStatements.S_arxiv_2007_15160

open Filter Asymptotics OMA.S_arxiv_2007_15160

private lemma countFamily_sub_bound {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    |countFamily a σ - σ / a| ≤ 1 := by
  unfold countFamily
  have hpos : 0 < σ / a := div_pos hσ ha
  have hceil_pos : 1 ≤ Nat.ceil (σ / a) := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
  have hset : {n : ℕ | 0 < n ∧ (n : ℝ) * a < σ} =
      ((Finset.Ico 1 (Nat.ceil (σ / a)) : Finset ℕ) : Set ℕ) := by
    ext n
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_Ico]
    constructor
    · rintro ⟨hn0, hna⟩
      refine ⟨hn0, Nat.lt_ceil.mpr ?_⟩
      exact (lt_div_iff₀ ha).mpr hna
    · rintro ⟨hn1, hnc⟩
      refine ⟨hn1, (lt_div_iff₀ ha).mp (Nat.lt_ceil.mp hnc)⟩
  rw [hset, Set.ncard_coe_finset, Nat.card_Ico]
  have hcast : ((Nat.ceil (σ / a) - 1 : ℕ) : ℝ) = (Nat.ceil (σ / a) : ℝ) - 1 := by
    rw [Nat.cast_sub hceil_pos, Nat.cast_one]
  rw [hcast]
  have hle : σ / a ≤ (Nat.ceil (σ / a) : ℝ) := Nat.le_ceil (σ / a)
  have hlt : (Nat.ceil (σ / a) : ℝ) < σ / a + 1 := Nat.ceil_lt_add_one (le_of_lt hpos)
  rw [abs_le]
  constructor <;> linarith

private lemma cornerSine_pos {q m : ℕ} (hq : 1 ≤ q) (hm : m < q / 2) :
    0 < cornerSine q m := by
  unfold cornerSine
  apply Real.sin_pos_of_pos_of_lt_pi
  · have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  · have hqpos : (0 : ℝ) < 2 * (q : ℝ) := by
      have : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
      linarith
    have h2m : 2 * (m : ℝ) + 1 < 2 * (q : ℝ) := by
      have : 2 * m + 1 < 2 * q := by omega
      exact_mod_cast this
    have hdiv : (2 * (m : ℝ) + 1) / (2 * (q : ℝ)) < 1 := (div_lt_one hqpos).mpr h2m
    have heq : (2 * (m : ℝ) + 1) * (Real.pi / (2 * (q : ℝ))) =
        (2 * (m : ℝ) + 1) / (2 * (q : ℝ)) * Real.pi := by ring
    rw [heq]
    nlinarith [Real.pi_pos]

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_15160.main := by
  intro q r hq hr _ M hM
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 + (q / 2 : ℕ) + (r / 2 : ℕ), ?_⟩
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with σ hσ
  simp only [Real.norm_eq_abs, abs_one, mul_one]
  unfold edgeCount
  have hrewrite :
      ((((q * r) % 2 : ℕ) : ℝ) * countFamily (Real.pi / M) σ +
        (∑ m ∈ Finset.range (q / 2), countFamily (Real.pi * cornerSine q m / M) σ) +
        ∑ m ∈ Finset.range (r / 2), countFamily (Real.pi * cornerSine r m / M) σ) -
      ((((q * r) % 2 : ℕ) : ℝ) * (M * σ / Real.pi) +
        (∑ m ∈ Finset.range (q / 2), M * σ / (Real.pi * cornerSine q m)) +
        ∑ m ∈ Finset.range (r / 2), M * σ / (Real.pi * cornerSine r m)) =
      (((q * r) % 2 : ℕ) : ℝ) * (countFamily (Real.pi / M) σ - σ / (Real.pi / M)) +
      (∑ m ∈ Finset.range (q / 2),
        (countFamily (Real.pi * cornerSine q m / M) σ - σ / (Real.pi * cornerSine q m / M))) +
      (∑ m ∈ Finset.range (r / 2),
        (countFamily (Real.pi * cornerSine r m / M) σ - σ / (Real.pi * cornerSine r m / M))) := by
    have hdiv1 : σ / (Real.pi / M) = M * σ / Real.pi := by field_simp
    have hdivq : ∀ m ∈ Finset.range (q / 2),
        σ / (Real.pi * cornerSine q m / M) = M * σ / (Real.pi * cornerSine q m) := by
      intro m _; field_simp
    have hdivr : ∀ m ∈ Finset.range (r / 2),
        σ / (Real.pi * cornerSine r m / M) = M * σ / (Real.pi * cornerSine r m) := by
      intro m _; field_simp
    rw [hdiv1, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl hdivq, Finset.sum_congr rfl hdivr]
    ring
  rw [hrewrite]
  have h1 : |(((q * r) % 2 : ℕ) : ℝ) * (countFamily (Real.pi / M) σ - σ / (Real.pi / M))| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hmod : (((q * r) % 2 : ℕ) : ℝ) ≤ 1 := by
      have : (q * r) % 2 ≤ 1 := by omega
      exact_mod_cast this
    have hb := countFamily_sub_bound (div_pos Real.pi_pos hM) hσ
    nlinarith [abs_nonneg (countFamily (Real.pi / M) σ - σ / (Real.pi / M))]
  have h2 : |∑ m ∈ Finset.range (q / 2),
      (countFamily (Real.pi * cornerSine q m / M) σ - σ / (Real.pi * cornerSine q m / M))| ≤
      ((q / 2 : ℕ) : ℝ) := by
    calc |∑ m ∈ Finset.range (q / 2), _|
        ≤ ∑ m ∈ Finset.range (q / 2),
          |countFamily (Real.pi * cornerSine q m / M) σ - σ / (Real.pi * cornerSine q m / M)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Finset.range (q / 2), (1 : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hcs := cornerSine_pos hq (Finset.mem_range.mp hm)
          exact countFamily_sub_bound (div_pos (mul_pos Real.pi_pos hcs) hM) hσ
      _ = ((q / 2 : ℕ) : ℝ) := by simp
  have h3 : |∑ m ∈ Finset.range (r / 2),
      (countFamily (Real.pi * cornerSine r m / M) σ - σ / (Real.pi * cornerSine r m / M))| ≤
      ((r / 2 : ℕ) : ℝ) := by
    calc |∑ m ∈ Finset.range (r / 2), _|
        ≤ ∑ m ∈ Finset.range (r / 2),
          |countFamily (Real.pi * cornerSine r m / M) σ - σ / (Real.pi * cornerSine r m / M)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Finset.range (r / 2), (1 : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hcs := cornerSine_pos hr (Finset.mem_range.mp hm)
          exact countFamily_sub_bound (div_pos (mul_pos Real.pi_pos hcs) hM) hσ
      _ = ((r / 2 : ℕ) : ℝ) := by simp
  have htri1 := abs_add_le
    ((((q * r) % 2 : ℕ) : ℝ) * (countFamily (Real.pi / M) σ - σ / (Real.pi / M)) +
      ∑ m ∈ Finset.range (q / 2),
        (countFamily (Real.pi * cornerSine q m / M) σ - σ / (Real.pi * cornerSine q m / M)))
    (∑ m ∈ Finset.range (r / 2),
      (countFamily (Real.pi * cornerSine r m / M) σ - σ / (Real.pi * cornerSine r m / M)))
  have htri2 := abs_add_le
    ((((q * r) % 2 : ℕ) : ℝ) * (countFamily (Real.pi / M) σ - σ / (Real.pi / M)))
    (∑ m ∈ Finset.range (q / 2),
      (countFamily (Real.pi * cornerSine q m / M) σ - σ / (Real.pi * cornerSine q m / M)))
  linarith
