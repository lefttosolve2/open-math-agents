import OMAStatements.S_oeis_a208327

open OMA.S_oeis_a208327

lemma a208327_sin_ne_zero (n : ℕ) (hn : 0 < n) : Real.sin (n : ℝ) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk' : (k : ℝ) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hk
    exact (ne_of_gt hn') hk.symm
  have hp : Irrational Real.pi := by
    first | exact Real.irrational_pi | exact irrational_pi
  apply hp
  refine ⟨(n : ℚ) / (k : ℚ), ?_⟩
  push_cast
  apply (div_eq_iff hk').2
  simpa [mul_comm] using hk.symm

lemma a208327_cos_ne_zero (n : ℕ) (hn : 0 < n) : Real.cos (n : ℝ) ≠ 0 := by
  intro h
  have hs := a208327_sin_ne_zero (2 * n) (by omega)
  apply hs
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.sin_two_mul, h, mul_zero]

lemma a208327_count (n : ℕ) (u : ℕ → ℝ) (x : ℝ)
    (hx : (n : ℝ) < x) (hx' : x < (n : ℝ) + 1)
    (hu : ∀ j : ℕ, (j : ℝ) ≤ u j ∧ u j ≤ (j : ℝ) + 1) :
    {j : ℕ | 0 < j ∧ u j < x}.ncard = if u n < x then n else n - 1 := by
  have hbelow (j : ℕ) (hj : j < n) : u j < x := by
    have hj' : (j : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hj
    exact ((hu j).2.trans hj').trans_lt hx
  have hub (j : ℕ) (h : u j < x) : j ≤ n := by
    by_contra! hj
    have hj' : (n : ℝ) + 1 ≤ (j : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hj
    exact (not_lt_of_ge (hj'.trans (hu j).1)) (h.trans hx')
  by_cases hn : u n < x
  · rw [if_pos hn]
    have hset : {j : ℕ | 0 < j ∧ u j < x} = Set.Ioc 0 n := by
      ext j
      change (0 < j ∧ u j < x) ↔ (0 < j ∧ j ≤ n)
      constructor
      · rintro ⟨hj, hj'⟩
        exact ⟨hj, hub j hj'⟩
      · rintro ⟨hj, hj'⟩
        rcases lt_or_eq_of_le hj' with hj' | rfl
        · exact ⟨hj, hbelow j hj'⟩
        · exact ⟨hj, hn⟩
    rw [hset, ← Finset.coe_Ioc, Set.ncard_coe_finset]
    simp [Nat.card_Ioc]
  · rw [if_neg hn]
    have hset : {j : ℕ | 0 < j ∧ u j < x} = Set.Ioo 0 n := by
      ext j
      change (0 < j ∧ u j < x) ↔ (0 < j ∧ j < n)
      constructor
      · rintro ⟨hj, hj'⟩
        refine ⟨hj, lt_of_le_of_ne (hub j hj') ?_⟩
        rintro rfl
        exact hn hj'
      · rintro ⟨hj, hj'⟩
        exact ⟨hj, hbelow j hj'⟩
    rw [hset, ← Finset.coe_Ioo, Set.ncard_coe_finset]
    simp [Nat.card_Ioo]

theorem OMA.solution : type_of% @OMA.S_oeis_a208327.main := by
  intro n hn
  have hsin := a208327_sin_ne_zero n hn
  have hcos := a208327_cos_ne_zero n hn
  have hcos₂ : Real.cos (2 * (n : ℝ)) ≠ 0 := by
    simpa [Nat.cast_mul] using a208327_cos_ne_zero (2 * n) (by omega)
  have hcpos : 0 < |Real.cos (n : ℝ)| := abs_pos.mpr hcos
  have hclt : |Real.cos (n : ℝ)| < 1 := by
    by_contra! h
    have hp : 0 ≤ (|Real.cos (n : ℝ)| - 1) * (|Real.cos (n : ℝ)| + 1) :=
      mul_nonneg (sub_nonneg.mpr h) (by positivity)
    nlinarith only [hp, sq_abs (Real.cos (n : ℝ)), sq_pos_of_ne_zero hsin,
      Real.sin_sq_add_cos_sq (n : ℝ)]
  have hdouble : Real.cos (2 * (n : ℝ)) =
      (|Real.cos (n : ℝ)| - |Real.sin (n : ℝ)|) *
      (|Real.cos (n : ℝ)| + |Real.sin (n : ℝ)|) := by
    calc
      _ = Real.cos (n : ℝ) ^ 2 - Real.sin (n : ℝ) ^ 2 := by
        rw [Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq (n : ℝ)]
      _ = _ := by
        rw [← sq_abs (Real.cos (n : ℝ)), ← sq_abs (Real.sin (n : ℝ))]
        ring
  have hsum : 0 < |Real.cos (n : ℝ)| + |Real.sin (n : ℝ)| :=
    add_pos_of_pos_of_nonneg hcpos (abs_nonneg _)
  have hcompare : g n < f n ↔ 0 < Real.cos (2 * (n : ℝ)) := by
    change (n : ℝ) + |Real.sin (n : ℝ)| < (n : ℝ) + |Real.cos (n : ℝ)| ↔ _
    rw [add_lt_add_iff_left, hdouble, mul_pos_iff_of_pos_right hsum, sub_pos]
  constructor
  · intro he
    have hab : |Real.sin (n : ℝ)| = |Real.cos (n : ℝ)| := add_left_cancel he
    apply hcos₂
    rw [hdouble, hab, sub_self, zero_mul]
  · have hfl : (n : ℝ) < f n := by
      unfold f
      linarith
    have hfu : f n < (n : ℝ) + 1 := by
      unfold f
      linarith
    have hf (j : ℕ) : (j : ℝ) ≤ f j ∧ f j ≤ (j : ℝ) + 1 := by
      unfold f
      exact ⟨le_add_of_nonneg_right (abs_nonneg _),
        add_le_add_right (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩) _⟩
    have hg (j : ℕ) : (j : ℝ) ≤ g j ∧ g j ≤ (j : ℝ) + 1 := by
      unfold g
      exact ⟨le_add_of_nonneg_right (abs_nonneg _),
        add_le_add_right (abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩) _⟩
    rw [a208327_count n f (f n) hfl hfu hf, a208327_count n g (f n) hfl hfu hg,
      if_neg (lt_irrefl (f n))]
    by_cases h : 0 < Real.cos (2 * (n : ℝ))
    · rw [if_pos (hcompare.mpr h), if_pos h]
      omega
    · rw [if_neg (fun hg' => h (hcompare.mp hg')), if_neg h]
      omega
