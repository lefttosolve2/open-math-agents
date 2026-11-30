import OMAStatements.S_mo_163062

open OMA.S_mo_163062

private theorem onSegment (a A d : ℝ) (hA : 0 ≤ A) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ a - d * t + A * t ^ 2) ↔
      0 ≤ a ∧ d ≤ a + A ∧ (0 < d → d < 2 * A → d ^ 2 ≤ 4 * A * a) := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by norm_num), by linarith [h 1 (by norm_num)], ?_⟩
    intro hd hdA
    have h2A : 0 < 2 * A := by linarith
    let t := d / (2 * A)
    have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hd.le h2A.le, (div_le_iff₀ h2A).2 (by simpa using hdA.le)⟩
    have eq : 2 * A * t = d := by
      dsimp [t]
      field_simp [ne_of_gt (show 0 < A by linarith)]
    have hm := mul_nonneg hA (h t ht)
    calc
      d ^ 2 = (2 * A * t) ^ 2 := by rw [eq]
      _ ≤ 4 * A * a := by
        have hs : A * (a - d * t + A * t ^ 2) =
            A * a - (A * t) ^ 2 := by rw [← eq]; ring
        rw [hs] at hm
        nlinarith
  · rintro ⟨ha, h1, hm⟩ t ⟨ht0, ht1⟩
    by_cases hd : 0 < d
    · by_cases hdt : d < 2 * A
      · have hA' : 0 < A := by linarith
        apply nonneg_of_mul_nonneg_left _ (show 0 < 4 * A by positivity)
        nlinarith [hm hd hdt, sq_nonneg (2 * A * t - d)]
      · have hprod := mul_nonneg (sub_nonneg.2 ht1)
          (show 0 ≤ d - A * (1 + t) by
            nlinarith [mul_nonneg hA (sub_nonneg.2 ht1)])
        nlinarith
    · have hdt := mul_nonneg (neg_nonneg.2 (le_of_not_gt hd)) ht0
      have hAt := mul_nonneg hA (sq_nonneg t)
      nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_163062.main := by
  intro ι _ hι p q a b q₁₁ q₁₂ q₂₂ Q hQ
  dsimp only
  have eval (t : ℝ) (v : ℝ × ℝ) (ht : 0 ≤ t) :
      a + linearTerm b (t • v) + quadraticTerm q₁₁ q₁₂ q₂₂ (t • v) -
        Real.sqrt (squaredLength (t • v)) =
        a - (Real.sqrt (squaredLength v) - linearTerm b v) * t +
          quadraticTerm q₁₁ q₁₂ q₂₂ v * t ^ 2 := by
    have hr : squaredLength (t • v) = t ^ 2 * squaredLength v := by
      simp only [squaredLength, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hr, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht]
    simp only [linearTerm, quadraticTerm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  constructor
  · intro h
    have test i u (hu : u ∈ Set.Icc (0 : ℝ) 1) :=
      (onSegment a _ _ (hQ (edgePoint (p i) (q i) u))).mp
        (fun t ht => by
          rw [← eval t _ ht.1]
          exact h _ ⟨i, u, t, hu, ht, rfl⟩)
    obtain ⟨i⟩ := hι
    exact ⟨(test i 0 (by norm_num)).1, fun j u hu => (test j u hu).2⟩
  · rintro ⟨ha, h⟩ x ⟨i, u, t, hu, ht, rfl⟩
    rw [eval t _ ht.1]
    exact (onSegment a _ _ (hQ (edgePoint (p i) (q i) u))).mpr ⟨ha, h i u hu⟩ t ht
