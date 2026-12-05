import OMAReductions.R_Erdos101_erdos_101_R53

-- Step Erdos101.erdos_101.R53.H1: hypothesis H1 of reduction Erdos101.erdos_101.R53
-- Credit: @ryanchard
-- Steiner orthologic triangles: perpendicular lines in B are full perpendicular lines,
-- and both concurrencies are equivalent to the vanishing of the same linear form.

open EuclideanGeometry

lemma oma53_lm (p q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q r : EuclideanSpace ℝ (Fin 2)) i = p i + r * (q i - p i) := by
  rw [AffineMap.lineMap_apply_module']
  simp
  ring

lemma oma53_mem {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))))
    (X : EuclideanSpace ℝ (Fin 2)) (w0 w1 : ℝ) (hw : w0 ≠ 0 ∨ w1 ≠ 0)
    (hperp : ∀ U ∈ L, (U 0 - X 0) * w0 + (U 1 - X 1) * w1 = 0)
    (hX : X ∈ L) (U : EuclideanSpace ℝ (Fin 2)) :
    U ∈ L ↔ (U 0 - X 0) * w0 + (U 1 - X 1) * w1 = 0 := by
  refine ⟨hperp U, fun hU => ?_⟩
  obtain ⟨⟨p, _, q, _, hpq, rfl⟩, _⟩ := hL
  have hp := hperp p (left_mem_affineSpan_pair ℝ p q)
  have hq := hperp q (right_mem_affineSpan_pair ℝ p q)
  have hd : q 0 - p 0 ≠ 0 ∨ q 1 - p 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hpq
    ext i
    fin_cases i
    · simp; linarith [h.1]
    · simp; linarith [h.2]
  have hdd : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 ≠ 0 := by
    rcases hd with h | h <;> positivity
  have c0 : ((U 0 - p 0) * (q 1 - p 1) - (U 1 - p 1) * (q 0 - p 0)) * w0 = 0 := by
    linear_combination (q 1 - p 1) * (hU - hp) - (U 1 - p 1) * (hq - hp)
  have c1 : ((U 0 - p 0) * (q 1 - p 1) - (U 1 - p 1) * (q 0 - p 0)) * w1 = 0 := by
    linear_combination -(q 0 - p 0) * (hU - hp) + (U 0 - p 0) * (hq - hp)
  have cr : (U 0 - p 0) * (q 1 - p 1) - (U 1 - p 1) * (q 0 - p 0) = 0 := by
    rcases hw with h | h
    · exact (mul_eq_zero.mp c0).resolve_right h
    · exact (mul_eq_zero.mp c1).resolve_right h
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    ⟨((U 0 - p 0) * (q 0 - p 0) + (U 1 - p 1) * (q 1 - p 1)) /
      ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2), ?_⟩
  ext i
  fin_cases i
  · simp only [oma53_lm]
    simp
    field_simp
    linear_combination -(q 1 - p 1) * cr
  · simp only [oma53_lm]
    simp
    field_simp
    linear_combination (q 0 - p 0) * cr

lemma oma53_solve (a b c d k1 k2 : ℝ) (h : a * d - b * c ≠ 0) :
    ∃ P : EuclideanSpace ℝ (Fin 2), P 0 * a + P 1 * b = k1 ∧ P 0 * c + P 1 * d = k2 := by
  have h' : d * a - b * c ≠ 0 := by rwa [mul_comm d a]
  refine ⟨!₂[(k1 * d - k2 * b) / (a * d - b * c), (a * k2 - c * k1) / (a * d - b * c)], ?_, ?_⟩
  · simp
    field_simp
    ring
  · simp
    field_simp
    ring

lemma oma53_conc (L₁ L₂ L₃ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (X Y Z : EuclideanSpace ℝ (Fin 2)) (a0 a1 b0 b1 c0 c1 : ℝ)
    (hc0 : c0 = -(a0 + b0)) (hc1 : c1 = -(a1 + b1)) (hdet : a0 * b1 - a1 * b0 ≠ 0)
    (m1 : ∀ U, U ∈ L₁ ↔ (U 0 - X 0) * a0 + (U 1 - X 1) * a1 = 0)
    (m2 : ∀ U, U ∈ L₂ ↔ (U 0 - Y 0) * b0 + (U 1 - Y 1) * b1 = 0)
    (m3 : ∀ U, U ∈ L₃ ↔ (U 0 - Z 0) * c0 + (U 1 - Z 1) * c1 = 0) :
    (∃ P : EuclideanSpace ℝ (Fin 2), P ∈ L₁ ∧ P ∈ L₂ ∧ P ∈ L₃) ↔
      X 0 * a0 + X 1 * a1 + (Y 0 * b0 + Y 1 * b1) + (Z 0 * c0 + Z 1 * c1) = 0 := by
  constructor
  · rintro ⟨P, h1, h2, h3⟩
    have e1 := (m1 P).mp h1
    have e2 := (m2 P).mp h2
    have e3 := (m3 P).mp h3
    subst hc0 hc1
    linear_combination -e1 - e2 - e3
  · intro hK
    obtain ⟨P, e1, e2⟩ := oma53_solve a0 a1 b0 b1 (X 0 * a0 + X 1 * a1)
      (Y 0 * b0 + Y 1 * b1) hdet
    refine ⟨P, (m1 P).mpr (by linear_combination e1), (m2 P).mpr (by linear_combination e2),
      (m3 P).mpr ?_⟩
    subst hc0 hc1
    linear_combination -e1 - e2 - hK

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R53.H1 := by
  intro S B hB A B₀ C X Y Z hΔ1 hΔ2 L₁ hL₁ L₂ hL₂ L₃ hL₃ M₁ hM₁ M₂ hM₂ M₃ hM₃
    hX1 hpL1 hY2 hpL2 hZ3 hpL3 hAM1 hpM1 hBM2 hpM2 hCM3 hpM3
  have nz : ∀ u0 u1 v0 v1 : ℝ, u0 * v1 - u1 * v0 ≠ 0 → (u0 ≠ 0 ∨ u1 ≠ 0) := by
    intro u0 u1 v0 v1 h
    by_contra h'
    push Not at h'
    apply h
    rw [h'.1, h'.2]
    ring
  have dL : (C 0 - B₀ 0) * (A 1 - C 1) - (C 1 - B₀ 1) * (A 0 - C 0) ≠ 0 := by
    intro h; apply hΔ1; linear_combination h
  have dL2 : (A 0 - C 0) * (B₀ 1 - A 1) - (A 1 - C 1) * (B₀ 0 - A 0) ≠ 0 := by
    intro h; apply hΔ1; linear_combination h
  have dL3 : (B₀ 0 - A 0) * (C 1 - B₀ 1) - (B₀ 1 - A 1) * (C 0 - B₀ 0) ≠ 0 := by
    intro h; apply hΔ1; linear_combination h
  have dM : (Z 0 - Y 0) * (X 1 - Z 1) - (Z 1 - Y 1) * (X 0 - Z 0) ≠ 0 := by
    intro h; apply hΔ2; linear_combination h
  have dM2 : (X 0 - Z 0) * (Y 1 - X 1) - (X 1 - Z 1) * (Y 0 - X 0) ≠ 0 := by
    intro h; apply hΔ2; linear_combination h
  have dM3 : (Y 0 - X 0) * (Z 1 - Y 1) - (Y 1 - X 1) * (Z 0 - Y 0) ≠ 0 := by
    intro h; apply hΔ2; linear_combination h
  have m1 := oma53_mem (hB L₁ hL₁) X _ _ (nz _ _ _ _ dL) hpL1 hX1
  have m2 := oma53_mem (hB L₂ hL₂) Y _ _ (nz _ _ _ _ dL2) hpL2 hY2
  have m3 := oma53_mem (hB L₃ hL₃) Z _ _ (nz _ _ _ _ dL3) hpL3 hZ3
  have n1 := oma53_mem (hB M₁ hM₁) A _ _ (nz _ _ _ _ dM) hpM1 hAM1
  have n2 := oma53_mem (hB M₂ hM₂) B₀ _ _ (nz _ _ _ _ dM2) hpM2 hBM2
  have n3 := oma53_mem (hB M₃ hM₃) C _ _ (nz _ _ _ _ dM3) hpM3 hCM3
  have cL := oma53_conc L₁ L₂ L₃ X Y Z _ _ _ _ _ _ (by ring) (by ring) dL m1 m2 m3
  have cM := oma53_conc M₁ M₂ M₃ A B₀ C _ _ _ _ _ _ (by ring) (by ring) dM n1 n2 n3
  refine ⟨cL.trans ⟨fun h => by linear_combination 2 * h, fun h => by linear_combination h / 2⟩,
    cL.trans (Iff.trans ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
      cM.symm)⟩
