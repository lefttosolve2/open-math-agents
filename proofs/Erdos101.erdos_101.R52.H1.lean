import OMAReductions.R_Erdos101_erdos_101_R52

-- Step Erdos101.erdos_101.R52.H1: hypothesis H1 of reduction Erdos101.erdos_101.R52

open EuclideanGeometry

def oma52cr (X Y Z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0)

lemma oma52_lm (p q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q r : EuclideanSpace ℝ (Fin 2)) i = p i + r * (q i - p i) := by
  rw [AffineMap.lineMap_apply_module']
  simp
  ring

lemma oma52_sum (A B C Q : EuclideanSpace ℝ (Fin 2)) :
    oma52cr B C Q + oma52cr C A Q + oma52cr A B Q = oma52cr A B C := by
  unfold oma52cr; ring

lemma oma52_r (A B C P : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (h : oma52cr A (AffineMap.lineMap B C r) P = 0) :
    r * (oma52cr C A P + oma52cr A B P) = oma52cr A B P := by
  simp only [oma52cr, oma52_lm] at h ⊢
  linear_combination -h

lemma oma52_side (A B C P Q : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (h : r * (oma52cr C A P + oma52cr A B P) = oma52cr A B P) :
    (oma52cr C A P + oma52cr A B P) * oma52cr A (AffineMap.lineMap B C (1 - r)) Q =
      oma52cr A B P * oma52cr A B Q - oma52cr C A P * oma52cr C A Q := by
  simp only [oma52cr, oma52_lm] at h ⊢
  linear_combination ((A 0 - C 0) * (Q 1 - C 1) - (A 1 - C 1) * (Q 0 - C 0) +
    ((B 0 - A 0) * (Q 1 - A 1) - (B 1 - A 1) * (Q 0 - A 0))) * h

lemma oma52_ne (A B C : EuclideanSpace ℝ (Fin 2)) (s : ℝ) (hΔ : oma52cr A B C ≠ 0) :
    A ≠ AffineMap.lineMap B C s := by
  intro h
  apply hΔ
  have h0 := congrArg (fun X : EuclideanSpace ℝ (Fin 2) => X 0) h
  have h1 := congrArg (fun X : EuclideanSpace ℝ (Fin 2) => X 1) h
  simp only [oma52_lm] at h0 h1
  unfold oma52cr
  rw [h0, h1]
  ring

lemma oma52_mem {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))))
    {X Y : EuclideanSpace ℝ (Fin 2)} (hX : X ∈ L) (hY : Y ∈ L) (hne : X ≠ Y)
    (Z : EuclideanSpace ℝ (Fin 2)) : Z ∈ L ↔ oma52cr X Y Z = 0 := by
  rw [← OMA.R_Erdos101_erdos_101_R52.line_through hL hX hY hne]
  constructor
  · intro hZ
    obtain ⟨c, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hZ
    simp only [oma52cr, oma52_lm]
    ring
  · intro h
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    unfold oma52cr at h
    by_cases h0 : Y 0 - X 0 = 0
    · have h1 : Y 1 - X 1 ≠ 0 := by
        intro h1
        apply hne
        ext i
        fin_cases i
        · simp; linarith
        · simp; linarith
      have hz0 : Z 0 - X 0 = 0 := by
        rw [h0] at h
        have : (Y 1 - X 1) * (Z 0 - X 0) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left h1
      refine ⟨(Z 1 - X 1) / (Y 1 - X 1), ?_⟩
      ext i
      fin_cases i
      · simp only [oma52_lm]
        simp
        have : Y 0 = X 0 := by linarith
        rw [this]; linarith
      · simp only [oma52_lm]
        simp
        field_simp
        ring
    · refine ⟨(Z 0 - X 0) / (Y 0 - X 0), ?_⟩
      ext i
      fin_cases i
      · simp only [oma52_lm]
        simp
        field_simp
        ring
      · simp only [oma52_lm]
        simp
        field_simp
        linear_combination -h

lemma oma52_aux (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (B : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))))
    (A B₀ C P : EuclideanSpace ℝ (Fin 2))
    (hΔ : oma52cr A B₀ C ≠ 0) (hwA : oma52cr B₀ C P ≠ 0) (hwB : oma52cr C A P ≠ 0)
    (hwC : oma52cr A B₀ P ≠ 0)
    (L₁ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (h1 : L₁ ∈ B)
    (L₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (h2 : L₂ ∈ B)
    (L₃ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (h3 : L₃ ∈ B)
    (M₁ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (hm1 : M₁ ∈ B)
    (M₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (hm2 : M₂ ∈ B)
    (M₃ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (hm3 : M₃ ∈ B)
    (r₁ r₂ r₃ : ℝ)
    (hA1 : A ∈ L₁) (hP1 : P ∈ L₁) (hD1 : AffineMap.lineMap B₀ C r₁ ∈ L₁)
    (hB2 : B₀ ∈ L₂) (hP2 : P ∈ L₂) (hD2 : AffineMap.lineMap C A r₂ ∈ L₂)
    (hC3 : C ∈ L₃) (hP3 : P ∈ L₃) (hD3 : AffineMap.lineMap A B₀ r₃ ∈ L₃)
    (hAM1 : A ∈ M₁) (hDM1 : AffineMap.lineMap B₀ C (1 - r₁) ∈ M₁)
    (hBM2 : B₀ ∈ M₂) (hDM2 : AffineMap.lineMap C A (1 - r₂) ∈ M₂)
    (hCM3 : C ∈ M₃) (hDM3 : AffineMap.lineMap A B₀ (1 - r₃) ∈ M₃) :
    let E := oma52cr B₀ C P * oma52cr C A P + oma52cr C A P * oma52cr A B₀ P +
      oma52cr A B₀ P * oma52cr B₀ C P
    (E = 0 ↔ ∀ Q : EuclideanSpace ℝ (Fin 2), ¬ (Q ∈ M₁ ∧ Q ∈ M₂)) ∧
    (E ≠ 0 →
      (∃ P' : EuclideanSpace ℝ (Fin 2), P' ∈ M₁ ∧ P' ∈ M₂ ∧ P' ∈ M₃) ∧
      ∀ Q : EuclideanSpace ℝ (Fin 2), Q ∈ M₁ → Q ∈ M₂ →
        Q ∈ M₃ ∧
        E * oma52cr B₀ C Q = oma52cr C A P * oma52cr A B₀ P * oma52cr A B₀ C ∧
        E * oma52cr C A Q = oma52cr A B₀ P * oma52cr B₀ C P * oma52cr A B₀ C ∧
        E * oma52cr A B₀ Q = oma52cr B₀ C P * oma52cr C A P * oma52cr A B₀ C) := by
  intro E
  have hΔ' : oma52cr B₀ C A ≠ 0 := by
    have : oma52cr B₀ C A = oma52cr A B₀ C := by unfold oma52cr; ring
    rwa [this]
  have hΔ'' : oma52cr C A B₀ ≠ 0 := by
    have : oma52cr C A B₀ = oma52cr A B₀ C := by unfold oma52cr; ring
    rwa [this]
  have e1 := (oma52_mem (hB L₁ h1) hA1 hD1 (oma52_ne A B₀ C r₁ hΔ) P).mp hP1
  have e2 := (oma52_mem (hB L₂ h2) hB2 hD2 (oma52_ne B₀ C A r₂ hΔ') P).mp hP2
  have e3 := (oma52_mem (hB L₃ h3) hC3 hD3 (oma52_ne C A B₀ r₃ hΔ'') P).mp hP3
  have hr1 := oma52_r A B₀ C P r₁ e1
  have hr2 := oma52_r B₀ C A P r₂ e2
  have hr3 := oma52_r C A B₀ P r₃ e3
  have n1 : oma52cr C A P + oma52cr A B₀ P ≠ 0 := by
    intro h; rw [h, mul_zero] at hr1; exact hwC hr1.symm
  have n2 : oma52cr A B₀ P + oma52cr B₀ C P ≠ 0 := by
    intro h; rw [h, mul_zero] at hr2; exact hwA hr2.symm
  have n3 : oma52cr B₀ C P + oma52cr C A P ≠ 0 := by
    intro h; rw [h, mul_zero] at hr3; exact hwB hr3.symm
  have k1 : ∀ Q, Q ∈ M₁ ↔
      oma52cr A B₀ P * oma52cr A B₀ Q - oma52cr C A P * oma52cr C A Q = 0 := by
    intro Q
    rw [oma52_mem (hB M₁ hm1) hAM1 hDM1 (oma52_ne A B₀ C _ hΔ) Q,
      ← oma52_side A B₀ C P Q r₁ hr1]
    constructor
    · intro h; rw [h, mul_zero]
    · intro h; exact (mul_eq_zero.mp h).resolve_left n1
  have k2 : ∀ Q, Q ∈ M₂ ↔
      oma52cr B₀ C P * oma52cr B₀ C Q - oma52cr A B₀ P * oma52cr A B₀ Q = 0 := by
    intro Q
    rw [oma52_mem (hB M₂ hm2) hBM2 hDM2 (oma52_ne B₀ C A _ hΔ') Q,
      ← oma52_side B₀ C A P Q r₂ hr2]
    constructor
    · intro h; rw [h, mul_zero]
    · intro h; exact (mul_eq_zero.mp h).resolve_left n2
  have k3 : ∀ Q, Q ∈ M₃ ↔
      oma52cr C A P * oma52cr C A Q - oma52cr B₀ C P * oma52cr B₀ C Q = 0 := by
    intro Q
    rw [oma52_mem (hB M₃ hm3) hCM3 hDM3 (oma52_ne C A B₀ _ hΔ'') Q,
      ← oma52_side C A B₀ P Q r₃ hr3]
    constructor
    · intro h; rw [h, mul_zero]
    · intro h; exact (mul_eq_zero.mp h).resolve_left n3
  -- the isotomic conjugate
  have exP : E ≠ 0 → ∃ P' : EuclideanSpace ℝ (Fin 2), P' ∈ M₁ ∧ P' ∈ M₂ ∧ P' ∈ M₃ := by
    intro hE
    set s := oma52cr B₀ C P * (oma52cr C A P + oma52cr A B₀ P) / E with hs
    have hsE : s * E = oma52cr B₀ C P * (oma52cr C A P + oma52cr A B₀ P) := by
      rw [hs]; field_simp
    let P' := AffineMap.lineMap A (AffineMap.lineMap B₀ C (1 - r₁)) s
    have hx : oma52cr B₀ C P' = (1 - s) * oma52cr A B₀ C := by
      simp only [P', oma52cr, oma52_lm]; ring
    have hy : oma52cr C A P' = s * r₁ * oma52cr A B₀ C := by
      simp only [P', oma52cr, oma52_lm]; ring
    have hz : oma52cr A B₀ P' = s * (1 - r₁) * oma52cr A B₀ C := by
      simp only [P', oma52cr, oma52_lm]; ring
    have m1 : oma52cr A B₀ P * oma52cr A B₀ P' - oma52cr C A P * oma52cr C A P' = 0 := by
      rw [hy, hz]; linear_combination (-(s * oma52cr A B₀ C)) * hr1
    have m2 : oma52cr B₀ C P * oma52cr B₀ C P' - oma52cr A B₀ P * oma52cr A B₀ P' = 0 := by
      rw [hx, hz]
      have : E * (oma52cr B₀ C P * ((1 - s) * oma52cr A B₀ C) -
          oma52cr A B₀ P * (s * (1 - r₁) * oma52cr A B₀ C)) = 0 := by
        simp only [E] at hsE ⊢
        linear_combination (-(oma52cr B₀ C P * oma52cr A B₀ C +
            oma52cr A B₀ P * oma52cr A B₀ C * (1 - r₁))) * hsE +
          (oma52cr A B₀ P * oma52cr B₀ C P * oma52cr A B₀ C) * hr1
      exact (mul_eq_zero.mp this).resolve_left hE
    refine ⟨P', (k1 P').mpr m1, (k2 P').mpr m2, (k3 P').mpr ?_⟩
    linear_combination -m1 - m2
  refine ⟨⟨fun hE Q ⟨hQ1, hQ2⟩ => ?_, fun h => ?_⟩, fun hE => ⟨exP hE, fun Q hQ1 hQ2 => ?_⟩⟩
  · have m1 := (k1 Q).mp hQ1
    have m2 := (k2 Q).mp hQ2
    have hs := oma52_sum A B₀ C Q
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero hΔ hwA) hwB) hwC
    simp only [E] at hE
    linear_combination (-(oma52cr B₀ C P * oma52cr C A P * oma52cr A B₀ P)) * hs +
      oma52cr C A P * oma52cr A B₀ P * m2 - oma52cr A B₀ P * oma52cr B₀ C P * m1 +
      oma52cr A B₀ P * oma52cr A B₀ Q * hE
  · by_contra hE
    obtain ⟨P', h1', h2', _⟩ := exP hE
    exact h P' ⟨h1', h2'⟩
  · have m1 := (k1 Q).mp hQ1
    have m2 := (k2 Q).mp hQ2
    have hs := oma52_sum B₀ C A Q
    have hs' : oma52cr B₀ C Q + oma52cr C A Q + oma52cr A B₀ Q = oma52cr A B₀ C := by
      have : oma52cr B₀ C A = oma52cr A B₀ C := by unfold oma52cr; ring
      rw [← this]; linear_combination hs
    refine ⟨(k3 Q).mpr (by linear_combination -m1 - m2), ?_, ?_, ?_⟩
    · simp only [E]
      linear_combination (oma52cr C A P + oma52cr A B₀ P) * m2 + oma52cr A B₀ P * m1 +
        oma52cr C A P * oma52cr A B₀ P * hs'
    · simp only [E]
      linear_combination -(oma52cr B₀ C P + oma52cr A B₀ P) * m1 - oma52cr A B₀ P * m2 +
        oma52cr A B₀ P * oma52cr B₀ C P * hs'
    · simp only [E]
      linear_combination oma52cr B₀ C P * m1 - oma52cr C A P * m2 +
        oma52cr B₀ C P * oma52cr C A P * hs'

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R52.H1 := by
  intro S B hB A B₀ C P
  exact oma52_aux S B hB A B₀ C P
