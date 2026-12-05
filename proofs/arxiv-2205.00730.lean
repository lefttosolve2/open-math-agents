import OMAStatements.S_arxiv_2205_00730
import Mathlib

/-- Convexity bound towards the right end point. -/
theorem OMA.arxiv_2205_00730_right {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Icc 0 1) g) {t₀ t : ℝ}
    (h0 : t₀ ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hlt : t₀ < t) :
    g t ≤ g t₀ + (t - t₀) / (1 - t₀) * (g 1 - g t₀) := by
  have h1 : t₀ < 1 := lt_of_lt_of_le hlt ht.2
  have hd : 0 < 1 - t₀ := by linarith
  have key := hg.2 h0 (Set.right_mem_Icc.mpr zero_le_one)
    (show (0 : ℝ) ≤ (1 - t) / (1 - t₀) from div_nonneg (by linarith [ht.2]) hd.le)
    (show (0 : ℝ) ≤ (t - t₀) / (1 - t₀) from div_nonneg (by linarith) hd.le)
    (show (1 - t) / (1 - t₀) + (t - t₀) / (1 - t₀) = 1 by
      rw [← add_div, div_eq_one_iff_eq hd.ne']; ring)
  have harg : ((1 - t) / (1 - t₀)) • t₀ + ((t - t₀) / (1 - t₀)) • (1 : ℝ) = t := by
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [harg] at key
  simp only [smul_eq_mul] at key
  have : (1 - t) / (1 - t₀) = 1 - (t - t₀) / (1 - t₀) := by field_simp; ring
  rw [this] at key
  linarith

/-- Convexity bound towards the left end point. -/
theorem OMA.arxiv_2205_00730_left {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Icc 0 1) g) {t₀ t : ℝ}
    (h0 : t₀ ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hlt : t < t₀) :
    g t ≤ g t₀ + (t₀ - t) / t₀ * (g 0 - g t₀) := by
  have hd : 0 < t₀ := lt_of_le_of_lt ht.1 hlt
  have key := hg.2 h0 (Set.left_mem_Icc.mpr zero_le_one)
    (show (0 : ℝ) ≤ t / t₀ from div_nonneg ht.1 hd.le)
    (show (0 : ℝ) ≤ (t₀ - t) / t₀ from div_nonneg (by linarith) hd.le)
    (show t / t₀ + (t₀ - t) / t₀ = 1 by
      rw [← add_div, div_eq_one_iff_eq hd.ne']; ring)
  have harg : (t / t₀) • t₀ + ((t₀ - t) / t₀) • (0 : ℝ) = t := by
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp
  rw [harg] at key
  simp only [smul_eq_mul] at key
  have : t / t₀ = 1 - (t₀ - t) / t₀ := by field_simp; ring
  rw [this] at key
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_00730.main := by
  intro P _ F hcont hconv hbdd
  set G : ℝ → ℝ := fun t => ⨆ p, F p t with hG
  have hle : ∀ p, ∀ t ∈ Set.Icc (0 : ℝ) 1, F p t ≤ G t := fun p t ht => le_ciSup (hbdd t ht) p
  have hGconv : ConvexOn ℝ (Set.Icc 0 1) G := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
    apply ciSup_le
    intro p
    calc F p (a • x + b • y) ≤ a • F p x + b • F p y := (hconv p).2 hx hy ha hb hab
      _ ≤ a • G x + b • G y := by
        simp only [smul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hle p x hx) ha)
          (mul_le_mul_of_nonneg_left (hle p y hy) hb)
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  -- lower bound from one function close to the supremum
  obtain ⟨p, hp⟩ : ∃ p, G t₀ - ε / 2 < F p t₀ :=
    exists_lt_of_lt_ciSup (show G t₀ - ε / 2 < G t₀ by linarith)
  obtain ⟨δ₁, hδ₁, hF⟩ := Metric.continuousWithinAt_iff.mp (hcont p t₀ ht₀) (ε / 2) (by linarith)
  -- upper bound from convexity
  set A : ℝ := |G 1 - G t₀| / (1 - t₀) with hA
  set B : ℝ := |G 0 - G t₀| / t₀ with hB
  have hA0 : 0 ≤ A := div_nonneg (abs_nonneg _) (by linarith [ht₀.2])
  have hB0 : 0 ≤ B := div_nonneg (abs_nonneg _) ht₀.1
  set δ₂ : ℝ := ε / (A + B + 1) with hδ₂
  have hδ₂pos : 0 < δ₂ := div_pos hε (by linarith)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂pos, fun t ht hdist => ?_⟩
  have hd1 : dist t t₀ < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hd2 : dist t t₀ < δ₂ := lt_of_lt_of_le hdist (min_le_right _ _)
  rw [Real.dist_eq] at hd2
  have hlow : G t₀ - ε < G t := by
    have h1 := hF ht hd1
    rw [Real.dist_eq, abs_lt] at h1
    have := hle p t ht
    linarith
  have hδA : δ₂ * (A + B + 1) = ε := by
    rw [hδ₂]
    field_simp
  have hup : G t < G t₀ + ε := by
    rcases lt_trichotomy t t₀ with h | h | h
    · have hb := OMA.arxiv_2205_00730_left hGconv ht₀ ht h
      have ht0pos : 0 < t₀ := lt_of_le_of_lt ht.1 h
      have h3 : (t₀ - t) / t₀ * (G 0 - G t₀) ≤ (t₀ - t) * B := by
        calc (t₀ - t) / t₀ * (G 0 - G t₀) ≤ (t₀ - t) / t₀ * |G 0 - G t₀| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (div_nonneg (by linarith) ht0pos.le)
          _ = (t₀ - t) * B := by rw [hB]; ring
      have h4 : (t₀ - t) * B ≤ δ₂ * B := by
        apply mul_le_mul_of_nonneg_right _ hB0
        have := abs_sub_comm t t₀
        linarith [abs_lt.mp (show |t - t₀| < δ₂ from hd2)]
      nlinarith [mul_nonneg hδ₂pos.le hA0, mul_nonneg hδ₂pos.le hB0]
    · rw [h]; linarith
    · have hb := OMA.arxiv_2205_00730_right hGconv ht₀ ht h
      have ht1 : 0 < 1 - t₀ := by linarith [ht.2]
      have h3 : (t - t₀) / (1 - t₀) * (G 1 - G t₀) ≤ (t - t₀) * A := by
        calc (t - t₀) / (1 - t₀) * (G 1 - G t₀) ≤ (t - t₀) / (1 - t₀) * |G 1 - G t₀| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (div_nonneg (by linarith) ht1.le)
          _ = (t - t₀) * A := by rw [hA]; ring
      have h4 : (t - t₀) * A ≤ δ₂ * A := by
        apply mul_le_mul_of_nonneg_right _ hA0
        linarith [abs_lt.mp (show |t - t₀| < δ₂ from hd2)]
      nlinarith [mul_nonneg hδ₂pos.le hA0, mul_nonneg hδ₂pos.le hB0]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
