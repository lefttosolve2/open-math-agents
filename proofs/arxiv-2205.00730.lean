import OMAStatements.S_arxiv_2205_00730
import Mathlib



theorem OMA.solution : type_of% @OMA.S_arxiv_2205_00730.main := by
  intro P _ F hcont hconv hbdd
  have hle : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ p, F p t ≤ ⨆ p, F p t :=
    fun t ht p => le_ciSup (hbdd t ht) p
  have hcv : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (⨆ p, F p (a * x + b * y)) ≤ a * (⨆ p, F p x) + b * (⨆ p, F p y) := by
    intro x hx y hy a b ha hb hab
    apply ciSup_le
    intro p
    have h := (hconv p).2 hx hy ha hb hab
    simp only [smul_eq_mul] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (hle x hx p) ha)
      (mul_le_mul_of_nonneg_left (hle y hy p) hb))
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨p, hp⟩ := exists_lt_of_lt_ciSup
    (show (⨆ p, F p t₀) - ε/2 < ⨆ p, F p t₀ by linarith)
  obtain ⟨δ₁, hδ₁, hF⟩ := Metric.continuousWithinAt_iff.mp (hcont p t₀ ht₀) (ε/2) (by positivity)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = |(⨆ p, F p (1:ℝ)) - ⨆ p, F p t₀|
      + |(⨆ p, F p (0:ℝ)) - ⨆ p, F p t₀| + 1 := ⟨_, rfl⟩
  have hKpos : 0 < K := by rw [hK]; positivity
  have hK1 : (⨆ p, F p (1:ℝ)) - (⨆ p, F p t₀) ≤ K := by
    rw [hK]
    linarith [le_abs_self ((⨆ p, F p (1:ℝ)) - ⨆ p, F p t₀),
      abs_nonneg ((⨆ p, F p (0:ℝ)) - ⨆ p, F p t₀)]
  have hK0 : (⨆ p, F p (0:ℝ)) - (⨆ p, F p t₀) ≤ K := by
    rw [hK]
    linarith [le_abs_self ((⨆ p, F p (0:ℝ)) - ⨆ p, F p t₀),
      abs_nonneg ((⨆ p, F p (1:ℝ)) - ⨆ p, F p t₀)]
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (if t₀ < 1 then 1 - t₀ else 1) (if 0 < t₀ then t₀ else 1) :=
    ⟨_, rfl⟩
  have hmpos : 0 < m := by
    rw [hm]
    apply lt_min
    · split_ifs with h
      · linarith
      · exact one_pos
    · split_ifs with h
      · exact h
      · exact one_pos
  refine ⟨min δ₁ (ε * m / K), lt_min hδ₁ (by positivity), ?_⟩
  intro t ht hdist
  show dist (⨆ p, F p t) (⨆ p, F p t₀) < ε
  rw [Real.dist_eq] at hdist ⊢
  have hd1 : |t - t₀| < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hd2 : |t - t₀| < ε * m / K := lt_of_lt_of_le hdist (min_le_right _ _)
  have hd2' : |t - t₀| * K < ε * m := by rwa [lt_div_iff₀ hKpos] at hd2
  have hlow : (⨆ p, F p t₀) - ε < ⨆ p, F p t := by
    have h1 := hF ht (by rw [Real.dist_eq]; exact hd1)
    rw [Real.dist_eq] at h1
    have h2 := (abs_lt.mp h1).1
    have h3 := hle t ht p
    linarith
  have hupp : (⨆ p, F p t) - (⨆ p, F p t₀) < ε := by
    rcases lt_trichotomy t t₀ with hlt | heq | hgt
    · have ht0 : 0 < t₀ := lt_of_le_of_lt ht.1 hlt
      have hne : t₀ ≠ 0 := ht0.ne'
      have hm' : m ≤ t₀ := by
        rw [hm]
        exact (min_le_right _ _).trans (by rw [if_pos ht0])
      have hsum : t / t₀ + (t₀ - t) / t₀ = 1 := by
        rw [← add_div, add_sub_cancel, div_self hne]
      have hc := hcv t₀ ht₀ 0 ⟨le_rfl, zero_le_one⟩ (t / t₀) ((t₀ - t) / t₀)
        (div_nonneg ht.1 ht0.le) (div_nonneg (by linarith) ht0.le) hsum
      have e : t / t₀ * t₀ + (t₀ - t) / t₀ * 0 = t := by
        rw [mul_zero, add_zero, div_mul_cancel₀ t hne]
      rw [e] at hc
      have hb : (t₀ - t) / t₀ * ((⨆ p, F p (0:ℝ)) - ⨆ p, F p t₀) ≤ (t₀ - t) / t₀ * K :=
        mul_le_mul_of_nonneg_left hK0 (div_nonneg (by linarith) ht0.le)
      have hb2 : (t₀ - t) / t₀ * K < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ ht0]
        have habs : |t - t₀| = t₀ - t := by
          rw [abs_of_neg (by linarith)]
          ring
        rw [habs] at hd2'
        nlinarith
      have e2 : t / t₀ * (⨆ p, F p t₀) + (t₀ - t) / t₀ * (⨆ p, F p (0:ℝ))
          = (⨆ p, F p t₀) + (t₀ - t) / t₀ * ((⨆ p, F p (0:ℝ)) - ⨆ p, F p t₀) := by
        have h1 : t / t₀ = 1 - (t₀ - t) / t₀ := by linarith
        rw [h1]
        ring
      linarith
    · rw [heq, sub_self]
      exact hε
    · have ht1 : t₀ < 1 := lt_of_lt_of_le hgt ht.2
      have hne : 1 - t₀ ≠ 0 := by linarith
      have hpos : 0 < 1 - t₀ := by linarith
      have hm' : m ≤ 1 - t₀ := by
        rw [hm]
        exact (min_le_left _ _).trans (by rw [if_pos ht1])
      have hsum : (1 - t) / (1 - t₀) + (t - t₀) / (1 - t₀) = 1 := by
        rw [← add_div]
        have e0 : 1 - t + (t - t₀) = 1 - t₀ := by ring
        rw [e0, div_self hne]
      have hc := hcv t₀ ht₀ 1 ⟨zero_le_one, le_rfl⟩ ((1 - t) / (1 - t₀)) ((t - t₀) / (1 - t₀))
        (div_nonneg (by linarith [ht.2]) hpos.le) (div_nonneg (by linarith) hpos.le) hsum
      have e : (1 - t) / (1 - t₀) * t₀ + (t - t₀) / (1 - t₀) * 1 = t := by
        rw [mul_one, div_mul_eq_mul_div, ← add_div, div_eq_iff hne]
        ring
      rw [e] at hc
      have hb : (t - t₀) / (1 - t₀) * ((⨆ p, F p (1:ℝ)) - ⨆ p, F p t₀)
          ≤ (t - t₀) / (1 - t₀) * K :=
        mul_le_mul_of_nonneg_left hK1 (div_nonneg (by linarith) hpos.le)
      have hb2 : (t - t₀) / (1 - t₀) * K < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
        have habs : |t - t₀| = t - t₀ := abs_of_pos (by linarith)
        rw [habs] at hd2'
        nlinarith
      have e2 : (1 - t) / (1 - t₀) * (⨆ p, F p t₀) + (t - t₀) / (1 - t₀) * (⨆ p, F p (1:ℝ))
          = (⨆ p, F p t₀) + (t - t₀) / (1 - t₀) * ((⨆ p, F p (1:ℝ)) - ⨆ p, F p t₀) := by
        have h1 : (1 - t) / (1 - t₀) = 1 - (t - t₀) / (1 - t₀) := by linarith
        rw [h1]
        ring
      linarith
  rw [abs_lt]
  constructor <;> linarith
