import OMAStatements.S_arxiv_2205_00730
import Mathlib

-- f = sup F p is convex on [0,1] (a sup of convex functions, bounded above) and lower
-- semicontinuous (a sup of continuous functions). Convexity against the endpoints gives
-- f s ≤ f t + K |s - t| for s ∈ [0,1]: write s between t and 0 (or 1). Together these give
-- continuity within [0,1] at every t, including the endpoints.

namespace OMA.Proof_arxiv_2205_00730

theorem main_proof : ∀ (P : Type) [Nonempty P] (F : P → ℝ → ℝ),
    (∀ p, ContinuousOn (F p) (Set.Icc 0 1)) → (∀ p, ConvexOn ℝ (Set.Icc 0 1) (F p)) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, BddAbove (Set.range fun p => F p t)) →
    ContinuousOn (fun t => ⨆ p, F p t) (Set.Icc 0 1) := by
  intro P _ F hc hcv hb
  set f : ℝ → ℝ := fun t => ⨆ p, F p t with hf
  have hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p, F p t ≤ f t := fun t ht p => le_ciSup (hb t ht) p
  -- convexity of f
  have hconv : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a + b = 1 → f (a * x + b * y) ≤ a * f x + b * f y := by
    intro x hx y hy a b ha hb' hab
    refine ciSup_le (fun p => ?_)
    have := (hcv p).2 hx hy ha hb' hab
    simp only [smul_eq_mul] at this
    calc F p (a * x + b * y) ≤ a * F p x + b * F p y := this
      _ ≤ a * f x + b * f y := by
        gcongr
        · exact hle x hx p
        · exact hle y hy p
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  -- lower bound
  obtain ⟨p, hp⟩ := exists_lt_of_lt_ciSup (show f t - ε / 2 < ⨆ p, F p t by linarith)
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousWithinAt_iff.1 (hc p t ht) (F p t - (f t - ε / 2))
    (by linarith)
  -- upper bound
  set K := |f 0 - f t| / t + |f 1 - f t| / (1 - t) with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ t := ht.1
    have : 0 ≤ 1 - t := by linarith [ht.2]
    positivity
  have hup : ∀ s ∈ Set.Icc (0 : ℝ) 1, f s ≤ f t + K * |s - t| := by
    intro s hs
    rcases lt_trichotomy s t with hst | hst | hst
    · have htpos : 0 < t := lt_of_le_of_lt hs.1 hst
      have h := hconv 0 ⟨le_rfl, zero_le_one⟩ t ht ((t - s) / t) (s / t)
        (div_nonneg (by linarith) htpos.le) (div_nonneg hs.1 htpos.le)
        (by field_simp; ring)
      have e : (t - s) / t * 0 + s / t * t = s := by field_simp; ring
      rw [e] at h
      have h2 : f s - f t ≤ (t - s) * ((f 0 - f t) / t) := by
        have : s / t = 1 - (t - s) / t := by field_simp; ring
        rw [this] at h
        have : (t - s) / t * f 0 + (1 - (t - s) / t) * f t - f t = (t - s) * ((f 0 - f t) / t) := by
          field_simp; ring
        linarith
      have h3 : (f 0 - f t) / t ≤ |f 0 - f t| / t :=
        div_le_div_of_nonneg_right (le_abs_self _) htpos.le
      have h4 : |f 0 - f t| / t ≤ K := by
        rw [hK]; have : 0 ≤ |f 1 - f t| / (1 - t) := by
          have : 0 ≤ 1 - t := by linarith [ht.2]
          positivity
        linarith
      rw [abs_of_neg (by linarith : s - t < 0)]
      nlinarith
    · rw [hst]; simp
    · have htlt : t < 1 := lt_of_lt_of_le hst hs.2
      have h1t : 0 < 1 - t := by linarith
      have h := hconv 1 ⟨zero_le_one, le_rfl⟩ t ht ((s - t) / (1 - t)) ((1 - s) / (1 - t))
        (div_nonneg (by linarith) h1t.le) (div_nonneg (by linarith [hs.2]) h1t.le)
        (by field_simp; ring)
      have e : (s - t) / (1 - t) * 1 + (1 - s) / (1 - t) * t = s := by field_simp; ring
      rw [e] at h
      have h2 : f s - f t ≤ (s - t) * ((f 1 - f t) / (1 - t)) := by
        have : (1 - s) / (1 - t) = 1 - (s - t) / (1 - t) := by field_simp; ring
        rw [this] at h
        have : (s - t) / (1 - t) * f 1 + (1 - (s - t) / (1 - t)) * f t - f t =
            (s - t) * ((f 1 - f t) / (1 - t)) := by
          field_simp; ring
        linarith
      have h3 : (f 1 - f t) / (1 - t) ≤ |f 1 - f t| / (1 - t) :=
        div_le_div_of_nonneg_right (le_abs_self _) h1t.le
      have h4 : |f 1 - f t| / (1 - t) ≤ K := by
        rw [hK]; have : 0 ≤ |f 0 - f t| / t := by
          have : 0 ≤ t := ht.1
          positivity
        linarith
      rw [abs_of_pos (by linarith : 0 < s - t)]
      nlinarith
  refine ⟨min δ₁ (ε / 2 / (K + 1)), lt_min hδ₁ (by positivity), fun s hs hds => ?_⟩
  have hd1 : dist s t < δ₁ := lt_of_lt_of_le hds (min_le_left _ _)
  have hd2 : dist s t < ε / 2 / (K + 1) := lt_of_lt_of_le hds (min_le_right _ _)
  have hlow : f t - ε / 2 < f s := by
    have := h₁ hs hd1
    rw [Real.dist_eq] at this
    have := hle s hs p
    have : F p t - F p s < F p t - (f t - ε / 2) := by
      have := (abs_lt.1 (show |F p s - F p t| < _ from by simpa [Real.dist_eq] using h₁ hs hd1))
      linarith [this.1]
    linarith
  have hhigh : f s < f t + ε / 2 := by
    have h := hup s hs
    rw [Real.dist_eq] at hd2
    have : K * |s - t| ≤ K * (ε / 2 / (K + 1)) := by gcongr
    have : K * (ε / 2 / (K + 1)) < ε / 2 := by
      rw [mul_div_assoc']
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.Proof_arxiv_2205_00730

open OMA.Proof_arxiv_2205_00730 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2205_00730.main := main_proof
