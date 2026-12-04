import OMAStatements.S_arxiv_2205_00730
import Mathlib

namespace OMA.P_arxiv_2205_00730

open Set Filter Topology

/-- Convexity inequality for the pointwise supremum. -/
lemma G_convex {P : Type} [Nonempty P] (F : P → ℝ → ℝ)
    (hconv : ∀ p, ConvexOn ℝ (Set.Icc 0 1) (F p))
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, BddAbove (Set.range fun p => F p t))
    {x y a b : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb' : 0 ≤ b) (hab : a + b = 1) :
    (⨆ p, F p (a * x + b * y)) ≤ a * (⨆ p, F p x) + b * (⨆ p, F p y) := by
  apply ciSup_le
  intro p
  have h := (hconv p).2 hx hy ha hb' hab
  simp only [smul_eq_mul] at h
  have h1 : F p x ≤ ⨆ p, F p x := le_ciSup (hb x hx) p
  have h2 : F p y ≤ ⨆ p, F p y := le_ciSup (hb y hy) p
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb']

/-- Moving from `t₀` towards a point `e` by a small fraction increases `g` by less than `ε`. -/
lemma dir (g : ℝ → ℝ)
    (hg : ∀ x y a b : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ a → 0 ≤ b →
      a + b = 1 → g (a * x + b * y) ≤ a * g x + b * g y)
    (t₀ e : ℝ) (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (he : e ∈ Set.Icc (0 : ℝ) 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ l : ℝ, 0 ≤ l → l ≤ 1 → l < η → g ((1 - l) * t₀ + l * e) < g t₀ + ε := by
  have hK : 0 < |g e - g t₀| + 1 := by positivity
  refine ⟨ε / (|g e - g t₀| + 1), div_pos hε hK, ?_⟩
  intro l hl0 hl1 hlt
  have h1 := hg t₀ e (1 - l) l ht₀ he (by linarith) hl0 (by ring)
  have h2 : l * (|g e - g t₀| + 1) < ε := (lt_div_iff₀ hK).1 hlt
  have h3 : g e - g t₀ ≤ |g e - g t₀| := le_abs_self _
  nlinarith [mul_le_mul_of_nonneg_left h3 hl0]

lemma upper_right (g : ℝ → ℝ)
    (hg : ∀ x y a b : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ a → 0 ≤ b →
      a + b = 1 → g (a * x + b * y) ≤ a * g x + b * g y)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, t₀ ≤ t → t - t₀ < δ → g t < g t₀ + ε := by
  by_cases h : t₀ < 1
  · obtain ⟨η, hη, H⟩ := dir g hg t₀ 1 ht₀ ⟨zero_le_one, le_refl 1⟩ ε hε
    have hd : 0 < 1 - t₀ := by linarith
    refine ⟨η * (1 - t₀), mul_pos hη hd, ?_⟩
    intro t ht hle hlt
    have key := H ((t - t₀) / (1 - t₀)) (div_nonneg (by linarith) hd.le)
      ((div_le_one hd).2 (by linarith [ht.2])) ((div_lt_iff₀ hd).2 hlt)
    have e : (1 - (t - t₀) / (1 - t₀)) * t₀ + (t - t₀) / (1 - t₀) * 1 = t := by
      have hne : (1 - t₀) ≠ 0 := ne_of_gt hd
      field_simp
      ring
    rw [e] at key
    exact key
  · refine ⟨1, one_pos, ?_⟩
    intro t ht hle hlt
    have : t = t₀ := le_antisymm (by linarith [ht.2]) hle
    rw [this]
    linarith

lemma upper_left (g : ℝ → ℝ)
    (hg : ∀ x y a b : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ a → 0 ≤ b →
      a + b = 1 → g (a * x + b * y) ≤ a * g x + b * g y)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, t ≤ t₀ → t₀ - t < δ → g t < g t₀ + ε := by
  by_cases h : 0 < t₀
  · obtain ⟨η, hη, H⟩ := dir g hg t₀ 0 ht₀ ⟨le_refl 0, zero_le_one⟩ ε hε
    refine ⟨η * t₀, mul_pos hη h, ?_⟩
    intro t ht hle hlt
    have key := H ((t₀ - t) / t₀) (div_nonneg (by linarith) h.le)
      ((div_le_one h).2 (by linarith [ht.1])) ((div_lt_iff₀ h).2 hlt)
    have e : (1 - (t₀ - t) / t₀) * t₀ + (t₀ - t) / t₀ * 0 = t := by
      have hne : t₀ ≠ 0 := ne_of_gt h
      field_simp
      ring
    rw [e] at key
    exact key
  · refine ⟨1, one_pos, ?_⟩
    intro t ht hle hlt
    have : t = t₀ := le_antisymm hle (by linarith [ht.1])
    rw [this]
    linarith

lemma upper (g : ℝ → ℝ)
    (hg : ∀ x y a b : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ a → 0 ≤ b →
      a + b = 1 → g (a * x + b * y) ≤ a * g x + b * g y)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ → g t < g t₀ + ε := by
  obtain ⟨δ₁, hδ₁, H₁⟩ := upper_right g hg t₀ ht₀ ε hε
  obtain ⟨δ₂, hδ₂, H₂⟩ := upper_left g hg t₀ ht₀ ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro t ht habs
  rw [abs_lt] at habs
  rcases le_total t₀ t with h | h
  · exact H₁ t ht h (by linarith [min_le_left δ₁ δ₂])
  · exact H₂ t ht h (by linarith [min_le_right δ₁ δ₂])

end OMA.P_arxiv_2205_00730

open OMA.P_arxiv_2205_00730 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2205_00730.main := by
  intro P _ F hcont hconv hb t₀ ht₀
  have hg : ∀ x y a b : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ a → 0 ≤ b →
      a + b = 1 → (fun t => ⨆ p, F p t) (a * x + b * y)
        ≤ a * (fun t => ⨆ p, F p t) x + b * (fun t => ⨆ p, F p t) y :=
    fun x y a b hx hy ha hb' hab => OMA.P_arxiv_2205_00730.G_convex F hconv hb hx hy ha hb' hab
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro c hc
    have hc' : c < ⨆ p, F p t₀ := hc
    obtain ⟨p, hp⟩ := exists_lt_of_lt_ciSup hc'
    have h1 : ∀ᶠ t in nhdsWithin t₀ (Set.Icc (0 : ℝ) 1), c < F p t :=
      Filter.Tendsto.eventually (hcont p t₀ ht₀) (lt_mem_nhds hp)
    filter_upwards [h1, eventually_mem_nhdsWithin] with t h ht
    exact lt_of_lt_of_le h (le_ciSup (hb t ht) p)
  · intro c hc
    have hc' : (⨆ p, F p t₀) < c := hc
    obtain ⟨δ, hδ, h⟩ := OMA.P_arxiv_2205_00730.upper (fun t => ⨆ p, F p t) hg t₀ ht₀
      (c - ⨆ p, F p t₀) (by linarith)
    have hball : Metric.ball t₀ δ ∈ nhds t₀ := Metric.ball_mem_nhds t₀ hδ
    filter_upwards [mem_nhdsWithin_of_mem_nhds hball, eventually_mem_nhdsWithin] with t h1 ht
    have h2 : |t - t₀| < δ := by
      have h3 : dist t t₀ < δ := h1
      rwa [Real.dist_eq] at h3
    have h4 := h t ht h2
    have h5 : (⨆ p, F p t) < (⨆ p, F p t₀) + (c - ⨆ p, F p t₀) := h4
    linarith
