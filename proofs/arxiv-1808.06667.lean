import OMAStatements.S_arxiv_1808_06667
import Mathlib

/-!
Sine and cosine are 1-Lipschitz, and moving `(b₁, b₂)` to `(a₁, a₂)` changes each phase
`m i * x + n i * y` by at most `(|m i| + |n i|) * r`. Hence the trigonometric sum decreases by at
most `r * gradientBound`, and the margin hypothesis keeps it positive.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_06667.main := by
  intro J k useSine u m n b₁ b₂ r _ _ hmargin a₁ a₂ h1 h2 j
  have hg : ∀ (s : Bool) (x y : ℝ),
      |(if s then Real.sin else Real.cos) x - (if s then Real.sin else Real.cos) y|
        ≤ |x - y| := by
    intro s x y
    cases s
    · exact Real.abs_cos_sub_cos_le x y
    · exact Real.abs_sin_sub_sin_le x y
  have h1' : |b₁ - a₁| ≤ r := by
    rw [abs_sub_comm]
    exact h1
  have h2' : |b₂ - a₂| ≤ r := by
    rw [abs_sub_comm]
    exact h2
  have key : OMA.S_arxiv_1808_06667.trigSum (useSine j) (u j) (m j) (n j) b₁ b₂
      - OMA.S_arxiv_1808_06667.trigSum (useSine j) (u j) (m j) (n j) a₁ a₂
      ≤ r * OMA.S_arxiv_1808_06667.gradientBound (u j) (m j) (n j) := by
    unfold OMA.S_arxiv_1808_06667.trigSum OMA.S_arxiv_1808_06667.gradientBound
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have e2 := hg (useSine j) (m j i * b₁ + n j i * b₂) (m j i * a₁ + n j i * a₂)
    have e3 : |m j i * b₁ + n j i * b₂ - (m j i * a₁ + n j i * a₂)|
        ≤ (|m j i| + |n j i|) * r := by
      have e4 : m j i * b₁ + n j i * b₂ - (m j i * a₁ + n j i * a₂)
          = m j i * (b₁ - a₁) + n j i * (b₂ - a₂) := by ring
      rw [e4]
      calc |m j i * (b₁ - a₁) + n j i * (b₂ - a₂)|
          ≤ |m j i * (b₁ - a₁)| + |n j i * (b₂ - a₂)| := abs_add_le _ _
        _ = |m j i| * |b₁ - a₁| + |n j i| * |b₂ - a₂| := by rw [abs_mul, abs_mul]
        _ ≤ |m j i| * r + |n j i| * r :=
            add_le_add (mul_le_mul_of_nonneg_left h1' (abs_nonneg _))
              (mul_le_mul_of_nonneg_left h2' (abs_nonneg _))
        _ = (|m j i| + |n j i|) * r := by ring
    calc u j i * (if useSine j then Real.sin else Real.cos) (m j i * b₁ + n j i * b₂)
          - u j i * (if useSine j then Real.sin else Real.cos) (m j i * a₁ + n j i * a₂)
        = u j i * ((if useSine j then Real.sin else Real.cos) (m j i * b₁ + n j i * b₂)
          - (if useSine j then Real.sin else Real.cos) (m j i * a₁ + n j i * a₂)) := by ring
      _ ≤ |u j i * ((if useSine j then Real.sin else Real.cos) (m j i * b₁ + n j i * b₂)
          - (if useSine j then Real.sin else Real.cos) (m j i * a₁ + n j i * a₂))| :=
          le_abs_self _
      _ = |u j i| * |(if useSine j then Real.sin else Real.cos) (m j i * b₁ + n j i * b₂)
          - (if useSine j then Real.sin else Real.cos) (m j i * a₁ + n j i * a₂)| :=
          abs_mul _ _
      _ ≤ |u j i| * ((|m j i| + |n j i|) * r) :=
          mul_le_mul_of_nonneg_left (e2.trans e3) (abs_nonneg _)
      _ = r * (|u j i| * (|m j i| + |n j i|)) := by ring
  have h3 := hmargin j
  linarith
