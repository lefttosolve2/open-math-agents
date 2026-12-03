import OMAStatements.S_arxiv_1808_06667

open OMA.S_arxiv_1808_06667 Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_06667.main := by
  intro J k useSine u m n b₁ b₂ r hr hc hm a₁ a₂ ha₁ ha₂ j
  let F : ℝ → ℝ := if useSine j then Real.sin else Real.cos
  have hF (x y : ℝ) : |F x-F y| ≤ |x-y| := by
    unfold F
    split
    · exact Real.abs_sin_sub_sin_le x y
    · exact Real.abs_cos_sub_cos_le x y
  have hterm (i : Fin (k j)) :
      u j i * F (m j i*b₁+n j i*b₂) - u j i * F (m j i*a₁+n j i*a₂) ≤
        r*(|u j i| * (|m j i|+|n j i|)) := by
    let a := m j i*a₁+n j i*a₂
    let b := m j i*b₁+n j i*b₂
    have hphase : |b-a| ≤ r*(|m j i|+|n j i|) := by
      have e : b-a = m j i*(b₁-a₁)+n j i*(b₂-a₂) := by dsimp [a,b]; ring
      rw [e]
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_mul,abs_sub_comm b₁ a₁,abs_sub_comm b₂ a₂]
      have h₁ := mul_le_mul_of_nonneg_left ha₁ (abs_nonneg (m j i))
      have h₂ := mul_le_mul_of_nonneg_left ha₂ (abs_nonneg (n j i))
      linarith
    change u j i*F b-u j i*F a ≤ _
    rw [← mul_sub]
    calc
      _ ≤ |u j i*(F b-F a)| := le_abs_self _
      _ = |u j i| * |F b-F a| := abs_mul _ _
      _ ≤ |u j i| * (r*(|m j i|+|n j i|)) := mul_le_mul_of_nonneg_left ((hF b a).trans hphase) (abs_nonneg _)
      _ = _ := by ring
  have H := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin (k j)))) => hterm i)
  rw [sum_sub_distrib,← mul_sum] at H
  change trigSum (useSine j) (u j) (m j) (n j) b₁ b₂ -
    trigSum (useSine j) (u j) (m j) (n j) a₁ a₂ ≤ r*gradientBound (u j) (m j) (n j) at H
  linarith [hm j]
