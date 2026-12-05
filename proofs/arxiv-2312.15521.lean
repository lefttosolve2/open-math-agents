import OMAStatements.S_arxiv_2312_15521
import Mathlib

/-!
Key inequality: for (z, t) relaxed, the dual certificate gives cost x₀ ≤ cost z + ∑ lam t,
and ∑ lam t ≤ penalty t because 0 ≤ lam < c₂. A relaxed minimiser compares with (x₀, 0),
which forces ∑ (c₂ - lam) s ≤ 0, hence s = 0; the converse uses minimality of x on feasible.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_15521.main := by
  intro n m e k Q q F φ H h G g hard x₀ lam c₁ c₂ hc₁ hc₂ hbound hx₀ hlam hdual x s
  have hK : ∀ z t, (z, t) ∈ OMA.S_arxiv_2312_15521.relaxed hard G g →
      OMA.S_arxiv_2312_15521.cost Q q x₀ ≤
        OMA.S_arxiv_2312_15521.cost Q q z + ∑ j, lam j * t j := by
    intro z t hzt
    obtain ⟨hz, ht⟩ := hzt
    have h1 := hdual z hz
    have h2 : ∑ j, lam j * (G.mulVec z j - g j) ≤ ∑ j, lam j * t j := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (hlam j)
      have h3 : G.mulVec z j ≤ g j + t j := (ht j).2
      linarith
    linarith
  have hP : ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) →
      ∑ j, lam j * t j ≤ OMA.S_arxiv_2312_15521.penalty c₁ c₂ t := by
    intro t ht
    unfold OMA.S_arxiv_2312_15521.penalty
    have hsq : 0 ≤ ∑ j, (t j) ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg (t j))
    have h1 : ∑ j, lam j * t j ≤ ∑ j, c₂ * |t j| := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_of_nonneg (ht j)]
      have := (abs_lt.mp (hbound j)).2
      exact mul_le_mul_of_nonneg_right this.le (ht j)
    rw [← Finset.mul_sum] at h1
    nlinarith [mul_nonneg hc₁.le hsq]
  have hP0 : OMA.S_arxiv_2312_15521.penalty c₁ c₂ (0 : Fin m → ℝ) = 0 := by
    simp [OMA.S_arxiv_2312_15521.penalty]
  have hx₀r : (x₀, (0 : Fin m → ℝ)) ∈ OMA.S_arxiv_2312_15521.relaxed hard G g := by
    refine ⟨hx₀.1, fun j => ⟨le_refl 0, ?_⟩⟩
    have := hx₀.2 j
    simpa using this
  constructor
  · rintro ⟨hxs, hmin⟩
    rw [isMinOn_iff] at hmin
    have hm := hmin _ hx₀r
    simp only [hP0, add_zero] at hm
    have hs : ∀ j, 0 ≤ s j := fun j => (hxs.2 j).1
    have hk := hK x s hxs
    have hsq : 0 ≤ ∑ j, (s j) ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg (s j))
    have hab : ∑ j, |s j| = ∑ j, s j :=
      Finset.sum_congr rfl (fun j _ => abs_of_nonneg (hs j))
    have hpen : OMA.S_arxiv_2312_15521.penalty c₁ c₂ s
        = c₁ * ∑ j, (s j) ^ 2 + c₂ * ∑ j, s j := by
      unfold OMA.S_arxiv_2312_15521.penalty
      rw [hab]
    have hsum : ∑ j, (c₂ - lam j) * s j = c₂ * ∑ j, s j - ∑ j, lam j * s j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have hle : ∑ j, (c₂ - lam j) * s j ≤ 0 := by
      rw [hsum]
      nlinarith [mul_nonneg hc₁.le hsq]
    have hnn : ∀ j, 0 ≤ (c₂ - lam j) * s j := fun j =>
      mul_nonneg (by linarith [(abs_lt.mp (hbound j)).2]) (hs j)
    have hs0 : s = 0 := by
      funext j
      have h1 : (c₂ - lam j) * s j ≤ ∑ j, (c₂ - lam j) * s j :=
        Finset.single_le_sum (f := fun j => (c₂ - lam j) * s j) (fun i _ => hnn i)
          (Finset.mem_univ j)
      have h2 : (c₂ - lam j) * s j = 0 := le_antisymm (by linarith) (hnn j)
      have h3 : c₂ - lam j ≠ 0 := by linarith [(abs_lt.mp (hbound j)).2]
      simpa [h3] using h2
    subst hs0
    have hxf : x ∈ OMA.S_arxiv_2312_15521.feasible hard G g := by
      refine ⟨hxs.1, fun j => ?_⟩
      have := (hxs.2 j).2
      simpa using this
    refine ⟨hxf, ?_, rfl⟩
    rw [isMinOn_iff]
    intro y hy
    have hyr : (y, (0 : Fin m → ℝ)) ∈ OMA.S_arxiv_2312_15521.relaxed hard G g := by
      refine ⟨hy.1, fun j => ⟨le_refl 0, ?_⟩⟩
      have := hy.2 j
      simpa using this
    have := hmin _ hyr
    simp only [hP0, add_zero] at this
    exact this
  · rintro ⟨hxf, hmin, rfl⟩
    rw [isMinOn_iff] at hmin
    refine ⟨⟨hxf.1, fun j => ⟨le_refl 0, ?_⟩⟩, ?_⟩
    · have := hxf.2 j
      simpa using this
    · rw [isMinOn_iff]
      rintro ⟨z, t⟩ hzt
      have h1 := hmin _ hx₀
      have h2 := hK z t hzt
      have h3 := hP t (fun j => (hzt.2 j).1)
      simp only [hP0, add_zero]
      linarith
