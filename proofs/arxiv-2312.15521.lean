import OMAStatements.S_arxiv_2312_15521
import Mathlib

open scoped Matrix

open OMA.S_arxiv_2312_15521 in
theorem OMA.key {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (q : Vec n) (hard : Set (Vec n))
    (G : Matrix (Fin m) (Fin n) ℝ) (g : Vec m) (x₀ : Vec n) (lam : Vec m) (c₁ c₂ : ℝ)
    (hlam : ∀ j, 0 ≤ lam j)
    (hdual : ∀ x ∈ hard, cost Q q x₀ ≤ cost Q q x + ∑ j, lam j * ((G *ᵥ x) j - g j))
    (z : Vec n × Vec m) (hz : z ∈ relaxed hard G g) :
    cost Q q x₀ + ∑ j, (c₂ - lam j) * z.2 j + c₁ * ∑ j, z.2 j ^ 2 ≤
      cost Q q z.1 + penalty c₁ c₂ z.2 := by
  obtain ⟨hz1, hz2⟩ := hz
  have h1 := hdual z.1 hz1
  have h2 : ∑ j, lam j * ((G *ᵥ z.1) j - g j) ≤ ∑ j, lam j * z.2 j := by
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (hlam j)
    linarith [(hz2 j).2]
  have h3 : ∑ j, |z.2 j| = ∑ j, z.2 j := by
    apply Finset.sum_congr rfl
    intro j _
    exact abs_of_nonneg (hz2 j).1
  have h4 : ∑ j, (c₂ - lam j) * z.2 j = c₂ * ∑ j, z.2 j - ∑ j, lam j * z.2 j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold penalty
  rw [h3, h4]
  linarith

open OMA.S_arxiv_2312_15521 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_15521.main := by
  intro n m e i Q q F φ H h G g hard x₀ lam c₁ c₂ hc₁ hc₂ hbound hx₀ hlam hdual x s
  have hpen0 : penalty c₁ c₂ (0 : Vec m) = 0 := by simp [penalty]
  have hrel0 : ∀ y, y ∈ feasible hard G g → (y, (0 : Vec m)) ∈ relaxed hard G g := by
    intro y hy
    refine ⟨hy.1, fun j => ⟨le_refl _, ?_⟩⟩
    simpa using hy.2 j
  have hnn : ∀ t : Vec m, (∀ j, 0 ≤ t j) → 0 ≤ ∑ j, (c₂ - lam j) * t j := by
    intro t ht
    apply Finset.sum_nonneg
    intro j _
    have := hbound j
    have := le_abs_self (lam j)
    exact mul_nonneg (by linarith) (ht j)
  have hsq : ∀ t : Vec m, 0 ≤ c₁ * ∑ j, t j ^ 2 := by
    intro t
    exact mul_nonneg hc₁.le (Finset.sum_nonneg (fun j _ => sq_nonneg _))
  constructor
  · rintro ⟨hrel, hmin⟩
    rw [isMinOn_iff] at hmin
    have hA := hmin (x₀, 0) (hrel0 x₀ hx₀)
    simp only [hpen0, add_zero] at hA
    have hK := OMA.key Q q hard G g x₀ lam c₁ c₂ hlam hdual (x, s) hrel
    have hS := hnn s (fun j => (hrel.2 j).1)
    have hT := hsq s
    have hzero : ∑ j, (c₂ - lam j) * s j = 0 := by
      simp only at hK
      linarith
    have hs0 : s = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by
        have := hbound j
        have := le_abs_self (lam j)
        exact mul_nonneg (by linarith) (hrel.2 j).1)).1 hzero
      funext j
      have hj := this j (Finset.mem_univ j)
      have hb := hbound j
      have := le_abs_self (lam j)
      rcases mul_eq_zero.1 hj with hj | hj
      · linarith
      · simpa using hj
    subst hs0
    have hxf : x ∈ feasible hard G g := ⟨hrel.1, fun j => by simpa using (hrel.2 j).2⟩
    refine ⟨hxf, ?_, rfl⟩
    rw [isMinOn_iff]
    intro y hy
    have := hmin (y, 0) (hrel0 y hy)
    simpa [hpen0] using this
  · rintro ⟨hxf, hmin, rfl⟩
    refine ⟨hrel0 x hxf, ?_⟩
    rw [isMinOn_iff] at hmin ⊢
    intro z hz
    have h1 := hmin x₀ hx₀
    have hK := OMA.key Q q hard G g x₀ lam c₁ c₂ hlam hdual z hz
    have hS := hnn z.2 (fun j => (hz.2 j).1)
    have hT := hsq z.2
    simp only [hpen0, add_zero]
    linarith
