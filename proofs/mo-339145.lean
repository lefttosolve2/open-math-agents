import OMAStatements.S_mo_339145

namespace D8RankOne
open OMA.S_mo_339145

lemma cost_identity {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    2*rankOneCost A x = 2*rankOneCost (symmetricPart A) x+
      ∑ i,∑ j,(A i j-A j i)^2/2 := by
  have ht : (∑ i,∑ j,(A j i-x i*x j)^2)=rankOneCost A x := by
    rw [Finset.sum_comm]
    unfold rankOneCost
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm (x j) (x i)]
  calc
    2*rankOneCost A x=∑ i,∑ j,((A i j-x i*x j)^2+(A j i-x i*x j)^2) := by
      simp only [Finset.sum_add_distrib,ht,rankOneCost]
      ring
    _ = ∑ i,∑ j,(2*(symmetricPart A i j-x i*x j)^2+(A i j-A j i)^2/2) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold symmetricPart
      ring
    _ = _ := by simp only [Finset.sum_add_distrib,Finset.mul_sum,rankOneCost]

lemma whole : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ),
      (∀ y : Fin n → ℝ,rankOneCost A x ≤ rankOneCost A y) ↔
      (∀ y : Fin n → ℝ,rankOneCost (symmetricPart A) x ≤ rankOneCost (symmetricPart A) y) := by
  intro n A x
  constructor
  · intro h y
    have hx := cost_identity A x
    have hy := cost_identity A y
    have hxy := h y
    linarith
  · intro h y
    have hx := cost_identity A x
    have hy := cost_identity A y
    have hxy := h y
    linarith

end D8RankOne

theorem OMA.solution : type_of% @OMA.S_mo_339145.main := D8RankOne.whole
