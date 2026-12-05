import OMAReductions.R_Erdos910_erdos_910_parts_ii_R3

-- Reduction Erdos910.erdos_910.parts.ii.R3.H1.R1 of step Erdos910.erdos_910.parts.ii.R3.H1
-- Credit: @para1lel

namespace OMA.R_Erdos910_erdos_910_parts_ii_R3_H1_R1

open Set Cardinal
open scoped Cardinal

/-- Find one connected core with sufficiently many freely adjoinable limit points. -/
def H1 : Prop := ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X →
  smallInductiveDimension X = 2 →
  (¬ ∃ (T : Set (EuclideanSpace ℝ (Fin n))) (S : Set (EuclideanSpace ℝ (Fin 2))),
    T ⊆ X ∧ 1 < smallInductiveDimension T ∧ Nonempty (S ≃ₜ T)) →
  ∃ A : Set (EuclideanSpace ℝ (Fin n)), A ⊆ X ∧ IsConnected A ∧ A.Nontrivial ∧
    𝔠 < 2 ^ #((X ∩ closure A) \ A : Set (EuclideanSpace ℝ (Fin n)))

/-- Adjoining arbitrary limit points of a connected core yields distinct connected sets. -/
def H2 : Prop := ∀ (n : ℕ) (X A : Set (EuclideanSpace ℝ (Fin n))), A ⊆ X →
  IsConnected A → A.Nontrivial →
  2 ^ #((X ∩ closure A) \ A : Set (EuclideanSpace ℝ (Fin n))) ≤
    #{V : Set (EuclideanSpace ℝ (Fin n)) | V ⊆ X ∧ IsConnected V ∧ V.Nontrivial}

theorem main : H1 → H2 → OMA.R_Erdos910_erdos_910_parts_ii_R3.H1 := by
  intro h1 h2 n X hc hd hp
  obtain ⟨A, hAX, hA, hn, hpow⟩ := h1 n X hc hd hp
  exact hpow.trans_le (h2 n X A hAX hA hn)

end OMA.R_Erdos910_erdos_910_parts_ii_R3_H1_R1
