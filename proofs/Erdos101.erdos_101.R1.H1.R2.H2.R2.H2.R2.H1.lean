import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R2.H2.R2
-- Credit: @salesforceMekel
-- Double counting of incidences: every line meets the class in exactly one point, so summing the
-- number of lines through each point of the class counts every line once.

open EuclideanGeometry

/-- If every `L ∈ B` is related to exactly one element of `W`, the incidences number `B.card`. -/
lemma OMA.incidence_count {α β : Type*} (W : Finset α) (B : Finset β) (r : α → β → Prop)
    [d : ∀ p L, Decidable (r p L)]
    (h : ∀ L ∈ B, (W.filter (fun p => r p L)).card = 1) :
    ∑ p ∈ W, (B.filter (fun L => r p L)).card = B.card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  calc ∑ L ∈ B, ∑ p ∈ W, (if r p L then 1 else 0) = ∑ _L ∈ B, 1 :=
        Finset.sum_congr rfl (fun L hL => by rw [← Finset.card_filter]; exact h L hL)
    _ = B.card := by simp

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2.H1 := by
  classical
  intro W0 W1 W2 B h
  refine ⟨?_, ?_, ?_⟩
  · convert OMA.incidence_count W0 B (fun (p : ℝ²) (L : AffineSubspace ℝ ℝ²) => p ∈ L)
      (fun L hL => by convert (h L hL).1) using 2
  · convert OMA.incidence_count W1 B (fun (p : ℝ²) (L : AffineSubspace ℝ ℝ²) => p ∈ L)
      (fun L hL => by convert (h L hL).2.1) using 2
  · convert OMA.incidence_count W2 B (fun (p : ℝ²) (L : AffineSubspace ℝ ℝ²) => p ∈ L)
      (fun L hL => by convert (h L hL).2.2) using 2
