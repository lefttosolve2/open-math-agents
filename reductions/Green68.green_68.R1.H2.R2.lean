import OMAReductions.R_Green68_green_68_R1

/-! Reduce cubic concentration to excluding linearly many disjoint ten-point interpolation sets. -/

namespace OMA.R_Green68_green_68_R1_H2_R2
open Green68 MvPolynomial

/-- Extract disjoint ten-point cubic interpolation sets, leaving a set on one cubic. -/
def H1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (A : Finset (Fin 2 → ZMod p)),
  ∃ M : Finset (Finset (Fin 2 → ZMod p)),
    (∀ B ∈ M, B ⊆ A ∧ B.card = 10 ∧ ¬∃ F : MvPolynomial (Fin 2) (ZMod p),
      F ≠ 0 ∧ F.totalDegree ≤ 3 ∧ ∀ x ∈ B, eval x F = 0) ∧
    (M : Set (Finset (Fin 2 → ZMod p))).PairwiseDisjoint id ∧ ∃ F : MvPolynomial (Fin 2) (ZMod p),
      F ≠ 0 ∧ F.totalDegree ≤ 3 ∧ numOffCurve F A ≤ 10 * M.card

/-- In sub-Voloch arcs, every packing of disjoint cubic interpolation sets has size o(p). -/
def H2 : Prop := ∀ δ : ℝ, 0 < δ → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
  ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost 2 A →
    (A.card : ℝ) ≤ (44 : ℝ) / 45 * p + 8 / 9 → ∀ M : Finset (Finset (Fin 2 → ZMod p)),
    (∀ B ∈ M, B ⊆ A ∧ B.card = 10 ∧ ¬∃ F : MvPolynomial (Fin 2) (ZMod p),
      F ≠ 0 ∧ F.totalDegree ≤ 3 ∧ ∀ x ∈ B, eval x F = 0) →
    (M : Set (Finset (Fin 2 → ZMod p))).PairwiseDisjoint id → (M.card : ℝ) ≤ δ * p

theorem main : H1 → H2 → OMA.R_Green68_green_68_R1.H2 := by
  intro extract sparse ε hε
  obtain ⟨p₀,hp₀⟩ := sparse (ε / 10) (by positivity)
  refine ⟨p₀, fun p _ hp A hA hc => ?_⟩
  obtain ⟨M,hM,hd,F,hF,hdeg,hmiss⟩ := extract p A
  have hm := hp₀ p hp A hA hc M hM hd
  refine ⟨F,hF,hdeg,?_⟩
  have h : (numOffCurve F A : ℝ) ≤ 10 * (M.card : ℝ) := by exact_mod_cast hmiss
  linarith

end OMA.R_Green68_green_68_R1_H2_R2
