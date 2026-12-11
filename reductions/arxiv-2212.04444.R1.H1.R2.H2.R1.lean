import OMAReductions.R_arxiv_2212_04444_R1_H1_R2

/-!
# Exact small comparisons and transport of strict competitors

The large-size hypotheses use the uniform deletion argument for Conjecture 3.3
of arXiv:2212.04444. The exponent in H3 is strictly below the ceiling in H4.
The finite cases are the five-to-seven comparison and upper sizes 9 through 99.
-/

namespace OMA.R_arxiv_2212_04444_R1_H1_R2_H2_R1

open OMA.S_arxiv_2212_04444

/-- The first comparison of this interval is for five and seven vectors. -/
def H1 : Prop := transition 2 ≤ transition 3

/-- The remaining finite comparisons have upper odd size between 9 and 99. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k < 49 → transition k ≤ transition (k + 1)

/-- The explicit three-direction competitor gives an upper limit on the good exponents. -/
def H3 : Prop :=
  ∀ k : ℕ, 49 ≤ k →
    ∃ X : Configuration (2 * (k + 1) + 1), UnitConfiguration X ∧
      framePotential (2 - (13 / 10) / (2 * (k : ℝ) + 3)) X <
      framePotential (2 - (13 / 10) / (2 * (k : ℝ) + 3)) (repeatedAxes (k + 1))

/-- Transport a strict violation of axis optimality down by two points. -/
def H4 : Prop :=
  ∀ k : ℕ, 49 ≤ k → ∀ p : ℝ, 0 < p → p < 2 - (32 / 25) / (2 * (k : ℝ) + 3) →
    (∃ X : Configuration (2 * (k + 1) + 1), UnitConfiguration X ∧
      framePotential p X < framePotential p (repeatedAxes (k + 1))) →
    ∃ Y : Configuration (2 * k + 1), UnitConfiguration Y ∧
      framePotential p Y < framePotential p (repeatedAxes k)

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2212_04444_R1_H1_R2.H2 := by
  intro five_seven finite competitor transport k hk _
  by_cases hfirst : k = 2
  · subst k
    exact five_seven
  by_cases hfinite : k < 49
  · exact finite k (by omega) hfinite
  have hlarge : 49 ≤ k := by omega
  let p₀ : ℝ := 2 - (13 / 10) / (2 * (k : ℝ) + 3)
  let ceiling : ℝ := 2 - (32 / 25) / (2 * (k : ℝ) + 3)
  have hn : (0 : ℝ) < 2 * (k : ℝ) + 3 := by positivity
  have hn' : (3 : ℝ) ≤ 2 * (k : ℝ) + 3 := by
    have hk₀ : (0 : ℝ) ≤ (k : ℝ) := by positivity
    linarith
  have hp₀ : 0 < p₀ := by
    dsimp [p₀]
    rw [sub_pos, div_lt_iff₀ hn]
    linarith
  have hceiling : p₀ < ceiling := by
    dsimp [p₀, ceiling]
    have hcoeff : (32 / 25 : ℝ) < 13 / 10 := by norm_num
    linarith only [div_lt_div_of_pos_right hcoeff hn]
  let good (j : ℕ) : Set ℝ :=
    {x | ∀ p : ℝ, 0 < p → p < x → ∀ X : Configuration (2 * j + 1),
      UnitConfiguration X → framePotential p (repeatedAxes j) ≤ framePotential p X}
  have hzero (j : ℕ) : 0 ∈ good j := by
    intro p hp hx
    exact (lt_asymm hp hx).elim
  have bad_large : ∃ X : Configuration (2 * (k + 1) + 1), UnitConfiguration X ∧
      framePotential p₀ X < framePotential p₀ (repeatedAxes (k + 1)) :=
    competitor k hlarge
  have bad_small := transport k hlarge p₀ hp₀ hceiling bad_large
  have bound (j : ℕ) (hbad : ∃ X : Configuration (2 * j + 1), UnitConfiguration X ∧
      framePotential p₀ X < framePotential p₀ (repeatedAxes j))
      (x : ℝ) (hx : x ∈ good j) : x ≤ p₀ := by
    obtain ⟨X, hX, hlt⟩ := hbad
    by_contra! hpx
    exact (not_lt_of_ge (hx p₀ hp₀ hpx X hX)) hlt
  change sSup (good k) ≤ sSup (good (k + 1))
  apply csSup_le_csSup ⟨p₀, fun x hx ↦ bound (k + 1) bad_large x hx⟩ ⟨0, hzero k⟩
  intro x hx p hp hpx X hX
  by_contra! hviol
  have hpceil : p < ceiling := (hpx.trans_le (bound k bad_small x hx)).trans hceiling
  obtain ⟨Y, hY, hbad⟩ := transport k hlarge p hp hpceil ⟨X, hX, hviol⟩
  exact (not_lt_of_ge (hx p hp hpx Y hY)) hbad

end OMA.R_arxiv_2212_04444_R1_H1_R2_H2_R1
