import OMAStatements.S_mo_236969

-- Credit: @para1lel

namespace OMA.R_mo_236969_R1

open Filter OMA.S_mo_236969

/-- Along each tower, the normalized cover number grows by at most one per
step, up to nonnegative errors with finite sum. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ ε : ℕ → ℝ, Summable ε ∧ (∀ k, 0 ≤ ε k) ∧ ∀ k : ℕ,
    (minCoverSize (tower n (k + 1)) : ℝ) / (tower n (k + 1) : ℝ) ≤
      (minCoverSize (tower n k) : ℝ) / (tower n k : ℝ) + 1 + ε k

/-- The normalized cover numbers are bounded below by the tower height
minus a constant depending on the initial integer. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ B : ℝ, ∀ k : ℕ,
    (k : ℝ) - B ≤ (minCoverSize (tower n k) : ℝ) / (tower n k : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_mo_236969.main := by
  intro hStep hLower n hn
  obtain ⟨ε, hSum, hNonneg, hStep⟩ := hStep n hn
  obtain ⟨B, hB⟩ := hLower n hn
  let a (k : ℕ) : ℝ := (minCoverSize (tower n k) : ℝ) / (tower n k : ℝ) - (k : ℝ)
  let correction (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, ε i
  let b (k : ℕ) : ℝ := a k - correction k
  have hAnti : Antitone b := by
    apply antitone_nat_of_succ_le
    intro k
    have hIncrement : a (k + 1) ≤ a k + ε k := by
      dsimp only [a]
      push_cast
      linarith [hStep k]
    simp only [b, correction, Finset.sum_range_succ]
    linarith
  have hBound : BddBelow (Set.range b) := by
    refine ⟨-B - ∑' i, ε i, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hCorr : correction k ≤ ∑' i, ε i :=
      hSum.sum_le_tsum (Finset.range k) (fun i _ => hNonneg i)
    dsimp only [b, a]
    linarith [hB k]
  have hLimCorr : Tendsto correction atTop (nhds (∑' i, ε i)) := hSum.hasSum.tendsto_sum_nat
  have hLim := (tendsto_atTop_ciInf hAnti hBound).add hLimCorr
  refine ⟨(⨅ k, b k) + ∑' i, ε i, ?_⟩
  simpa only [b, sub_add_cancel] using hLim

end OMA.R_mo_236969_R1
