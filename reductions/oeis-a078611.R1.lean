import OMAStatements.S_oeis_a078611
import Mathlib

-- Reduction oeis-a078611.R1 of A078611: every prime p > 3 has 0 < k < p with p - k and p + k prime
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The cases `p ≤ 1000` are settled here by explicit witnesses (the number `k`, found by a computer search
and checked by `norm_num`). What remains is split into two hypotheses.
-/

namespace OMA.R_oeis_a078611_R1

/-- `p > 1000` with `p % 4 = 1`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → 1000 < p → p % 4 = 1 →
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime

/-- `p > 1000` with `p % 4 = 3`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → 1000 < p → p % 4 = 3 →
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime

/-- Every `p ≤ 1000`, by explicit witnesses. -/
theorem small : ∀ p : ℕ, p.Prime → 3 < p → p ≤ 1000 →
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  intro p hp hlo hs
  interval_cases p
  · norm_num at hp
  · exact ⟨2, by norm_num⟩
  · norm_num at hp
  · exact ⟨4, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · exact ⟨12, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨12, by norm_num⟩
  · norm_num at hp
  · exact ⟨12, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨12, by norm_num⟩
  · norm_num at hp
  · exact ⟨24, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨12, by norm_num⟩
  · norm_num at hp
  · exact ⟨18, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨12, by norm_num⟩
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨18, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨24, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨18, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨30, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨12, by norm_num⟩
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · exact ⟨30, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨24, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨24, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨18, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨30, by norm_num⟩
  · norm_num at hp
  · exact ⟨12, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨18, by norm_num⟩
  · norm_num at hp
  · exact ⟨12, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨36, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨30, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨12, by norm_num⟩
  · norm_num at hp
  · exact ⟨18, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨42, by norm_num⟩
  · norm_num at hp
  · exact ⟨30, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨30, by norm_num⟩
  · norm_num at hp
  · exact ⟨42, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨12, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨60, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨30, by norm_num⟩
  · norm_num at hp
  · exact ⟨48, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨12, by norm_num⟩
  · norm_num at hp
  · exact ⟨30, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨12, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨12, by norm_num⟩
  · norm_num at hp
  · exact ⟨42, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨12, by norm_num⟩
  · norm_num at hp
  · exact ⟨54, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨24, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨24, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨42, by norm_num⟩
  · norm_num at hp
  · exact ⟨36, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨36, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨18, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨30, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨36, by norm_num⟩
  · norm_num at hp
  · exact ⟨18, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨42, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨30, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨30, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨36, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨30, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨24, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨18, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨12, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨30, by norm_num⟩
  · norm_num at hp
  · exact ⟨12, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨12, by norm_num⟩
  · norm_num at hp
  · exact ⟨24, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨18, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨24, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨18, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨84, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨18, by norm_num⟩
  · norm_num at hp
  · exact ⟨24, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨24, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨12, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨54, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨12, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨42, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨54, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨48, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨42, by norm_num⟩
  · norm_num at hp
  · exact ⟨24, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨78, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨24, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨36, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨48, by norm_num⟩
  · norm_num at hp
  · exact ⟨30, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨30, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨30, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨42, by norm_num⟩
  · norm_num at hp
  · exact ⟨30, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨24, by norm_num⟩
  · norm_num at hp
  · exact ⟨12, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨12, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨42, by norm_num⟩
  · norm_num at hp
  · exact ⟨30, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨18, by norm_num⟩
  · norm_num at hp
  · exact ⟨30, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨54, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨24, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨36, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨18, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨18, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨18, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨42, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨84, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨12, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨66, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨18, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨30, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨60, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨18, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨54, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨36, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨24, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨12, by norm_num⟩
  · norm_num at hp
  · exact ⟨42, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨60, by norm_num⟩
  · norm_num at hp
  · exact ⟨36, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨30, by norm_num⟩
  · norm_num at hp
  · exact ⟨78, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨18, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨24, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨30, by norm_num⟩
  · norm_num at hp
  · exact ⟨48, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨24, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨90, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨60, by norm_num⟩
  · norm_num at hp
  · exact ⟨24, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨24, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨30, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨30, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨90, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨18, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨30, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨12, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨24, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨30, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨42, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨6, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨30, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨72, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨90, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a078611.main := by
  intro h1 h2 p hp hlo
  rcases Nat.lt_or_ge 1000 p with hl | hs
  · rcases Nat.Prime.eq_two_or_odd hp with h2' | hodd
    · omega
    · rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with hc | hc
      · exact h1 p hp hlo hl hc
      · exact h2 p hp hlo hl hc
  · exact small p hp hlo hs

end OMA.R_oeis_a078611_R1
