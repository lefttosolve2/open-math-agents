import OMAStatements.S_oeis_a073703
import Mathlib

-- Reduction oeis-a073703.R1 of A073703: for every prime q there is a prime p with p + 2q prime
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The cases `q ≤ 1000` are settled here by explicit witnesses (the prime `p`, found by a computer search
and checked by `norm_num`). What remains is split into two hypotheses.
-/

namespace OMA.R_oeis_a073703_R1

/-- `q > 1000` with `q % 4 = 1`. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 1000 < q → q % 4 = 1 →
    ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime

/-- `q > 1000` with `q % 4 = 3`. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 1000 < q → q % 4 = 3 →
    ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime

/-- Every `q ≤ 1000`, by explicit witnesses. -/
theorem small : ∀ q : ℕ, q.Prime → q ≤ 1000 →
    ∃ p : ℕ, p.Prime ∧ (p + 2 * q).Prime := by
  intro q hp hs
  interval_cases q
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · exact ⟨5, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨13, by norm_num⟩
  · norm_num at hp
  · exact ⟨5, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨31, by norm_num⟩
  · norm_num at hp
  · exact ⟨5, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨13, by norm_num⟩
  · norm_num at hp
  · exact ⟨5, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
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
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨13, by norm_num⟩
  · norm_num at hp
  · exact ⟨5, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨31, by norm_num⟩
  · norm_num at hp
  · exact ⟨5, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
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
  · exact ⟨11, by norm_num⟩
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
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨13, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨13, by norm_num⟩
  · norm_num at hp
  · exact ⟨5, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨31, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · exact ⟨5, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num⟩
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
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨19, by norm_num⟩
  · norm_num at hp
  · exact ⟨5, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num⟩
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
  · exact ⟨11, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨43, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨19, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨19, by norm_num⟩
  · norm_num at hp
  · exact ⟨11, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨19, by norm_num⟩
  · norm_num at hp
  · exact ⟨11, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨43, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨13, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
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
  · exact ⟨13, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨31, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨11, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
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
  · exact ⟨7, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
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
  · exact ⟨5, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨13, by norm_num⟩
  · norm_num at hp
  · exact ⟨11, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨17, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · exact ⟨11, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · exact ⟨11, by norm_num⟩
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
  · exact ⟨17, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨13, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · exact ⟨5, by norm_num⟩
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
  · exact ⟨53, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨17, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨13, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨29, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨17, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨31, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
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
  · exact ⟨5, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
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
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · exact ⟨5, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨67, by norm_num⟩
  · norm_num at hp
  · exact ⟨11, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · exact ⟨5, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨19, by norm_num⟩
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
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num⟩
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
  · exact ⟨5, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨61, by norm_num⟩
  · norm_num at hp
  · exact ⟨11, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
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
  · exact ⟨17, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨67, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨23, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num⟩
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
  · exact ⟨17, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨19, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073703.main := by
  intro h1 h2 q hp
  rcases Nat.lt_or_ge 1000 q with hl | hs
  · rcases Nat.Prime.eq_two_or_odd hp with h2' | hodd
    · omega
    · rcases (show q % 4 = 1 ∨ q % 4 = 3 by omega) with hc | hc
      · exact h1 q hp hl hc
      · exact h2 q hp hl hc
  · exact small q hp hs

end OMA.R_oeis_a073703_R1
