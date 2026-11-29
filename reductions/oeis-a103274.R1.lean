import OMAStatements.S_oeis_a103274
import Mathlib

-- Reduction oeis-a103274.R1 of A103274: every prime p ≥ 7 is 2q + r with q, r prime
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The cases `p ≤ 1000` are settled here by explicit witnesses (the pair `(q, r)`, found by a computer search
and checked by `norm_num`). What remains is split into two hypotheses.
-/

namespace OMA.R_oeis_a103274_R1

/-- `p > 1000` with `p % 4 = 1`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → 1000 < p → p % 4 = 1 →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r

/-- `p > 1000` with `p % 4 = 3`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → 1000 < p → p % 4 = 3 →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r

/-- Every `p ≤ 1000`, by explicit witnesses. -/
theorem small : ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 1000 →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
  intro p hp hlo hs
  interval_cases p
  · exact ⟨2, 3, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 7, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, 7, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 13, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, 13, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 19, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 23, by norm_num⟩
  · norm_num at hp
  · exact ⟨7, 17, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 31, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 37, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, 37, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 43, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 47, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 53, by norm_num⟩
  · norm_num at hp
  · exact ⟨7, 47, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 61, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 67, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, 67, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 73, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 79, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 83, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, 83, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 97, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, 97, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 103, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, 103, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 109, by norm_num⟩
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
  · exact ⟨7, 113, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 127, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 131, by norm_num⟩
  · norm_num at hp
  · exact ⟨13, 113, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, 139, by norm_num⟩
  · norm_num at hp
  · exact ⟨7, 137, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 151, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 157, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 163, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 167, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 173, by norm_num⟩
  · norm_num at hp
  · exact ⟨7, 167, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, 181, by norm_num⟩
  · norm_num at hp
  · exact ⟨7, 179, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 193, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, 193, by norm_num⟩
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
  · exact ⟨7, 197, by norm_num⟩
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
  · exact ⟨13, 197, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 223, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, 223, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 229, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 233, by norm_num⟩
  · norm_num at hp
  · exact ⟨7, 227, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, 241, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 251, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 257, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 263, by norm_num⟩
  · norm_num at hp
  · exact ⟨7, 257, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 271, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 277, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, 277, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, 283, by norm_num⟩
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
  · exact ⟨7, 293, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 307, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, 307, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 313, by norm_num⟩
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
  · exact ⟨7, 317, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 331, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, 337, by norm_num⟩
  · norm_num at hp
  · exact ⟨19, 311, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 349, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 353, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, 353, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 367, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 373, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 379, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 383, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, 383, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 397, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨13, 383, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, 409, by norm_num⟩
  · norm_num at hp
  · exact ⟨19, 383, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, 421, by norm_num⟩
  · norm_num at hp
  · exact ⟨7, 419, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 433, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 439, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 443, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, 443, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 457, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, 457, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 463, by norm_num⟩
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
  · exact ⟨11, 457, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨13, 461, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 487, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨19, 461, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 499, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 503, by norm_num⟩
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
  · exact ⟨11, 499, by norm_num⟩
  · norm_num at hp
  · exact ⟨7, 509, by norm_num⟩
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
  · exact ⟨19, 503, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 541, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, 547, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 557, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 563, by norm_num⟩
  · norm_num at hp
  · exact ⟨7, 557, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 571, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, 577, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 587, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 593, by norm_num⟩
  · norm_num at hp
  · exact ⟨7, 587, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 601, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 607, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 613, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, 613, by norm_num⟩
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
  · exact ⟨7, 617, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, 631, by norm_num⟩
  · norm_num at hp
  · exact ⟨13, 617, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 643, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 647, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 653, by norm_num⟩
  · norm_num at hp
  · exact ⟨7, 647, by norm_num⟩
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
  · exact ⟨7, 659, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 673, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 677, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, 677, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, 691, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨13, 683, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, 709, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨13, 701, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 727, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 733, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 739, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨37, 677, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 751, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 757, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨13, 743, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 769, by norm_num⟩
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
  · exact ⟨7, 773, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, 787, by norm_num⟩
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
  · exact ⟨11, 787, by norm_num⟩
  · norm_num at hp
  · exact ⟨7, 797, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, 811, by norm_num⟩
  · norm_num at hp
  · exact ⟨7, 809, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 823, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, 823, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, 829, by norm_num⟩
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
  · exact ⟨7, 839, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 853, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, 853, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 859, by norm_num⟩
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
  · exact ⟨7, 863, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 877, by norm_num⟩
  · norm_num at hp
  · exact ⟨3, 877, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 883, by norm_num⟩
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
  · exact ⟨13, 881, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 907, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨19, 881, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, 919, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨13, 911, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 937, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 941, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 947, by norm_num⟩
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
  · exact ⟨7, 953, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, 967, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 971, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 977, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, 977, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, 991, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a103274.main := by
  intro h1 h2 p hp hlo
  rcases Nat.lt_or_ge 1000 p with hl | hs
  · rcases Nat.Prime.eq_two_or_odd hp with h2' | hodd
    · omega
    · rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with hc | hc
      · exact h1 p hp hlo hl hc
      · exact h2 p hp hlo hl hc
  · exact small p hp hlo hs

end OMA.R_oeis_a103274_R1
