import OMAStatements.S_oeis_a095017
import Mathlib

-- Reduction oeis-a095017.R1 of A095017: for every n ≥ 1 there is a twin prime pair (p, p + 2) with 2^n < p ≤ 2^(n+1)
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The cases `n ≤ 20` are settled here by explicit witnesses (the prime `p`, found by a computer search
and checked by `norm_num`). What remains is split into two hypotheses.
-/

namespace OMA.R_oeis_a095017_R1

/-- `n > 20` with `Even n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 20 < n → Even n →
    ∃ p : ℕ, 2 ^ n < p ∧ p ≤ 2 ^ (n + 1) ∧ p.Prime ∧ (p + 2).Prime

/-- `n > 20` with `Odd n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 20 < n → Odd n →
    ∃ p : ℕ, 2 ^ n < p ∧ p ≤ 2 ^ (n + 1) ∧ p.Prime ∧ (p + 2).Prime

/-- Every `n ≤ 20`, by explicit witnesses. -/
theorem small : ∀ n : ℕ, 1 ≤ n → n ≤ 20 →
    ∃ p : ℕ, 2 ^ n < p ∧ p ≤ 2 ^ (n + 1) ∧ p.Prime ∧ (p + 2).Prime := by
  intro n hlo hs
  interval_cases n
  · exact ⟨3, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨41, by norm_num⟩
  · exact ⟨71, by norm_num⟩
  · exact ⟨137, by norm_num⟩
  · exact ⟨269, by norm_num⟩
  · exact ⟨521, by norm_num⟩
  · exact ⟨1031, by norm_num⟩
  · exact ⟨2081, by norm_num⟩
  · exact ⟨4127, by norm_num⟩
  · exact ⟨8219, by norm_num⟩
  · exact ⟨16451, by norm_num⟩
  · exact ⟨32801, by norm_num⟩
  · exact ⟨65537, by norm_num⟩
  · exact ⟨131111, by norm_num⟩
  · exact ⟨262151, by norm_num⟩
  · exact ⟨524351, by norm_num⟩
  · exact ⟨1048889, by norm_num⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a095017.main := by
  intro h1 h2 n hlo
  rcases Nat.lt_or_ge 20 n with hl | hs
  · rcases Nat.even_or_odd n with hc | hc
    · exact h1 n hlo hl hc
    · exact h2 n hlo hl hc
  · exact small n hlo hs

end OMA.R_oeis_a095017_R1
