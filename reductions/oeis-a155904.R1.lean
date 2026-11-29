import OMAStatements.S_oeis_a155904
import Mathlib

-- Reduction oeis-a155904.R1 of A155904: every odd m ≥ 15 is p + 2^x + 5·2^y with p an odd prime
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The cases `m ≤ 1000` are settled here by explicit witnesses (the triple `(p, x, y)`, found by a computer search
and checked by `norm_num`). What remains is split into two hypotheses.
-/

namespace OMA.R_oeis_a155904_R1

/-- `m > 1000` with `m % 4 = 1`. -/
def H1 : Prop :=
  ∀ m : ℕ, 15 ≤ m → Odd m → 1000 < m → m % 4 = 1 →
    ∃ p x y : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ x ∧ 1 ≤ y ∧ m = p + 2 ^ x + 5 * 2 ^ y

/-- `m > 1000` with `m % 4 = 3`. -/
def H2 : Prop :=
  ∀ m : ℕ, 15 ≤ m → Odd m → 1000 < m → m % 4 = 3 →
    ∃ p x y : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ x ∧ 1 ≤ y ∧ m = p + 2 ^ x + 5 * 2 ^ y

/-- Every `m ≤ 1000`, by explicit witnesses. -/
theorem small : ∀ m : ℕ, 15 ≤ m → Odd m → m ≤ 1000 →
    ∃ p x y : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ x ∧ 1 ≤ y ∧ m = p + 2 ^ x + 5 * 2 ^ y := by
  intro m hlo hodd hs
  interval_cases m
  · exact ⟨3, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨7, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨7, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨11, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨13, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨17, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨19, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨11, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨23, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨23, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨17, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨29, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨31, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨23, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨37, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨29, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨41, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨43, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨43, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨47, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨19, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨41, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨53, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨53, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨47, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨59, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨61, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨53, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨53, 2, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨67, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨59, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨71, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨73, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨67, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨79, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨71, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨83, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨83, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨17, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨89, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨61, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨83, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨83, 2, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨97, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨89, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨101, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨103, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨103, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨107, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨109, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨101, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨113, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨113, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨107, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨109, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨109, 2, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨113, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨113, 2, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨127, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨59, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨131, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨103, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨103, 2, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨137, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨139, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨131, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨113, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨113, 2, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨137, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨149, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨151, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨83, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 1, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨157, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨149, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨151, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨163, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨163, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨167, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨139, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨101, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨173, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨173, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨167, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨179, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨181, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨173, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨173, 2, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨157, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨179, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨191, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨193, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨193, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨197, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨199, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨191, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨193, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨193, 2, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨197, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨199, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨211, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨211, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨199, 3, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨67, 1, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨149, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨211, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨223, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨223, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨227, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨229, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨229, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨233, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨233, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨227, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨239, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨241, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨233, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨233, 2, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨97, 1, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨239, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨251, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨223, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨223, 2, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨257, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨229, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨251, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨263, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨263, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨257, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨269, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨271, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨263, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨263, 2, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨277, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨269, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨281, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨283, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨283, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨277, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨139, 1, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨281, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨293, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨293, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨227, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨269, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨271, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨293, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨293, 2, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨307, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨239, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨311, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨313, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 1, 6, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨317, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨317, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨311, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨313, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨313, 2, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨317, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨179, 1, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨331, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨263, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨263, 2, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨337, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨269, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨331, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨313, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨313, 2, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨347, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨349, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨281, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨353, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨353, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨347, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨359, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨331, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨353, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨353, 2, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨367, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨359, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨61, 1, 6, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨373, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨373, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨367, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨379, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨311, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨383, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨383, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨317, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨389, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨241, 1, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨383, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨383, 2, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨397, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨389, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨401, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨373, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨373, 2, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨397, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨409, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨401, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨383, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨383, 2, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨347, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨419, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨421, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨353, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨353, 2, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨397, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨419, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨431, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨433, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨433, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨367, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨439, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨431, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨443, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨443, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨137, 1, 6, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨449, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨421, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨443, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨443, 2, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨457, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨449, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨461, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨463, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨463, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨467, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨439, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨461, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨463, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨463, 2, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨467, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨479, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨331, 1, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨173, 1, 6, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨173, 2, 6, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨487, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨479, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨491, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨463, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨463, 2, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨487, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨499, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨491, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨503, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨503, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨197, 1, 6, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨509, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨509, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨503, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨503, 2, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨487, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨509, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨521, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨523, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨523, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨457, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨499, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨521, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨523, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨523, 2, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨467, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨509, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨541, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨233, 1, 6, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨233, 2, 6, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨547, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨479, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨541, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨523, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨523, 2, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨557, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨409, 1, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨491, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨563, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨563, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨557, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨569, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨571, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨563, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨563, 2, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨577, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨569, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨571, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨433, 1, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨433, 2, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨587, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨439, 1, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨521, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨593, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨593, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨587, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨599, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨601, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨593, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨593, 2, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨607, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨599, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨601, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨613, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨613, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨617, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨619, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨311, 1, 6, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨613, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨613, 2, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨617, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨619, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨631, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨563, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨5, 1, 7, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨607, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨569, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨641, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨643, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨643, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨647, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨619, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨641, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨653, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨653, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨647, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨659, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨661, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨653, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨653, 2, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨37, 1, 7, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨659, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨661, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨673, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨673, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨677, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨677, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨37, 4, 7, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨683, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨683, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨677, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨659, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨691, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨683, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨683, 2, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨547, 1, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨389, 1, 6, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨701, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨673, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨673, 2, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨677, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨709, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨701, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨683, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨683, 2, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨647, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨719, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨691, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨653, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨653, 2, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨727, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨719, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨701, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨733, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨733, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨727, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨739, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨431, 1, 6, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨743, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨743, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨677, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨739, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨751, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨743, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨743, 2, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨757, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨449, 1, 6, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨761, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨733, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨733, 2, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨757, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨769, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨761, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨773, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨773, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨467, 1, 6, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨769, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨751, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨773, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨773, 2, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨787, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨719, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨761, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨643, 1, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨643, 2, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨797, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨769, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨491, 1, 6, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨773, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨773, 2, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨797, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨809, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨811, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨743, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨743, 2, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨787, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨809, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨821, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨823, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨823, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨827, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨829, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨821, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨823, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨823, 2, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨827, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨839, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨811, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨773, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨773, 2, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨811, 3, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨839, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨821, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨853, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨853, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨857, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨859, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨859, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨863, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨863, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨857, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨859, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨241, 1, 7, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨863, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨863, 2, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨877, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨809, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨881, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨883, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨883, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨887, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨859, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨881, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨883, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨883, 2, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨887, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨829, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨751, 1, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨593, 1, 6, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨593, 2, 6, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨907, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨839, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨911, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨883, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨883, 2, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨907, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨919, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨911, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨853, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨853, 2, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨857, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨929, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨929, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨863, 1, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨863, 2, 4, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨937, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨929, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨941, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨313, 1, 7, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨313, 2, 7, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨947, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨919, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨941, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨953, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨953, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨947, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨929, 1, 3, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨811, 1, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨953, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨953, 2, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨967, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨659, 1, 6, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨971, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨823, 1, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨823, 2, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨977, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨829, 1, 5, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨971, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨983, 1, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨983, 2, 1, by norm_num⟩
  · exact absurd hodd (by decide)
  · exact ⟨977, 1, 2, by norm_num⟩
  · exact absurd hodd (by decide)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a155904.main := by
  intro h1 h2 m hlo hodd
  rcases Nat.lt_or_ge 1000 m with hl | hs
  ·
    have hpar := Nat.odd_iff.mp hodd
    rcases (show m % 4 = 1 ∨ m % 4 = 3 by omega) with hc | hc
    · exact h1 m hlo hodd hl hc
    · exact h2 m hlo hodd hl hc
  · exact small m hlo hodd hs

end OMA.R_oeis_a155904_R1
