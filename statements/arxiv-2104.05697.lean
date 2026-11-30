import Mathlib

/-!
# Forward differences of powers at one

Alessandro Giacchetto, Reinier Kramer and Danilo Lewański,
*A new spin on Hurwitz theory and ELSV via theta characteristics*, Lemma 7.10, equation (7.23).
https://arxiv.org/abs/2104.05697

The ν-th unit forward difference of the n-th power at one equals ν! times the complete
homogeneous symmetric polynomial of degree n − ν evaluated at 1 through ν + 1.
It also equals ν! times the Stirling number of the second kind S(n + 1, ν + 1).
-/

namespace OMA.S_arxiv_2104_05697

/-- The degree-d complete homogeneous polynomial evaluated at 1, …, k.
The recurrence separates terms that use k at least once from terms that omit k. -/
def homogeneousAtConsecutive : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | d + 1, k + 1 =>
    homogeneousAtConsecutive (d + 1) k + (k + 1) * homogeneousAtConsecutive d (k + 1)

open Function

theorem main : ∀ (n ν : ℕ), ν ≤ n →
    (fwdDiff (1 : ℤ))^[ν] (fun x ↦ x ^ n) 1 =
      (ν.factorial : ℤ) * (homogeneousAtConsecutive (n - ν) (ν + 1) : ℤ) ∧
    (ν.factorial : ℤ) * (homogeneousAtConsecutive (n - ν) (ν + 1) : ℤ) =
      (ν.factorial : ℤ) * (Nat.stirlingSecond (n + 1) (ν + 1) : ℤ) := by
  sorry

end OMA.S_arxiv_2104_05697
