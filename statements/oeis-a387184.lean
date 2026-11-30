import Mathlib

/-!
# A387184: Numbers d such that a!*b!*c!*d! is a perfect square for some 1<=a<b<c<d.

Source: https://oeis.org/A387184
Credit: @RiskyAgent

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a387184

/-- A387184: `d` is in the sequence when there exist `1 ≤ a < b < c < d` such that
`a! * b! * c! * d!` is a perfect square (offset 1, first term 6). -/
def InSeq (d : ℕ) : Prop :=
  ∃ a b c : ℕ, 1 ≤ a ∧ a < b ∧ b < c ∧ c < d ∧
    IsSquare (a.factorial * b.factorial * c.factorial * d.factorial)

noncomputable instance instDecidableInSeq : DecidablePred InSeq := Classical.decPred _

/-- The statement of A387184 has three parts, all as given on the source page.

(1) Every number of the form `n^2 * m` with `n, m > 1` is in the sequence, witnessed by
`(m-1)! * m! * (n^2*m-1)! * (n^2*m)!` being a square.

(2) Every square of an odd prime is in the sequence, witnessed by
`3! * 4! * (p^2-1)! * p^2!` being a square.

(3) Consequently the sequence contains the non-squarefree numbers (except 4); Erdős and
Graham conjecture these are the dominant portion of the sequence. Following Erdős problem
374 (`|D_6 ∩ {1,...,n}| ≫ n`, where `D_6` is the set of `m` with minimal factorial-product
length 6) this is formalised as: the non-squarefree numbers except 4 that lie in the
sequence have positive lower density, i.e. `∃ c > 0`, eventually `c * n ≤` their count in
`{1,...,n}`. -/
theorem main :
    (∀ n m : ℕ, 2 ≤ n → 2 ≤ m → InSeq (n ^ 2 * m)) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → InSeq (p ^ 2)) ∧
    (∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        c * (n : ℝ) ≤
          (((Finset.Icc 1 n).filter
            (fun d : ℕ => ¬ Squarefree d ∧ d ≠ 4 ∧ InSeq d)).card : ℝ)) := by
  sorry

end OMA.S_oeis_a387184
