import Mathlib

/-!
# A min-recursion with binomial weights: the first values

For n >= 4 let f(n) = min over a in {ceil(n/2), ..., n-1} of (1/4) * choose(n, a) * f(a),
and f(n) = 1 for n < 4. The question asks for a closed form of f(n) and lists the first
ten values f(0..9) = 1, 1, 1, 1, 1, 1.25, 1.875, 3.28125, 6.5625, 14.765625.

This statement formalizes only that listed table of the first ten values, computed from
the recursive definition (as exact rationals, in the order f(0), ..., f(9)); the closed-form
question itself is not formalized. Here ceil(n/2) is written (n + 1) / 2 in natural-number
division, and the minimum is taken over the finite set Finset.Ico ((n + 1) / 2) n
(nonempty for n >= 4).

Source: https://mathoverflow.net/questions/350824
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_350824

/-- The recursion from the question, with values in the rationals. -/
noncomputable def f (n : ℕ) : ℚ :=
  if h : n < 4 then 1
  else
    ((Finset.Ico ((n + 1) / 2) n).attach.image
      (fun a : {a // a ∈ Finset.Ico ((n + 1) / 2) n} =>
        (1 / 4 : ℚ) * (n.choose a.1 : ℚ) * f a.1)).min'
      (Finset.Nonempty.image
        ⟨⟨n - 1, by simp only [Finset.mem_Ico]; omega⟩, Finset.mem_attach _ _⟩ _)
termination_by n
decreasing_by exact (Finset.mem_Ico.mp a.2).2

theorem main :
    (List.range 10).map f =
      [1, 1, 1, 1, 1, 5 / 4, 15 / 8, 105 / 32, 105 / 16, 945 / 64] := by sorry

end OMA.S_mo_350824
