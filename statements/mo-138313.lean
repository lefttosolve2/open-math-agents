import Mathlib

/-!
# Drawing n red balls before n black balls

Source: https://mathoverflow.net/questions/138313
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

The question: balls are drawn without replacement from `R` red and `B` black balls; find an
efficient exact expression for the probability that `n` red balls are drawn before `n` black
balls.  The answer shows it equals the probability that among the first `2n-1` draws at least `n`
are red, i.e. `(∑_{r=n}^{2n-1} C(R,r) C(B,2n-1-r)) / C(R+B,2n-1)`.

`main` states this for all `R B n` with `n ≥ 1` and `2n-1 ≤ R+B` (the draw of `2n-1` balls
is possible).  Model: the draw order is a uniformly random arrangement; an arrangement is
recorded by its set `X` of red positions in `Fin (R+B)` (a subset of size `R`), all `C(R+B,R)`
such sets equally likely.  The event "n red balls are drawn before n black balls" is: at some
time `t` at least `n` reds and fewer than `n` blacks have been drawn among the first `t`
positions.  The left side is the probability of this event (favourable sets divided by all sets).
-/

namespace OMA.S_mo_138313

theorem main : ∀ R B n : ℕ, 1 ≤ n → 2 * n - 1 ≤ R + B →
    ((Finset.univ.filter (fun X : Finset (Fin (R + B)) =>
        X.card = R ∧ ∃ t ≤ R + B,
          n ≤ (X.filter (fun i => i.val < t)).card ∧
          ((Finset.univ.filter (fun i : Fin (R + B) => i.val < t)) \ X).card < n)).card : ℚ)
        / ((R + B).choose R : ℚ)
      = (∑ r ∈ Finset.Ico n (2 * n), (R.choose r : ℚ) * (B.choose (2 * n - 1 - r) : ℚ))
        / ((R + B).choose (2 * n - 1) : ℚ) := by
  sorry

end OMA.S_mo_138313
