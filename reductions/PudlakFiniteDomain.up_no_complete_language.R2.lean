import FormalConjectures.Paper.PudlakFiniteDomainConjectures

/-!
# Universal Unambiguous Verifier Reduction for `up_no_complete_language`

Splits `PudlakFiniteDomain.up_no_complete_language` (Hartmanis–Hemachandra [HH88];
Pudlák [Pu17]) into:
- `H1`: Any `UP`-complete language induces a single polynomial-time universal padded
  unambiguous verifier that captures every language in `UP` via a fixed index and
  polynomial padding bound (the forward direction of Hartmanis–Hemachandra [HH88]).
- `H2`: No such universal padded unambiguous polynomial-time verifier exists for `UP`.
-/

-- Credit: @BullXL

namespace OMA.R_PudlakFiniteDomain_up_no_complete_language_R2

/-- Every `UP`-complete language induces a universal padded unambiguous polynomial-time
verifier capturing all languages in `UP`. -/
def H1 : Prop :=
  ∀ L : ComplexityTheory.DecisionProblem,
    PudlakFiniteDomain.IsCompleteFor PudlakFiniteDomain.UP L →
    ∃ (q : Polynomial ℕ)
      (U : ((List Bool × List Bool × List Bool) × List Bool) → Bool),
      ComplexityTheory.IsPolyTime U ∧
      (∀ (i x pad w w' : List Bool),
        w.length ≤ q.eval (i.length + x.length + pad.length) →
        w'.length ≤ q.eval (i.length + x.length + pad.length) →
        U ((i, x, pad), w) = true →
        U ((i, x, pad), w') = true →
        w = w') ∧
      (∀ A ∈ PudlakFiniteDomain.UP,
        ∃ (i : List Bool) (t : Polynomial ℕ),
          ∀ x : List Bool,
            A x = true ↔
              ∃ w : List Bool,
                w.length ≤ q.eval (i.length + x.length + t.eval x.length) ∧
                U ((i, x, List.replicate (t.eval x.length) false), w) = true)

/-- Open Hartmanis–Hemachandra [HH88] conjecture: `UP` admits no universal padded
unambiguous polynomial-time verifier. -/
def H2 : Prop :=
  ¬∃ (q : Polynomial ℕ)
    (U : ((List Bool × List Bool × List Bool) × List Bool) → Bool),
    ComplexityTheory.IsPolyTime U ∧
    (∀ (i x pad w w' : List Bool),
      w.length ≤ q.eval (i.length + x.length + pad.length) →
      w'.length ≤ q.eval (i.length + x.length + pad.length) →
      U ((i, x, pad), w) = true →
      U ((i, x, pad), w') = true →
      w = w') ∧
    (∀ A ∈ PudlakFiniteDomain.UP,
      ∃ (i : List Bool) (t : Polynomial ℕ),
        ∀ x : List Bool,
          A x = true ↔
            ∃ w : List Bool,
              w.length ≤ q.eval (i.length + x.length + t.eval x.length) ∧
              U ((i, x, List.replicate (t.eval x.length) false), w) = true)

theorem main : H1 → H2 → type_of% @PudlakFiniteDomain.up_no_complete_language := by
  rintro h1 h2 ⟨L, hL⟩
  exact h2 (h1 L hL)

end OMA.R_PudlakFiniteDomain_up_no_complete_language_R2
