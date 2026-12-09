import OMAStatements.S_mo_441947

-- Reduction mo-441947.R1 of Triangle drawn in region bounded by $x$-axis and polynomial with all real roots: supremum of ratio of areas?
-- Credit: @dreadloop
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Three smaller steps for mo-441947

`S := sSup ratios` and `F A := sSup (familyRatios A)`.

- `H1` (uniform gap): `ratios` is nonempty and bounded, and some `c < 1`
  bounds every ratio. This is a pointwise estimate on the integral defining
  a ratio; it does not mention suprema in `ℝ` beyond `sSup ratios ≤ c`.
- `H2` (domination): for `A ≥ 2`, every family ratio is at most `S`. The
  family polynomial `(1 - x²)(1 - (x/A)²)ⁿ` splits with real roots, so after
  the affine normalization used in `ratios`, each family triangle gives a
  global ratio. This is one embedding statement, for each fixed `A`.
- `H3` (approximation): every global ratio `r` is approximated from below,
  eventually in `A`, by some family ratio. This is the extremizing-family
  approximation applied to one fixed lobe at a time.

`main` then only combines these with `csSup` lemmas: `H1` gives
`sSup ratios ≤ c < 1`, `H2` bounds `F A` above by `S`, and `H3` bounds
`F A` below eventually, so `F A → S` by `tendsto_order`.
-/

namespace OMA.R_mo_441947_R1

open OMA.S_mo_441947 Filter
open scoped Topology

/-- Uniform bound below `1` for all ratios, plus nonemptiness and boundedness. -/
def H1 : Prop :=
  ratios.Nonempty ∧ BddAbove ratios ∧ ∃ c : ℝ, c < 1 ∧ ∀ r ∈ ratios, r ≤ c

/-- For `A ≥ 2`, every family ratio is dominated by the global supremum. -/
def H2 : Prop :=
  ∀ (A : ℝ), 2 ≤ A → ∀ r ∈ familyRatios A, r ≤ sSup ratios

/-- Every global ratio is approximated from below by family ratios for all large `A`. -/
def H3 : Prop :=
  ∀ (r : ℝ), r ∈ ratios → ∀ ε : ℝ, 0 < ε →
    ∃ A0 : ℝ, ∀ A ≥ A0, ∃ r' ∈ familyRatios A, r - ε < r'

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_441947.main := by
  intro h1 h2 h3
  obtain ⟨hne, hbdd, c, hc1, hc⟩ := h1
  have hSlt : sSup ratios < 1 := lt_of_le_of_lt (csSup_le hne hc) hc1
  refine ⟨hSlt, ?_⟩
  rw [tendsto_order]
  constructor
  · -- lower bound: eventually `a' < F A` for every `a' < S`
    intro a' ha'
    obtain ⟨r, hr, har⟩ := (lt_csSup_iff hbdd hne).1 ha'
    obtain ⟨A0, hA0⟩ := h3 r hr (r - a') (by linarith)
    rw [Filter.eventually_atTop]
    refine ⟨max A0 2, fun A hA => ?_⟩
    have hA0A : A0 ≤ A := le_trans (le_max_left _ _) hA
    have h2A : 2 ≤ A := le_trans (le_max_right _ _) hA
    obtain ⟨r', hr', hrr'⟩ := hA0 A hA0A
    have hbddF : BddAbove (familyRatios A) :=
      ⟨sSup ratios, fun x hx => h2 A h2A x hx⟩
    have hle : r' ≤ sSup (familyRatios A) := le_csSup hbddF hr'
    linarith
  · -- upper bound: eventually `F A < a'` for every `a' > S`
    intro a' ha'
    obtain ⟨r0, hr0⟩ := hne
    obtain ⟨A0, hA0⟩ := h3 r0 hr0 1 one_pos
    rw [Filter.eventually_atTop]
    refine ⟨max A0 2, fun A hA => ?_⟩
    have hA0A : A0 ≤ A := le_trans (le_max_left _ _) hA
    have h2A : 2 ≤ A := le_trans (le_max_right _ _) hA
    obtain ⟨r', hr', -⟩ := hA0 A hA0A
    have hnonempty : (familyRatios A).Nonempty := ⟨r', hr'⟩
    have hle : sSup (familyRatios A) ≤ sSup ratios :=
      csSup_le hnonempty (fun x hx => h2 A h2A x hx)
    linarith

end OMA.R_mo_441947_R1
