import FormalConjectures.ErdosProblems.«60»

-- Reduction Erdos60.erdos_60.variants.two_copies.R3 of Erdős Problem 60 — two copies
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The root asks for at least 2 four-cycles when G has more than ex(n, C4) edges. For a natural
-- count x of copies, `2 ≤ x` is exactly `x ≠ 0 ∧ x ≠ 1`, and `x ≠ 0` is immediate from
-- extremality (`ex < #edges` forces a copy). So the whole content is the `x ≠ 1` half:
--   H1 here: no graph above the extremal number has exactly one copy of C4 (the crux),
--   H2 here: every graph above the extremal number has a copy (extremality).

namespace OMA.R_Erdos60_erdos_60_variants_two_copies_R3

open SimpleGraph Filter

/-- The crux: no graph with more than `ex(n, C4)` edges has exactly one copy of `C4`. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    extremalNumber n (cycleGraph 4) < G.edgeFinset.card →
    {H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4)}.ncard ≠ 1

/-- Extremality: a graph with more than `ex(n, C4)` edges contains a copy of `C4`. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    extremalNumber n (cycleGraph 4) < G.edgeFinset.card →
    {H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4)}.ncard ≠ 0

theorem main : H1 → H2 → type_of% @Erdos60.erdos_60.variants.two_copies := by
  intro h1 h2
  filter_upwards [h1, h2] with n hn1 hn0
  intro G _ hedge
  have p := hn0 G hedge
  have q := hn1 G hedge
  omega

end OMA.R_Erdos60_erdos_60_variants_two_copies_R3
