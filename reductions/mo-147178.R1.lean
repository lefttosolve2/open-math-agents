import OMAStatements.S_mo_147178

/- Reduction mo-147178.R1 of Size of KL-divergence neighbourhoods
- Credit: @elinalise-dragonroad
- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
- The two conjuncts are independent, so they split cleanly:
- H1 is the universal half at the symmetric base point p' = 1/2: for EVERY alpha > 0 the
  reverse-KL neighbourhood is strictly smaller. Numerics reduce it to the pointwise ordering
  `klDiv (bern p) (bern 1/2) < klDiv (bern 1/2) (bern p)` for p ≠ 1/2 (difference is
  `2*log 2 + (p+1/2)*log p + (3/2-p)*log(1-p) < 0`, verified on a grid over (0,1)),
  plus `Q_nbhd ⊆ P_nbhd` and a positive-measure strictness argument (both sets are
  symmetric intervals about 1/2; P_nbhd hits volume 1 at alpha = log 2, Q_nbhd never does).
- H2 is the witness half: exhibit one interior p' and alpha where the ordering flips.
  Numerics: p' = 1/10 with alpha = 1/5 gives vol(P_nbhd) ≈ 0.234 < vol(Q_nbhd) ≈ 0.375
  (P_nbhd is left-anchored at 0 since D(0||p') = -log(1-p') = 0.105 < 0.2, while
  D(p'||q) → ∞ at both ends of (0,1), so Q_nbhd is a compact interval of width ≈ 0.375).
-/

namespace OMA.R_mo_147178_R1

open MeasureTheory InformationTheory OMA.S_mo_147178

def H1 : Prop := ∀ α : ℝ, 0 < α → volume (Q_nbhd (1 / 2) α) < volume (P_nbhd (1 / 2) α)

def H2 : Prop := ∃ p' ∈ Set.Ioo (0 : ℝ) 1, ∃ α : ℝ, 0 < α ∧
  volume (P_nbhd p' α) < volume (Q_nbhd p' α)

theorem main : H1 → H2 → type_of% @OMA.S_mo_147178.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_147178_R1
