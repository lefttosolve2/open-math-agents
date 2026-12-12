import OMAStatements.S_mo_463426

/-!
Reduction of MO-463426. Credit: @SimonkingCat.

The two comparison lemmas isolate the issue raised in the original post,
namely transferring information on late particles to every tagged entrant.
H1 compares different rates using the same exponential tape. H2 compares
successive tags in the initially empty chain. H3 concerns only unit rate and
arbitrarily late tags, the regime accessible from the inlet-Palm equilibrium
of each fixed finite chain. Its distance cutoff is uniform in the chain size.
-/

open OMA.S_mo_463426 MeasureTheory
namespace OMA.R_mo_463426_R1

def H1 : Prop :=
  ∀ (N K j : ℕ) (α β : ℝ), 0 < α → α ≤ β →
    ∀ ω : Tape N K, transit α j ω ≤ transit β j ω

def H2 : Prop :=
  ∀ (N K j : ℕ) (x : ℝ),
    tapeLaw N K {ω | x < transit 1 j ω} ≤ tapeLaw N (K+1) {ω | x < transit 1 j ω}

def H3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ J : ℕ,
    ∀ (N j : ℕ), J ≤ j → j ≤ N → ∀ M : ℕ, ∃ L : ℕ, M ≤ L ∧
      tapeLaw N L {ω | C * (j : ℝ) < transit 1 j ω} ≤ ENNReal.ofReal ε

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_463426.main := by
  rintro rates tags ⟨C, hC, hl⟩ α hα hα1
  refine ⟨C, hC, fun ε hε => ?_⟩
  obtain ⟨J, hJ⟩ := hl ε hε
  refine ⟨J, fun N K j _ hj hN => ?_⟩
  obtain ⟨L, hKL, hL⟩ := hJ N j hj hN K
  have monot : Monotone (fun n : ℕ => tapeLaw N n {ω | C * (j : ℝ) < transit 1 j ω}) :=
    monotone_nat_of_le_succ (fun n => tags N n j (C * (j : ℝ)))
  exact (measure_mono fun ω hω => lt_of_lt_of_le hω (rates N K j α 1 hα hα1 ω)).trans
    ((monot hKL).trans hL)

end OMA.R_mo_463426_R1
