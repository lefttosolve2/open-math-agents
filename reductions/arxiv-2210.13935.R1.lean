import OMAStatements.S_arxiv_2210_13935

-- Reduction arxiv-2210.13935.R1 of Pulled, pushed or failed: the demographic impact of a gene drive can change the nature of its spatial spread
-- Credit: @SirMacke
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- H1: no drive-invasion wave with speed v ≤ 0 (integrating factor exp(v z) on nD').
-- H2: no drive-invasion wave with 0 < v < 2 sqrt(bD - 1) (linearisation at (0,1): oscillation,
--     via w = exp(v z / 2) nD, which is positive and eventually satisfies w'' ≤ -δ w).
-- H3: the open core: a wave of speed exactly 2 sqrt(bD - 1) exists for every r > 0 as soon as
--     the linear speed is the minimal speed in both extreme regimes.

namespace OMA.R_arxiv_2210_13935_R1

open OMA.S_arxiv_2210_13935

def H1 : Prop :=
  ∀ (timing : Timing) (r c s h v : ℝ) (nD nW : ℝ → ℝ),
    0 < linearGrowth timing c s h → 0 < r → v ≤ 0 →
    ¬ IsDensityWave timing r c s h v nD nW

def H2 : Prop :=
  ∀ (timing : Timing) (r c s h v : ℝ) (nD nW : ℝ → ℝ),
    0 < linearGrowth timing c s h → 0 < r → 0 < v →
    v ^ 2 < 4 * linearGrowth timing c s h →
    ¬ IsDensityWave timing r c s h v nD nW

def H3 : Prop :=
  ∀ (timing : Timing) (c s h : ℝ),
    0 ≤ c → c ≤ 1 → 0 < s → s < 1 → 0 ≤ h → h ≤ 1 →
    0 < linearGrowth timing c s h →
    IsLeast (InfWaveSpeeds timing c s h) (2 * Real.sqrt (linearGrowth timing c s h)) →
    IsLeast (DensityWaveSpeeds timing 0 c s h) (2 * Real.sqrt (linearGrowth timing c s h)) →
    ∀ r : ℝ, 0 < r →
      ∃ nD nW : ℝ → ℝ,
        IsDensityWave timing r c s h (2 * Real.sqrt (linearGrowth timing c s h)) nD nW

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2210_13935.main := by
  intro h1 h2 h3 timing c s h hc0 hc1 hs0 hs1 hh0 hh1 hg hinf h0 r hr
  refine ⟨h3 timing c s h hc0 hc1 hs0 hs1 hh0 hh1 hg hinf h0 r hr, ?_⟩
  rintro v ⟨nD, nW, hw⟩
  by_contra hlt
  have hlt' : v < 2 * Real.sqrt (linearGrowth timing c s h) := lt_of_not_ge hlt
  rcases le_or_gt v 0 with hv | hv
  · exact h1 timing r c s h v nD nW hg hr hv hw
  · refine h2 timing r c s h v nD nW hg hr hv ?_ hw
    have hsq : Real.sqrt (linearGrowth timing c s h) ^ 2 = linearGrowth timing c s h :=
      Real.sq_sqrt hg.le
    nlinarith [Real.sqrt_nonneg (linearGrowth timing c s h)]

end OMA.R_arxiv_2210_13935_R1
