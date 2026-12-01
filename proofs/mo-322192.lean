import OMAStatements.S_mo_322192

-- Problem: Unconditional lower bound for volume of blowup $\mu(B^\epsilon)$ for $\mu(B) \in (0, 1)$ and $\epsilon > 0$ not "too large"
-- Upstream: formal-conjectures statements/mo-322192.lean:0 (declaration OMA.S_mo_322192.main)
-- Credit: @ssepic (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Disproof. Take `X = ℝ`, `μ = (δ₀ + δ₁)/2` and `B = {0}`, so `μ(B) = 1/2`. For `0 < ε < 1` the
blowup `{x | dist(x, B) ≤ ε}` contains `0` but not `1`, so `1 - μ(B^ε) = 1/2`. Any bound
`1/2 ≤ ε p(ε)` on `(0, δ]` fails for small `ε`, since `ε p(ε) → 0` as `ε → 0`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322192.main) := by
  intro H
  let μ : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)
  have hval : ∀ S : Set ℝ, (0 : ℝ) ∈ S → (1 : ℝ) ∉ S → μ S = 2⁻¹ := by
    intro S h0 h1
    simp only [μ, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply,
      Set.indicator_of_mem h0, Set.indicator_of_notMem h1, Pi.one_apply, add_zero, smul_eq_mul,
      mul_one]
  haveI : IsProbabilityMeasure μ := ⟨by
    simp only [μ, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply_of_mem
      (Set.mem_univ _), smul_eq_mul]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩
  have hreal : ∀ S : Set ℝ, (0 : ℝ) ∈ S → (1 : ℝ) ∉ S → μ.real S = 1 / 2 := by
    intro S h0 h1
    rw [Measure.real, hval S h0 h1]
    simp
  have hB := hreal {0} rfl (by norm_num)
  obtain ⟨δ, hδ, -, p, hp⟩ := H ℝ μ {0} (measurableSet_singleton 0)
    (by rw [hB]; norm_num) (by rw [hB]; norm_num)
  have ht : Tendsto (fun ε : ℝ => ε * p.eval ε) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => ε * p.eval ε) (𝓝 0) (𝓝 (0 * p.eval 0)) :=
      (continuous_id.mul (Polynomial.continuous p)).tendsto (0 : ℝ)
    rw [zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * p.eval ε < 1 / 2 ∧ ε < δ ∧ ε < 1 ∧ 0 < ε := by
    refine (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and ?_
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < δ :=
      nhdsWithin_le_nhds (gt_mem_nhds hδ)
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 :=
      nhdsWithin_le_nhds (gt_mem_nhds one_pos)
    exact h1.and (h2.and self_mem_nhdsWithin)
  obtain ⟨ε, hε1, hε2, hε3, hε4⟩ := hev.exists
  have hb := hp ε hε4 hε2.le
  have h0 : (0 : ℝ) ∈ OMA.S_mo_322192.blowup {0} ε := by
    show Metric.infDist (0 : ℝ) {0} ≤ ε
    rw [Metric.infDist_singleton, dist_self]; exact hε4.le
  have h1 : (1 : ℝ) ∉ OMA.S_mo_322192.blowup {0} ε := by
    show ¬ Metric.infDist (1 : ℝ) {0} ≤ ε
    rw [Metric.infDist_singleton, Real.dist_eq]; norm_num; exact hε3
  rw [hreal _ h0 h1] at hb
  linarith
