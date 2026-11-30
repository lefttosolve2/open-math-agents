import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4

/-!
Separate the reflected archimedean completion from arithmetic sign parity.
Dokchitser–Dokchitser, Root numbers and parity of ranks of elliptic curves
(arXiv:0906.1815, Theorem 1.2), gives arithmetic parity assuming finite 2- and 3-primary Sha over
the two-division field. Identifying the functional-equation sign with their
geometric root number is part of the sign comparison, not a formal consequence
of meromorphic continuation alone.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1

open Filter WeierstrassCurve
open scoped Topology

/-- A reflected, conductor-normalized completion as a punctured germ. The real
parameter absorbs both the conductor and the powers of the archimedean 2π factor. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (L : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L →
    ∃ (c : ℝ) (ε : ℂ),
      let F := fun s : ℂ => Complex.exp ((c : ℂ) * s) * Complex.Gamma s ^ Module.finrank ℚ K * L s
      F =ᶠ[𝓝[≠] (1 : ℂ)] fun s => ε * F (2 - s)

/-- Comparison of the analytic sign with arithmetic parity under the
primary-finiteness hypotheses of the root-number theorem. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (L : ℂ → ℂ) (c : ℝ) (ε : ℂ) (m : ℤ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = (m : WithTop ℤ) →
    let F := fun s : ℂ => Complex.exp ((c : ℂ) * s) * Complex.Gamma s ^ Module.finrank ℚ K * L s
    let M := E.twoTorsionPolynomial.toPoly.SplittingField
    letI : NumberField M := NumberField.of_module_finite K M
    (F =ᶠ[𝓝[≠] (1 : ℂ)] (fun s => ε * F (2 - s))) →
    (∀ p : ℕ, p = 2 ∨ p = 3 →
      Finite {x : (E.baseChange M).toAffine.tateShafarevich // ∃ n : ℕ, (p ^ n : ℕ) • x = 0}) →
    ε = (-1 : ℂ) ^ (Module.finrank ℤ E.Point : ℤ)

/-- Finiteness of just the two relevant primary components over the division field. -/
def H3 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic],
    let M := E.twoTorsionPolynomial.toPoly.SplittingField
    letI : NumberField M := NumberField.of_module_finite K M
    ∀ p : ℕ, p = 2 ∨ p = 3 →
      Finite {x : (E.baseChange M).toAffine.tateShafarevich // ∃ n : ℕ, (p ^ n : ℕ) • x = 0}

/-- Recover the sign of the leading Laurent term, including a pole, without
assigning a value to the completed function at the center. -/
lemma sign_at_order {L U : ℂ → ℂ} {m : ℤ} {ε : ℂ}
    (hL : MeromorphicAt L 1) (hm : meromorphicOrderAt L 1 = m)
    (hU : ContinuousAt U 1) (hU1 : U 1 ≠ 0)
    (hFE : U * L =ᶠ[𝓝[≠] (1 : ℂ)] fun s => ε * (U * L) (2 - s)) :
    ε = (-1 : ℂ) ^ m := by
  obtain ⟨g, hg, hg1, hLg⟩ := (meromorphicOrderAt_eq_int_iff hL).mp hm
  let G (s : ℂ) := U s * g s
  let R (s : ℂ) := 2 - s
  have hG : ContinuousAt G 1 := hU.mul hg.continuousAt
  have hG1 : G 1 ≠ 0 := mul_ne_zero hU1 hg1
  have hR : Continuous R := continuous_const.sub continuous_id
  have hR1 : R 1 = 1 := by norm_num [R]
  have htR : Tendsto R (𝓝[≠] (1 : ℂ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (hR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by rw [hR1])
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change s ≠ (1 : ℂ) at hs
      change R s ≠ 1
      intro he
      apply hs
      calc s = 2 - R s := by simp [R]
           _ = 1 := by rw [he]; norm_num
  have hfac : (U * L) =ᶠ[𝓝[≠] (1 : ℂ)] fun s => (s - 1) ^ m * G s := by
    filter_upwards [hLg] with s hs
    simp only [Pi.mul_apply, hs, smul_eq_mul, G, mul_left_comm]
  have he : G =ᶠ[𝓝[≠] (1 : ℂ)] fun s => ε * (-1 : ℂ)^m * G (R s) := by
    filter_upwards [hFE, hfac, htR.eventually hfac, self_mem_nhdsWithin] with s h hs hRs hne
    change (U * L) s = ε * (U * L) (R s) at h
    change s ≠ (1 : ℂ) at hne
    rw [hs, hRs, show R s - 1 = (-1 : ℂ) * (s - 1) by dsimp [R]; ring, mul_zpow] at h
    apply mul_left_cancel₀ (zpow_ne_zero m (sub_ne_zero.mpr hne))
    convert h using 1
    ring
  have ht : Tendsto G (𝓝[≠] (1 : ℂ)) (𝓝 (G 1)) := hG.tendsto.mono_left nhdsWithin_le_nhds
  have ht' := (ht.comp htR).const_mul (ε * (-1 : ℂ)^m)
  have hcenter := tendsto_nhds_unique ht (ht'.congr' he.symm)
  have hcancel : (1 : ℂ) = ε * (-1 : ℂ)^m :=
    mul_right_cancel₀ hG1 (by simpa only [one_mul] using hcenter)
  have hsq : (-1 : ℂ)^m * (-1 : ℂ)^m = 1 := by rw [← mul_zpow]; simp
  calc
    ε = (ε * (-1 : ℂ)^m) * (-1 : ℂ)^m := by rw [mul_assoc, hsq, mul_one]
    _ = (-1 : ℂ)^m := by rw [← hcancel, one_mul]

lemma mod_two_eq {m n : ℤ} (h : (-1 : ℂ)^m = (-1 : ℂ)^n) : m % 2 = n % 2 := by
  rw [neg_one_zpow_eq_ite, neg_one_zpow_eq_ite] at h
  by_cases hm : Odd m <;> by_cases hn : Odd n
  · rw [Int.odd_iff.mp hm, Int.odd_iff.mp hn]
  · norm_num [← Int.not_odd_iff_even, hm, hn] at h
  · norm_num [← Int.not_odd_iff_even, hm, hn] at h
  · rw [Int.not_odd_iff.mp hm, Int.not_odd_iff.mp hn]

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4.H2 := by
  intro hFE hsign hFin K _ _ _ E _ L hL m hm
  obtain ⟨c, ε, h⟩ := hFE K E L hL
  have harith := hsign K E L c ε m hL hm h (hFin K E)
  let U (s : ℂ) := Complex.exp ((c : ℂ) * s) * Complex.Gamma s ^ Module.finrank ℚ K
  have hexp : Continuous (fun s : ℂ => Complex.exp ((c : ℂ) * s)) :=
    Complex.continuous_exp.comp (continuous_const.mul continuous_id)
  have hU : ContinuousAt U (1 : ℂ) :=
    hexp.continuousAt.mul (Complex.continuousAt_Gamma_one.pow _)
  have hU1 : U 1 ≠ 0 := by
    simp only [U, Complex.Gamma_one, one_pow, mul_one]
    exact Complex.exp_ne_zero _
  exact mod_two_eq ((sign_at_order (hL.1 1) hm hU hU1 h).symm.trans harith)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H2_R1
