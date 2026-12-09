import OMAReductions.R_wp_grand_riemann_hypothesis_R1

/-! Reduce the higher-rank zero-free half-plane to the existence of reciprocal Dirichlet
coefficients and a summatory cancellation estimate for those coefficients. The Mellin
integral below continues their Dirichlet series into the region of cancellation. -/
-- Credit: @kumagi

open NumberField IsDedekindDomain OMA.S_wp_grand_riemann_hypothesis
namespace OMA.R_wp_grand_riemann_hypothesis_R1_H2_R1
open Finset Filter MeasureTheory Topology Complex Asymptotics

private lemma inverse_interpolant (a : ℕ → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (habs : (fun n ↦ ∑ k ∈ Icc 1 n, ‖a k‖) =O[atTop] fun n ↦ (n : ℝ) ^ r)
    (hcan : ∀ b : ℝ, 1 / 2 < b →
      (fun n ↦ ∑ k ∈ Icc 1 n, a k) =O[atTop] fun n ↦ (n : ℝ) ^ b) :
    ∃ M : ℂ → ℂ, DifferentiableOn ℂ M {z | 1 / 2 < z.re} ∧
      ∀ z : ℂ, r < z.re → M z = LSeries a z := by
  let A (x : ℝ) := ∑ k ∈ Icc 1 ⌊x⌋₊, a k
  have hsmall (x : ℝ) (hx : x < 1) : A x = 0 := by
    simp [A, Nat.floor_eq_zero.mpr hx]
  have hloc : LocallyIntegrableOn A (Set.Ici 0) := by
    simpa [A] using locallyIntegrableOn_mul_sum_Icc (m := 1) a (a := (0:ℝ))
      le_rfl (locallyIntegrableOn_const (1 : ℂ))
  refine ⟨fun z ↦ z * mellin A (-z), ?_, ?_⟩
  · intro z hz
    change 1 / 2 < z.re at hz
    obtain ⟨b, hb, hbz⟩ := exists_between hz
    have hb0 : 0 ≤ b := by linarith
    have htop : A =O[atTop] fun x : ℝ ↦ x ^ b :=
      ((hcan b hb).comp_tendsto tendsto_nat_floor_atTop).trans
        (isEquivalent_nat_floor.isBigO.rpow hb0 (eventually_ge_atTop 0))
    have hbot : A =ᶠ[𝓝[>] 0] (0 : ℝ → ℂ) :=
      ((eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds).mono (fun x hx ↦ hsmall x hx)
    have hd : DifferentiableAt ℂ (mellin A) (-z) :=
      mellin_differentiableAt_of_isBigO_rpow (a := -b) (b := (-z).re - 1)
        (hloc.mono_set Set.Ioi_subset_Ici_self) (by simpa using htop)
        (by simpa using hbz) (hbot.isBigO.trans (Asymptotics.isBigO_zero _ _)) (by linarith)
    exact (differentiableAt_id.mul (hd.comp z differentiableAt_id.neg)).differentiableWithinAt
  · intro z hz
    rw [LSeries_eq_mul_integral' a hr hz habs]
    simp only [mellin, smul_eq_mul, neg_add_rev, sub_eq_add_neg, add_comm (-1 : ℂ) (-z)]
    rw [← integral_Ici_eq_integral_Ioi (x := (1 : ℝ))]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Set.Ici (1:ℝ) ⊆ Set.Ioi 0 from fun x hx ↦ lt_of_lt_of_le (show (0:ℝ) < 1 by norm_num) (show 1 ≤ x from hx))
      (fun x hx ↦ by rw [hsmall x (lt_of_not_ge hx.2), mul_zero])]
    apply congrArg (fun q : ℂ ↦ z * q)
    apply setIntegral_congr_fun measurableSet_Ici
    intro x _
    simp [A, mul_comm]

private lemma halfplane_punctured (b : ℝ) (E : Finset ℂ) :
    IsPreconnected ({z : ℂ | b < z.re} ∩ (↑E : Set ℂ)ᶜ) := by
  let p (w : ℂ) : ℂ := ⟨b + Real.exp w.re, w.im⟩
  have hp : Continuous p := by
    have he (w : ℂ) : p w = ((b + Real.exp w.re : ℝ) : ℂ) + (w.im : ℂ) * I :=
      (Complex.re_add_im (p w)).symm
    simp_rw [funext he]
    fun_prop
  have hinj : Function.Injective p := by
    intro w v he
    have hre := congrArg Complex.re he
    have him := congrArg Complex.im he
    exact Complex.ext (Real.exp_injective (add_left_cancel (show b + Real.exp w.re =
      b + Real.exp v.re from hre))) him
  have hfinite := E.finite_toSet.preimage hinj.injOn
  have hc := (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
    hfinite.countable).isPreconnected
  have hi : p '' (p ⁻¹' (↑E : Set ℂ))ᶜ = {z : ℂ | b < z.re} ∩ (↑E : Set ℂ)ᶜ := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨lt_add_of_pos_right _ (Real.exp_pos _), hw⟩
    · intro hz
      have hpos : 0 < z.re - b := sub_pos.mpr hz.1
      let w : ℂ := ⟨Real.log (z.re - b), z.im⟩
      have he : p w = z := by
        apply Complex.ext
        · change b + Real.exp (Real.log (z.re - b)) = z.re
          rw [Real.exp_log hpos]
          ring
        · rfl
      exact ⟨w, fun hx ↦ hz.2 (he ▸ hx : z ∈ E), he⟩
  rw [← hi]
  exact hc.image _ hp.continuousOn

private lemma inverse_excludes_zero {F M : ℂ → ℂ} {E : Finset ℂ} {r : ℝ} (hr : 1 ≤ r)
    (hF : DifferentiableOn ℂ F (↑E)ᶜ) (hM : DifferentiableOn ℂ M {z | 1 / 2 < z.re})
    (hinv : ∀ z : ℂ, r < z.re → F z * M z = 1) {s : ℂ}
    (hE : s ∉ E) (hs : 1 / 2 < s.re) : F s ≠ 0 := by
  let U := {z : ℂ | 1 / 2 < z.re} ∩ (↑E : Set ℂ)ᶜ
  have ho : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    E.finite_toSet.isClosed.isOpen_compl
  have hprod : AnalyticOnNhd ℂ (fun z ↦ F z * M z) U :=
    ((hF.mono Set.inter_subset_right).mul (hM.mono Set.inter_subset_left)).analyticOnNhd ho
  let T : ℝ := ∑ w ∈ E, |w.re|
  have hT : 0 ≤ T := sum_nonneg fun _ _ ↦ abs_nonneg _
  let u : ℂ := ((T + r + 1 : ℝ) : ℂ)
  have hu : u.re = T + r + 1 := rfl
  have hur : r < u.re := by linarith
  have huU : u ∈ U := by
    refine ⟨(by change 1/2 < u.re; linarith), ?_⟩
    intro h
    have ht : |u.re| ≤ T := single_le_sum (f := fun w : ℂ ↦ |w.re|)
      (fun _ _ ↦ abs_nonneg _) (show u ∈ E from h)
    linarith [le_abs_self u.re]
  have hev : (fun z ↦ F z * M z) =ᶠ[𝓝 u] (fun _ ↦ 1) :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hur) hinv
  have one_at := hprod.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (halfplane_punctured _ E) huU hev (show s ∈ U from ⟨hs,hE⟩)
  intro h
  simp [h] at one_at

/-- A Dirichlet series for the reciprocal Euler product in some right half-plane. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 2 ≤ n →
    ∀ (φ : GLA K n → ℂ) (ω : (Adeles K)ˣ → ℂ), IsUnitaryCuspForm φ ω →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → ℕ → ℂ),
      (∀ v, v ∉ S → IsSphericalHeckeEigenformAt φ v (c v)) →
      (∀ v, v ∉ S → c v 0 = 1 ∧ ‖c v n‖ = 1) →
    ∃ (a : ℕ → ℂ) (r : ℝ), 1 ≤ r ∧
      ((fun n ↦ ∑ k ∈ Icc 1 n, ‖a k‖) =O[atTop] fun n ↦ (n : ℝ) ^ r) ∧
      ∀ z : ℂ, r < z.re → partialLFunction K n S c z * LSeries a z = 1

/-- Square-root cancellation with arbitrary positive exponent loss for the reciprocal coefficients. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 2 ≤ n →
    ∀ (φ : GLA K n → ℂ) (ω : (Adeles K)ˣ → ℂ), IsUnitaryCuspForm φ ω →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (c : HeightOneSpectrum (𝓞 K) → ℕ → ℂ),
      (∀ v, v ∉ S → IsSphericalHeckeEigenformAt φ v (c v)) →
      (∀ v, v ∉ S → c v 0 = 1 ∧ ‖c v n‖ = 1) →
    ∀ (a : ℕ → ℂ) (r : ℝ), 1 ≤ r →
      ((fun n ↦ ∑ k ∈ Icc 1 n, ‖a k‖) =O[atTop] fun n ↦ (n : ℝ) ^ r) →
      (∀ z : ℂ, r < z.re → partialLFunction K n S c z * LSeries a z = 1) →
      ∀ b : ℝ, 1 / 2 < b → (fun n ↦ ∑ k ∈ Icc 1 n, a k) =O[atTop] fun n ↦ (n : ℝ) ^ b

theorem main : H1 → H2 → OMA.R_wp_grand_riemann_hypothesis_R1.H2 := by
  intro h1 h2 K _ _ n hn φ ω hc S c he hnorm F E hF hagree s hsE hs hzero _
  obtain ⟨a, r, hr, habs, hinv⟩ := h1 K n hn φ ω hc S c he hnorm
  have hcan := h2 K n hn φ ω hc S c he hnorm a r hr habs hinv
  obtain ⟨M, hM, hML⟩ := inverse_interpolant a (by linarith : 0 ≤ r) habs hcan
  apply inverse_excludes_zero hr hF hM _ hsE hs hzero
  intro z hz
  rw [hagree z (hr.trans_lt hz), hML z hz]
  exact hinv z hz

end OMA.R_wp_grand_riemann_hypothesis_R1_H2_R1
