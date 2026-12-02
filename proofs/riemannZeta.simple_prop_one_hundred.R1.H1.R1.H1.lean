import OMAReductions.R_riemannZeta_simple_prop_one_hundred_R1_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `riemannZeta.simple_prop_one_hundred.R1.H1.R1.H1`

We prove both classical symmetries of `riemannZeta`:
1. **Critical-strip confinement and functional reflection**: for any zero `s ≠ 1` avoiding
   `-2 * (n + 1)`:
   - `s.re < 1` follows directly from `riemannZeta_ne_zero_of_one_le_re`.
   - `s ≠ 0` since `riemannZeta 0 = -1 / 2 ≠ 0`.
   - `Complex.Gammaℝ s ≠ 0` via `Complex.Gammaℝ_eq_zero_iff`.
   - Thus `completedRiemannZeta s = 0`, whence `completedRiemannZeta (1 - s) = 0` by
     `completedRiemannZeta_one_sub`, and hence `riemannZeta (1 - s) = 0` (`riemannZeta_def_of_ne_zero`).
   - Applying `riemannZeta_ne_zero_of_one_le_re` to `1 - s` forces `(1 - s).re < 1`, i.e. `0 < s.re`.
2. **Conjugate symmetry on `{1}ᶜ`**: `riemannZeta` and `conj ∘ riemannZeta ∘ conj` are both
   analytic on the preconnected open domain `{1}ᶜ` and agree on `{z | 1 < z.re}` term-by-term via
   `zeta_eq_tsum_one_div_nat_add_one_cpow`.
-/

theorem OMA.solution : OMA.R_riemannZeta_simple_prop_one_hundred_R1_H1_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro s hs0 htriv hs1
    have hs_lt : s.re < 1 := by
      by_contra hge
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hs0
    have hs_ne0 : s ≠ 0 := by
      intro h0
      rw [h0, riemannZeta_zero] at hs0
      norm_num at hs0
    have hgamma_ne0 : Complex.Gammaℝ s ≠ 0 := by
      intro hg0
      obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hg0
      cases n with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, neg_zero] at hn
        exact hs_ne0 hn
      | succ k =>
        apply htriv
        refine ⟨k, ?_⟩
        rw [hn]
        push_cast
        ring
    have hcomp : completedRiemannZeta s = 0 := by
      rw [riemannZeta_def_of_ne_zero hs_ne0] at hs0
      exact (div_eq_zero_iff.mp hs0).resolve_right hgamma_ne0
    have hcomp_ref : completedRiemannZeta (1 - s) = 0 := by
      rw [completedRiemannZeta_one_sub]
      exact hcomp
    have h1s_ne0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
    have h1s_zero : riemannZeta (1 - s) = 0 := by
      rw [riemannZeta_def_of_ne_zero h1s_ne0, hcomp_ref, zero_div]
    have hs_pos : 0 < s.re := by
      by_contra hle
      have h1s_ge : 1 ≤ (1 - s).re := by
        simp only [Complex.sub_re, Complex.one_re]
        linarith
      exact riemannZeta_ne_zero_of_one_le_re h1s_ge h1s_zero
    exact ⟨hs_pos, hs_lt, h1s_zero⟩
  · intro s hs1
    have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
      rw [Complex.rank_real_complex]
      exact Cardinal.one_lt_two
    have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank hrank (1 : ℂ)).isPreconnected
    have h2mem : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
      rw [Set.mem_compl_iff, Set.mem_singleton_iff]
      norm_num
    have hf : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) := by
      refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_compl_singleton
      exact (differentiableAt_riemannZeta hz).differentiableWithinAt
    have hg : AnalyticOnNhd ℂ ((starRingEnd ℂ) ∘ riemannZeta ∘ (starRingEnd ℂ)) ({1}ᶜ : Set ℂ) := by
      refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_compl_singleton
      refine (differentiableAt_conj_conj_iff.mpr ?_).differentiableWithinAt
      refine differentiableAt_riemannZeta ?_
      intro h1
      have h1' : z = 1 := by simpa using congrArg (starRingEnd ℂ) h1
      exact hz h1'
    have hev : riemannZeta =ᶠ[nhds (2 : ℂ)]
        ((starRingEnd ℂ) ∘ riemannZeta ∘ (starRingEnd ℂ)) := by
      have hU : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (by norm_num : (1 : ℝ) < (2 : ℂ).re)
      filter_upwards [hU] with z hz
      have hz' : 1 < (starRingEnd ℂ z).re := by
        rw [Complex.conj_re]
        exact hz
      simp only [Function.comp_apply]
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz,
        zeta_eq_tsum_one_div_nat_add_one_cpow hz', Complex.conj_tsum]
      refine tsum_congr fun n => ?_
      rw [map_div₀, map_one]
      have hcast : (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) := by push_cast; rfl
      rw [hcast]
      have harg : ((n + 1 : ℕ) : ℂ).arg ≠ Real.pi := by
        rw [Complex.natCast_arg]
        exact Real.pi_ne_zero.symm
      have hcp := Complex.conj_cpow ((n + 1 : ℕ) : ℂ) z harg
      rw [map_natCast] at hcp
      rw [hcp]
    have hEq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hf hg hpc h2mem hev hs1
    simp only [Function.comp_apply] at hEq
    have hstar := congrArg (starRingEnd ℂ) hEq
    rw [starRingEnd_self_apply] at hstar
    exact hstar.symm
