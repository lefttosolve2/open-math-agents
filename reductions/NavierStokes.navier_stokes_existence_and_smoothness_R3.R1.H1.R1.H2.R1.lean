import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H1_R1
import Mathlib.Tactic

-- Reduction NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H1.R1.H2.R1 of step NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H1.R1.H2

/-!
# Spatial translation normalization (`u₀ 0 ≠ 0`), strict `L³` positivity, and critical `L³` split for 3D Leray–Kato theory

The target step `OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H1_R1.H2` asks for
the Leray–Kato local well-posedness and blow-up alternative on `ℝ³` at viscosity `1` for every
nonzero Schwartz-decay divergence-free initial velocity `u₀`.

Inside this reduction we prove unconditionally:
1. **Exact spatial translation invariance** (`translate_decay`, `translate_global_solution`,
   `translate_blowup_solution`): shifting `x ↦ x + a` preserves `InitialVelocityConditionDecay`,
   `NavierStokesExistenceAndSmoothnessRn 1`, and finite-time blow-up solutions on `[0, T)` with
   identical `H^m` (`eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume`) and sup-norm bounds. Setting
   `a = x₀` normalizes `∃ x₀, u₀ x₀ ≠ 0` to `u₀ 0 ≠ 0` without loss of generality.
2. **Strict positivity of the critical `L³` norm** (`eLpNorm_three_pos_of_ne_zero`): every
   continuous `u₀ : ℝ³ → ℝ³` with `u₀ 0 ≠ 0` satisfies `0 < eLpNorm u₀ 3 volume` via a positive
   ball lower bound around `0`.

This reduces the target cleanly to initial data normalized at the origin (`u₀ 0 ≠ 0`) with
`0 < eLpNorm u₀ 3 volume`, split by the scale-invariant critical `L³` norm:
- `H1`: Small critical `L³` norm (`eLpNorm u₀ 3 volume ≤ 1`).
- `H2`: Large critical `L³` norm (`1 < eLpNorm u₀ 3 volume`).
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H1_R1_H2_R1

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian ENNReal

/-- Leray–Kato local well-posedness and blow-up alternative for origin-nonzero initial data with
small critical `L³` norm (`0 < ‖u₀‖_{L³} ≤ 1`). -/
def H1 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ → u₀ 0 ≠ 0 →
    0 < eLpNorm u₀ 3 volume → eLpNorm u₀ 3 volume ≤ 1 →
    (∃ v p, NavierStokesExistenceAndSmoothnessRn 1 u₀ 0 v p) ∨
    ∃ T > (0 : ℝ), ∃ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        ∀ m k : ℕ, ∃ C : ℕ, ∀ t ∈ Icc 0 (T * ((k : ℝ) + 1) / ((k : ℝ) + 2)),
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ (C : ℝ≥0∞)) ∧
      ∀ k : ℕ, ∃ x, ∃ t ∈ Ico 0 T, (k : ℝ) < ‖v x t‖

/-- Leray–Kato local well-posedness and blow-up alternative for origin-nonzero initial data with
large critical `L³` norm (`1 < ‖u₀‖_{L³}`). -/
def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ → u₀ 0 ≠ 0 →
    1 < eLpNorm u₀ 3 volume →
    (∃ v p, NavierStokesExistenceAndSmoothnessRn 1 u₀ 0 v p) ∨
    ∃ T > (0 : ℝ), ∃ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        ∀ m k : ℕ, ∃ C : ℕ, ∀ t ∈ Icc 0 (T * ((k : ℝ) + 1) / ((k : ℝ) + 2)),
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ (C : ℝ≥0∞)) ∧
      ∀ k : ℕ, ∃ x, ∃ t ∈ Ico 0 T, (k : ℝ) < ‖v x t‖

section Proof

private lemma iteratedFDeriv_comp_add_right' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : ℕ) (f : ℝ³ → F) (a x : ℝ³) :
    iteratedFDeriv ℝ m (fun y => f (y + a)) x = iteratedFDeriv ℝ m f (x + a) := by
  simpa using (iteratedFDeriv_comp_add_right m a (f := f) x)

private lemma fderiv_comp_add_right' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ³ → F) (a x : ℝ³) :
    fderiv ℝ (fun y => f (y + a)) x = fderiv ℝ f (x + a) := by
  exact fderiv_comp_add_right a

private lemma divergence_comp_add_right (f : ℝ³ → ℝ³) (a x : ℝ³) :
    ∇⬝ (fun y => f (y + a)) x = ∇⬝ f (x + a) := by
  unfold divergence
  rw [fderiv_comp_add_right']

private lemma gradient_comp_add_right (f : ℝ³ → ℝ) (a x : ℝ³) :
    gradient (fun y => f (y + a)) x = gradient f (x + a) := by
  unfold gradient
  rw [fderiv_comp_add_right']

private lemma laplacian_comp_add_right (f : ℝ³ → ℝ³) (a x : ℝ³) :
    Δ (fun y => f (y + a)) x = Δ f (x + a) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_comp_add_right']

private lemma translate_decay {u₀ : ℝ³ → ℝ³} (hu₀ : InitialVelocityConditionDecay u₀) (a : ℝ³) :
    InitialVelocityConditionDecay (fun x => u₀ (x + a)) where
  div_free x := by
    rw [divergence_comp_add_right]
    exact hu₀.div_free (x + a)
  smooth := hu₀.smooth.comp (contDiff_id.add contDiff_const)
  decay α K := by
    obtain ⟨C, hC⟩ := hu₀.decay α K
    let M : ℝ := 1 + ‖a‖
    have hM1 : 1 ≤ M := by dsimp only [M]; linarith [norm_nonneg a]
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    refine ⟨max C 0 * M ^ |K|, fun x => ?_⟩
    rw [iteratedFDeriv_comp_add_right']
    have h1 : 1 + ‖x + a‖ ≤ M * (1 + ‖x‖) := by
      have htri : ‖x + a‖ ≤ ‖x‖ + ‖a‖ := norm_add_le x a
      have hx : 0 ≤ ‖x‖ := norm_nonneg x
      have ha : 0 ≤ ‖a‖ := norm_nonneg a
      dsimp only [M]
      nlinarith
    have h2 : 1 + ‖x‖ ≤ M * (1 + ‖x + a‖) := by
      have htri : ‖x‖ ≤ ‖x + a‖ + ‖a‖ := by
        have := norm_sub_le (x + a) a
        simpa [add_sub_cancel_right] using this
      have hxa : 0 ≤ ‖x + a‖ := norm_nonneg (x + a)
      have ha : 0 ≤ ‖a‖ := norm_nonneg a
      dsimp only [M]
      nlinarith
    have hbase1 : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
    have hbase2 : 0 < 1 + ‖x + a‖ := by linarith [norm_nonneg (x + a)]
    have hpow_ratio : (1 + ‖x + a‖) ^ (-K) ≤ M ^ |K| * (1 + ‖x‖) ^ (-K) := by
      by_cases hK : 0 ≤ K
      · have hKneg : -K ≤ 0 := by linarith
        have hstep : (1 + ‖x‖) ^ (-K) ≥ (M * (1 + ‖x + a‖)) ^ (-K) :=
          Real.rpow_le_rpow_of_nonpos hbase1 h2 hKneg
        rw [Real.mul_rpow hMpos.le hbase2.le] at hstep
        have hMK : M ^ (-K) * M ^ K = 1 := by
          rw [← Real.rpow_add hMpos, neg_add_cancel, Real.rpow_zero]
        have hMK_pos : 0 < M ^ K := Real.rpow_pos_of_pos hMpos K
        have hmul := mul_le_mul_of_nonneg_left hstep hMK_pos.le
        rw [abs_of_nonneg hK]
        calc (1 + ‖x + a‖) ^ (-K)
            = (M ^ K * M ^ (-K)) * (1 + ‖x + a‖) ^ (-K) := by
              rw [mul_comm (M ^ K), hMK, one_mul]
          _ = M ^ K * (M ^ (-K) * (1 + ‖x + a‖) ^ (-K)) := by ring
          _ ≤ M ^ K * (1 + ‖x‖) ^ (-K) := hmul
      · have hKneg : 0 ≤ -K := by linarith
        rw [abs_of_neg (lt_of_not_ge hK)]
        calc (1 + ‖x + a‖) ^ (-K)
            ≤ (M * (1 + ‖x‖)) ^ (-K) := Real.rpow_le_rpow hbase2.le h1 hKneg
          _ = M ^ (-K) * (1 + ‖x‖) ^ (-K) := Real.mul_rpow hMpos.le hbase1.le
    have hCx : ‖iteratedFDeriv ℝ α u₀ (x + a)‖ ≤ max C 0 * (1 + ‖x + a‖) ^ (-K) := by
      have h1' : C / (1 + ‖x + a‖) ^ K = C * (1 + ‖x + a‖) ^ (-K) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hbase2.le]
      have h2' := hC (x + a)
      rw [h1'] at h2'
      exact h2'.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
        (Real.rpow_nonneg hbase2.le _))
    have hgoal : max C 0 * M ^ |K| / (1 + ‖x‖) ^ K = max C 0 * M ^ |K| * (1 + ‖x‖) ^ (-K) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hbase1.le]
    rw [hgoal]
    calc ‖iteratedFDeriv ℝ α u₀ (x + a)‖
        ≤ max C 0 * (1 + ‖x + a‖) ^ (-K) := hCx
      _ ≤ max C 0 * (M ^ |K| * (1 + ‖x‖) ^ (-K)) :=
          mul_le_mul_of_nonneg_left hpow_ratio (le_max_right C 0)
      _ = max C 0 * M ^ |K| * (1 + ‖x‖) ^ (-K) := by ring

private lemma translate_global_solution {u₀ : ℝ³ → ℝ³} {a : ℝ³}
    {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    (h : NavierStokesExistenceAndSmoothnessRn 1 (fun x => u₀ (x + a)) 0 v p) :
    NavierStokesExistenceAndSmoothnessRn 1 u₀ 0 (fun x t => v (x + (-a)) t)
      (fun x t => p (x + (-a)) t) where
  navier_stokes x t ht := by
    have hns := h.navier_stokes (x + (-a)) t ht
    rw [fderiv_comp_add_right' (v · t), laplacian_comp_add_right (v · t),
      gradient_comp_add_right (p · t)]
    exact hns
  div_free x t ht := by
    rw [divergence_comp_add_right (v · t)]
    exact h.div_free (x + (-a)) t ht
  initial_condition x := by
    have hi := h.initial_condition (x + (-a))
    simpa [add_assoc] using hi
  velocity_smooth :=
    h.velocity_smooth.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
      (fun z hz => ⟨mem_univ _, hz.2⟩)
  pressure_smooth :=
    h.pressure_smooth.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
      (fun z hz => ⟨mem_univ _, hz.2⟩)
  integrable t ht := by
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun x : ℝ³ => ‖v (x + (-a)) t‖) := by
        have hslice : ContinuousOn (fun x : ℝ³ => (↿v) (x + (-a), t)) univ :=
          h.velocity_smooth.continuousOn.comp
            ((continuous_id.add continuous_const).prodMk continuous_const).continuousOn
            (fun x _ => ⟨mem_univ _, ht⟩)
        exact (continuousOn_univ.mp hslice).norm
      exact hcont.aestronglyMeasurable
    · have hnorm_eq : eLpNorm (fun x : ℝ³ => ‖v (x + (-a)) t‖) 2 volume =
          eLpNorm (fun x : ℝ³ => ‖v x t‖) 2 volume := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
          eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
        congr 1
        exact MeasureTheory.lintegral_add_right_eq_self
          (fun y : ℝ³ => ‖‖v y t‖‖ₑ ^ ENNReal.toReal 2) (-a)
      rw [hnorm_eq]
      exact (h.integrable t ht).2
  globally_bounded_energy := by
    obtain ⟨E, hE⟩ := h.globally_bounded_energy
    refine ⟨E, fun t ht => ?_⟩
    rw [MeasureTheory.integral_add_right_eq_self (fun y : ℝ³ => ‖v y t‖ ^ 2) (-a)]
    exact hE t ht

private lemma translate_blowup_solution {u₀ : ℝ³ → ℝ³} {a : ℝ³} {T : ℝ}
    {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    (hns : ∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x)
    (hdiv : ∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0)
    (hinit : ∀ x, v x 0 = u₀ (x + a))
    (hv_smooth : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hp_smooth : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T))
    (hsob : ∀ m k : ℕ, ∃ C : ℕ, ∀ t ∈ Icc 0 (T * ((k : ℝ) + 1) / ((k : ℝ) + 2)),
      eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ (C : ℝ≥0∞))
    (hblow : ∀ k : ℕ, ∃ x, ∃ t ∈ Ico 0 T, (k : ℝ) < ‖v x t‖) :
    let w : ℝ³ → ℝ → ℝ³ := fun x t => v (x + (-a)) t
    let q : ℝ³ → ℝ → ℝ := fun x t => p (x + (-a)) t
    ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (w x ·) (Ici 0) t + fderiv ℝ (w · t) x (w x t) =
        Δ (w · t) x - gradient (q · t) x) ∧
      (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (w · t) x = 0) ∧ (∀ x, w x 0 = u₀ x) ∧
      ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿q) (univ ×ˢ Ico 0 T) ∧
      ∀ m k : ℕ, ∃ C : ℕ, ∀ t ∈ Icc 0 (T * ((k : ℝ) + 1) / ((k : ℝ) + 2)),
        eLpNorm (iteratedFDeriv ℝ m (w · t)) 2 volume ≤ (C : ℝ≥0∞)) ∧
    ∀ k : ℕ, ∃ x, ∃ t ∈ Ico 0 T, (k : ℝ) < ‖w x t‖ := by
  intro w q
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x t ht
    dsimp only [w, q]
    rw [fderiv_comp_add_right' (v · t), laplacian_comp_add_right (v · t),
      gradient_comp_add_right (p · t)]
    exact hns (x + (-a)) t ht
  · intro x t ht
    dsimp only [w]
    rw [divergence_comp_add_right (v · t)]
    exact hdiv (x + (-a)) t ht
  · intro x
    dsimp only [w]
    simpa [add_assoc] using hinit (x + (-a))
  · exact hv_smooth.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
      (fun z hz => ⟨mem_univ _, hz.2⟩)
  · exact hp_smooth.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
      (fun z hz => ⟨mem_univ _, hz.2⟩)
  · intro m k
    obtain ⟨C, hC⟩ := hsob m k
    refine ⟨C, fun t ht => ?_⟩
    have heq : iteratedFDeriv ℝ m (w · t) = fun x => iteratedFDeriv ℝ m (v · t) (x + (-a)) := by
      funext x
      exact iteratedFDeriv_comp_add_right' m (v · t) (-a) x
    have hnorm_eq : eLpNorm (iteratedFDeriv ℝ m (w · t)) 2 volume =
        eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume := by
      rw [heq, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
        eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      congr 1
      exact MeasureTheory.lintegral_add_right_eq_self
        (fun y : ℝ³ => ‖iteratedFDeriv ℝ m (v · t) y‖ₑ ^ ENNReal.toReal 2) (-a)
    rw [hnorm_eq]
    exact hC t ht
  · intro k
    obtain ⟨x, t, ht, hlt⟩ := hblow k
    refine ⟨x + a, t, ht, ?_⟩
    dsimp only [w]
    simpa [add_assoc] using hlt

private lemma eLpNorm_three_pos_of_ne_zero {u₀ : ℝ³ → ℝ³} (hcont : Continuous u₀) (hne : u₀ 0 ≠ 0) :
    0 < eLpNorm u₀ 3 volume := by
  have hnorm_pos : 0 < ‖u₀ 0‖ := norm_pos_iff.mpr hne
  have hcont_norm : Continuous (fun x => ‖u₀ x‖) := hcont.norm
  have hnhds : {x : ℝ³ | ‖u₀ 0‖ / 2 < ‖u₀ x‖} ∈ nhds (0 : ℝ³) :=
    (isOpen_lt continuous_const hcont_norm).mem_nhds (show ‖u₀ 0‖ / 2 < ‖u₀ 0‖ by linarith)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  have hvol_pos : 0 < volume (Metric.ball (0 : ℝ³) r) := Metric.measure_ball_pos volume 0 hr_pos
  have hlint_pos : 0 < ∫⁻ x : ℝ³, ‖u₀ x‖ₑ ^ (3 : ℝ) ∂volume := by
    have hlow : (ENNReal.ofReal (‖u₀ 0‖ / 2)) ^ (3 : ℝ) * volume (Metric.ball (0 : ℝ³) r) ≤
        ∫⁻ x : ℝ³, ‖u₀ x‖ₑ ^ (3 : ℝ) ∂volume := by
      calc (ENNReal.ofReal (‖u₀ 0‖ / 2)) ^ (3 : ℝ) * volume (Metric.ball (0 : ℝ³) r)
          = ∫⁻ _x in Metric.ball (0 : ℝ³) r, (ENNReal.ofReal (‖u₀ 0‖ / 2)) ^ (3 : ℝ) ∂volume := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ x in Metric.ball (0 : ℝ³) r, ‖u₀ x‖ₑ ^ (3 : ℝ) ∂volume := by
            refine setLIntegral_mono' measurableSet_ball fun x hx => ?_
            have hlt : ‖u₀ 0‖ / 2 < ‖u₀ x‖ := hr_sub hx
            exact ENNReal.rpow_le_rpow (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hlt.le) (by norm_num)
        _ ≤ ∫⁻ x : ℝ³, ‖u₀ x‖ₑ ^ (3 : ℝ) ∂volume := setLIntegral_le_lintegral _ _
    have hc_pos : 0 < (ENNReal.ofReal (‖u₀ 0‖ / 2)) ^ (3 : ℝ) :=
      ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr (by linarith)) (by norm_num)
    exact lt_of_lt_of_le (ENNReal.mul_pos hc_pos.ne' hvol_pos.ne') hlow
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  exact ENNReal.rpow_pos_of_nonneg hlint_pos (by norm_num)

end Proof

theorem main : H1 → H2 →
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H1_R1.H2 := by
  intro h1 h2 u₀ hu₀ ⟨x₀, hx₀⟩
  let u₁ : ℝ³ → ℝ³ := fun x => u₀ (x + x₀)
  have hu₁_dec : InitialVelocityConditionDecay u₁ := translate_decay hu₀ x₀
  have hu₁_zero : u₁ 0 ≠ 0 := by simpa [u₁] using hx₀
  have hpos3 : 0 < eLpNorm u₁ 3 volume :=
    eLpNorm_three_pos_of_ne_zero hu₁_dec.smooth.continuous hu₁_zero
  have hres :
      (∃ v p, NavierStokesExistenceAndSmoothnessRn 1 u₁ 0 v p) ∨
      ∃ T > (0 : ℝ), ∃ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
        ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
            Δ (v · t) x - gradient (p · t) x) ∧
          (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₁ x) ∧
          ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
          ∀ m k : ℕ, ∃ C : ℕ, ∀ t ∈ Icc 0 (T * ((k : ℝ) + 1) / ((k : ℝ) + 2)),
            eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ (C : ℝ≥0∞)) ∧
        ∀ k : ℕ, ∃ x, ∃ t ∈ Ico 0 T, (k : ℝ) < ‖v x t‖ := by
    by_cases hle1 : eLpNorm u₁ 3 volume ≤ 1
    · exact h1 u₁ hu₁_dec hu₁_zero hpos3 hle1
    · exact h2 u₁ hu₁_dec hu₁_zero (lt_of_not_ge hle1)
  rcases hres with ⟨v, p, hglob⟩ | ⟨T, hT, v, p, ⟨hns, hdiv, hinit, hv_sm, hp_sm, hsob⟩, hblow⟩
  · exact Or.inl ⟨_, _, translate_global_solution hglob⟩
  · exact Or.inr ⟨T, hT, _, _, translate_blowup_solution hns hdiv hinit hv_sm hp_sm hsob hblow⟩

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H1_R1_H2_R1
