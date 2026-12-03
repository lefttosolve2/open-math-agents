import OMAStatements.S_mo_302846
import Mathlib

namespace OMA.P_mo_302846

open OMA.S_mo_302846 MeasureTheory Set
open scoped ENNReal

/-- The functional `u ↦ (∫ |u|)^2` respects a.e. equality and translations,
yet admits no local integral representation `∫⁻ f(u(x), u'(x)) dx`.

Proof of Part 3:
1. Testing `u = 0` forces `f(0, 0) = 0` (since `volume univ = ∞`).
2. Take a smooth bump `φ` supported in `[0, 1]` with `I = ∫ |φ| > 0`, and its shift
   `ψ(x) = φ(x - 2)` supported in `[2, 3]`.
3. On disjoint supports with `f(0, 0) = 0`, any local integral functional is additive:
   `∫⁻ f(φ + ψ, (φ + ψ)') = functional φ + functional ψ = 2 I²`,
   whereas `functional (φ + ψ) = (2 I)² = 4 I²`, contradiction! -/
theorem solution :
    (∀ (u v : ℝ → ℝ), u =ᵐ[volume] v → functional u = functional v) ∧
    (∀ (u : ℝ → ℝ) (z : ℝ), functional (fun x => u (x - z)) = functional u) ∧
    ¬ ∃ f : ℝ × ℝ → ℝ≥0∞, Measurable f ∧
      ∀ u : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) u → HasCompactSupport u →
        functional u = ∫⁻ x, f (u x, deriv u x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    unfold functional
    congr 1
    have habs : (fun x => |u x|) =ᵐ[volume] (fun x => |v x|) :=
      huv.mono fun x hx => congrArg abs hx
    rw [integral_congr_ae habs]
  · intro u z
    unfold functional
    congr 1
    rw [MeasureTheory.integral_sub_right_eq_self (fun x => |u x|) z]
  · rintro ⟨f, hf_meas, hrep⟩
    -- Step 1: Test `u = 0` to deduce `f (0, 0) = 0`.
    have hf00 : f (0, 0) = 0 := by
      have h0 := hrep (fun _ => 0) contDiff_const (HasCompactSupport.zero)
      have hfunc0 : functional (fun _ => 0) = 0 := by simp [functional]
      rw [hfunc0] at h0
      have hderiv0 : ∀ x : ℝ, deriv (fun _ : ℝ => (0 : ℝ)) x = 0 := fun x => deriv_const x 0
      simp_rw [hderiv0, lintegral_const] at h0
      have hvol : volume (Set.univ : Set ℝ) = ⊤ := Real.volume_univ
      rw [hvol] at h0
      by_contra hne
      have htop : f (0, 0) * ⊤ = ⊤ := ENNReal.mul_top hne
      rw [htop] at h0
      exact ENNReal.zero_ne_top h0
    -- Step 2: Construct a smooth compactly supported bump `φ` on `(0, 1)` with `∫ |φ| > 0`.
    let bump : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
    let φ : ℝ → ℝ := bump
    have hφ_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) φ := bump.contDiff
    have hφ_cs : HasCompactSupport φ := bump.hasCompactSupport
    have hφ_nonneg : ∀ x, 0 ≤ φ x := fun x => bump.nonneg
    have hφ_supp : ∀ x, x ∉ Ioo (0 : ℝ) 1 → φ x = 0 := by
      intro x hx
      apply bump.zero_of_le_dist
      rw [Real.dist_eq]
      by_contra hlt
      push_neg at hlt
      rw [abs_lt] at hlt
      exact hx ⟨by linarith, by linarith⟩
    have hφ_int_pos : 0 < ∫ x, |φ x| := by
      have hcont : Continuous (fun x => |φ x|) := bump.continuous.abs
      have hint : Integrable (fun x => |φ x|) := hcont.integrable_of_hasCompactSupport hφ_cs.abs
      have hpos_val : 0 < |φ (1 / 2)| := by
        rw [abs_of_nonneg (hφ_nonneg _)]
        have := bump.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 8))
        linarith
      exact (integral_pos_iff_support_of_nonneg (fun x => abs_nonneg _) hint).mpr (by
        have hopen : IsOpen (Function.support fun x => |φ x|) := hcont.isOpen_support
        have hne : (Function.support fun x => |φ x|).Nonempty := ⟨1 / 2, ne_of_gt hpos_val⟩
        exact hopen.measure_pos volume hne)
    -- Step 3: Shift `ψ x = φ (x - 2)` supported in `(2, 3)`.
    let ψ : ℝ → ℝ := fun x => φ (x - 2)
    have hψ_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ :=
      hφ_smooth.comp (contDiff_id.sub contDiff_const)
    have hψ_cs : HasCompactSupport ψ :=
      hφ_cs.comp_homeomorph (Homeomorph.subRight (2 : ℝ))
    have hψ_nonneg : ∀ x, 0 ≤ ψ x := fun x => hφ_nonneg (x - 2)
    have hψ_supp : ∀ x, x ∉ Ioo (2 : ℝ) 3 → ψ x = 0 := by
      intro x hx
      apply hφ_supp
      intro hmem
      exact hx ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    -- Step 4: Consider `u = φ + ψ`.
    let u : ℝ → ℝ := fun x => φ x + ψ x
    have hu_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) u := hφ_smooth.add hψ_smooth
    have hu_cs : HasCompactSupport u := hφ_cs.add hψ_cs
    -- Derivative vanishing outside supports.
    have hφ_deriv_zero : ∀ x, x ∉ Icc (0 : ℝ) 1 → deriv φ x = 0 := by
      intro x hx
      have hev : φ =ᶠ[nhds x] (fun _ => 0) := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
        exact hφ_supp y fun h => hy ⟨le_of_lt h.1, le_of_lt h.2⟩
      rw [hev.deriv_eq, deriv_const]
    have hψ_deriv_zero : ∀ x, x ∉ Icc (2 : ℝ) 3 → deriv ψ x = 0 := by
      intro x hx
      have hev : ψ =ᶠ[nhds x] (fun _ => 0) := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
        exact hψ_supp y fun h => hy ⟨le_of_lt h.1, le_of_lt h.2⟩
      rw [hev.deriv_eq, deriv_const]
    -- Pointwise additivity of `x ↦ f (u x, deriv u x)`.
    have hpt : ∀ x : ℝ, f (u x, deriv u x) = f (φ x, deriv φ x) + f (ψ x, deriv ψ x) := by
      intro x
      have hdu : deriv u x = deriv φ x + deriv ψ x :=
        deriv_add (hφ_smooth.differentiable (by simp) x) (hψ_smooth.differentiable (by simp) x)
      rw [hdu]
      by_cases h1 : x ∈ Icc (0 : ℝ) 1
      · have h2 : x ∉ Icc (2 : ℝ) 3 := fun h => by linarith [h1.2, h.1]
        have hψx : ψ x = 0 := hψ_supp x fun h => h2 ⟨le_of_lt h.1, le_of_lt h.2⟩
        have hdψx : deriv ψ x = 0 := hψ_deriv_zero x h2
        simp [u, hψx, hdψx, hf00]
      · have hφx : φ x = 0 := hφ_supp x fun h => h1 ⟨le_of_lt h.1, le_of_lt h.2⟩
        have hdφx : deriv φ x = 0 := hφ_deriv_zero x h1
        simp [u, hφx, hdφx, hf00]
    -- Measurability of `x ↦ f (φ x, deriv φ x)` and `x ↦ f (ψ x, deriv ψ x)`.
    have hmφ : Measurable (fun x => f (φ x, deriv φ x)) :=
      hf_meas.comp ((hφ_smooth.continuous.measurable).prodMk
        ((hφ_smooth.continuous_deriv (by simp)).measurable))
    have hmψ : Measurable (fun x => f (ψ x, deriv ψ x)) :=
      hf_meas.comp ((hψ_smooth.continuous.measurable).prodMk
        ((hψ_smooth.continuous_deriv (by simp)).measurable))
    -- Therefore `functional u = functional φ + functional ψ`.
    have hadd : functional u = functional φ + functional ψ := by
      rw [hrep u hu_smooth hu_cs, hrep φ hφ_smooth hφ_cs, hrep ψ hψ_smooth hψ_cs]
      simp_rw [hpt]
      exact lintegral_add_left hmφ _
    -- Compute `functional φ = I²`, `functional ψ = I²`, and `functional u = (2 * I)² = 4 * I²`.
    set I : ℝ := ∫ x, |φ x|
    have hψ_int : (∫ x, |ψ x|) = I :=
      MeasureTheory.integral_sub_right_eq_self (fun x => |φ x|) 2
    have hu_int : (∫ x, |u x|) = 2 * I := by
      have hφ_int : Integrable (fun x => |φ x|) :=
        bump.continuous.abs.integrable_of_hasCompactSupport hφ_cs.abs
      have hψ_int_f : Integrable (fun x => |ψ x|) :=
        (hψ_smooth.continuous.abs).integrable_of_hasCompactSupport hψ_cs.abs
      have habs_u : (fun x => |u x|) = fun x => |φ x| + |ψ x| := by
        ext x
        dsimp only [u]
        rw [abs_of_nonneg (add_nonneg (hφ_nonneg x) (hψ_nonneg x)),
          abs_of_nonneg (hφ_nonneg x), abs_of_nonneg (hψ_nonneg x)]
      rw [habs_u, integral_add hφ_int hψ_int_f, hψ_int]
      ring
    have hfunc_u : functional u = ENNReal.ofReal ((2 * I) ^ 2) := by
      unfold functional; rw [hu_int]
    have hfunc_φ : functional φ = ENNReal.ofReal (I ^ 2) := rfl
    have hfunc_ψ : functional ψ = ENNReal.ofReal (I ^ 2) := by
      unfold functional; rw [hψ_int]
    rw [hfunc_u, hfunc_φ, hfunc_ψ, ← ENNReal.ofReal_add (sq_nonneg I) (sq_nonneg I)] at hadd
    have heq_real : (2 * I) ^ 2 = I ^ 2 + I ^ 2 :=
      (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp hadd
    nlinarith [hφ_int_pos]

end OMA.P_mo_302846

theorem OMA.solution : type_of% @OMA.S_mo_302846.main :=
  OMA.P_mo_302846.solution
