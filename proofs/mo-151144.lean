import OMAStatements.S_mo_151144
import Mathlib

/-!
The Sobolev term is positive because |f|^q is continuous, nonnegative, compactly supported and
nonzero somewhere. Energy and Sobolev term are translation invariant (Lebesgue measure is).
For the Hardy term, if supp f lies in the ball of radius r and |a| is large, then on the support
of f(. + a) one has |x| >= |a| - r, so the Hardy term is at most (int f^2) / (|a| - r)^2.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_151144.main := by
  intro d hd f hf hc hne
  have hcont : Continuous f := hf.continuous
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hq : 0 < (2 * d : ℝ) / (d - 2) := div_pos (by linarith) (by linarith)
  refine ⟨?_, ?_⟩
  · unfold OMA.S_mo_151144.sob
    apply Real.rpow_pos_of_pos
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hne
    have hgc : Continuous (fun x => |f x| ^ ((2 * d : ℝ) / (d - 2))) :=
      hcont.abs.rpow_const (fun _ => Or.inr hq.le)
    have hgs : HasCompactSupport (fun x => |f x| ^ ((2 * d : ℝ) / (d - 2))) :=
      hc.comp_left (g := fun y : ℝ => |y| ^ ((2 * d : ℝ) / (d - 2))) (by simp [Real.zero_rpow hq.ne'])
    exact integral_pos_of_integrable_nonneg_nonzero (x := x₀) hgc
      (hgc.integrable_of_hasCompactSupport hgs) (fun x => Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_pos_of_pos (abs_pos.2 hx₀) _).ne'
  · intro ε hε
    obtain ⟨r0, hr0⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hc.isCompact.isBounded
    have hsupp : ∀ x, f x ≠ 0 → ‖x‖ ≤ max r0 0 := fun x hx => by
      have h := hr0 (subset_tsupport f hx)
      rw [mem_closedBall_zero_iff] at h
      exact h.trans (le_max_left _ _)
    have hr : 0 ≤ max r0 0 := le_max_right _ _
    have hI : 0 ≤ ∫ x, f x ^ 2 := integral_nonneg fun x => sq_nonneg _
    have hIε : 0 ≤ (∫ x, f x ^ 2) / ε := div_nonneg hI hε.le
    have hc2 : HasCompactSupport (fun x => f x ^ 2) := hc.comp_left (g := fun y : ℝ => y ^ 2) (by simp)
    have hint : Integrable (fun x => f x ^ 2) :=
      (hcont.pow 2).integrable_of_hasCompactSupport hc2
    refine ⟨max r0 0 + 1 + (∫ x, f x ^ 2) / ε, fun a ha => ⟨?_, ?_, ?_⟩⟩
    · unfold OMA.S_mo_151144.energy
      simp only [fderiv_comp_add_right]
      exact integral_add_right_eq_self (fun x => ‖fderiv ℝ f x‖ ^ 2) a
    · unfold OMA.S_mo_151144.sob
      congr 1
      exact integral_add_right_eq_self (fun x => |f x| ^ ((2 * d : ℝ) / (d - 2))) a
    · unfold OMA.S_mo_151144.hardy
      obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ‖a‖ - max r0 0 := ⟨_, rfl⟩
      have hδ1 : 1 + (∫ x, f x ^ 2) / ε ≤ δ := by linarith
      have hδ : 0 < δ := by linarith
      have hpt : ∀ x, f (x + a) ^ 2 / ‖x‖ ^ 2 ≤ f (x + a) ^ 2 / δ ^ 2 := by
        intro x
        by_cases h : f (x + a) = 0
        · simp [h]
        · have h1 := hsupp _ h
          have h2 : ‖a‖ ≤ ‖x + a‖ + ‖x‖ := by
            have h3 := norm_sub_le (x + a) x
            have h4 : x + a - x = a := by abel
            rw [h4] at h3
            exact h3
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (pow_le_pow_left₀ hδ.le (by linarith) 2)
      have hshift : ∫ x, f (x + a) ^ 2 = ∫ x, f x ^ 2 :=
        integral_add_right_eq_self (fun x => f x ^ 2) a
      have hmono : ∫ x, f (x + a) ^ 2 / ‖x‖ ^ 2 ≤ ∫ x, f (x + a) ^ 2 / δ ^ 2 :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity)
          ((hint.comp_add_right a).div_const _) (Filter.Eventually.of_forall hpt)
      rw [integral_div, hshift] at hmono
      have hlt : (∫ x, f x ^ 2) / ε < δ ^ 2 := by nlinarith
      have hlt2 := (div_lt_iff₀ hε).1 hlt
      have hfin : (∫ x, f x ^ 2) / δ ^ 2 < ε := by
        rw [div_lt_iff₀ (by positivity)]
        linarith
      exact lt_of_le_of_lt hmono hfin
