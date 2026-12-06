import OMAStatements.S_mo_196114
import Mathlib

/-!
# Proof for MathOverflow 196114

Proves all five claims of `OMA.S_mo_196114.main`:
1. `g 0 = 0`.
2. `fderiv ℂ g 0 = 0`.
3. Every singular point of `{g = 0}` is `0`.
4. `h` maps `zariskiTangent 0` onto `ℂ`.
5. There is no local holomorphic section `f : ℂ → ℂ⁴` of `h` through `0` lying on `{g = 0}`:
   comparing the second and third derivatives at `0` along `ζ ↦ g (f ζ)` forces `(f₀)'(0) = 0`
   from order 2 and then `6 = 0` from order 3.
-/

namespace OMA.P_mo_196114

open scoped Topology
open OMA.S_mo_196114

private lemma fderiv_g_apply (p v : C4) :
    fderiv ℂ g p v =
      2 * p 0 * v 0 + 4 * p 1 ^ 3 * v 1 + 4 * p 2 ^ 3 * v 2 + 3 * p 3 ^ 2 * v 3 := by
  have hg : DifferentiableAt ℂ g p := by
    unfold g
    fun_prop
  have hline : HasDerivAt (fun t : ℂ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add p
  have hgf : HasFDerivAt g (fderiv ℂ g p) (p + (0 : ℂ) • v) := by
    simpa using hg.hasFDerivAt
  refine (hgf.comp_hasDerivAt 0 hline).unique ?_
  have hcoord : ∀ i : Fin 4, HasDerivAt (fun t : ℂ => (p + t • v) i) (v i) 0 := fun i => by
    have : (fun t : ℂ => (p + t • v) i) = (fun t : ℂ => p i + t * v i) := by
      ext t; simp [smul_eq_mul]
    rw [this]
    simpa using (((hasDerivAt_id (0 : ℂ)).fun_mul (hasDerivAt_const (0 : ℂ) (v i))).const_add (p i))
  have h0 : HasDerivAt (fun t : ℂ => (p + t • v) 0 ^ 2) (2 * p 0 * v 0) 0 := by
    simpa [Nat.cast_ofNat, pow_one, mul_assoc] using (hcoord 0).fun_pow 2
  have h1 : HasDerivAt (fun t : ℂ => (p + t • v) 1 ^ 4) (4 * p 1 ^ 3 * v 1) 0 := by
    simpa [Nat.cast_ofNat, mul_assoc] using (hcoord 1).fun_pow 4
  have h2 : HasDerivAt (fun t : ℂ => (p + t • v) 2 ^ 4) (4 * p 2 ^ 3 * v 2) 0 := by
    simpa [Nat.cast_ofNat, mul_assoc] using (hcoord 2).fun_pow 4
  have h3 : HasDerivAt (fun t : ℂ => (p + t • v) 3 ^ 3) (3 * p 3 ^ 2 * v 3) 0 := by
    simpa [Nat.cast_ofNat, mul_assoc] using (hcoord 3).fun_pow 3
  exact ((h0.fun_add h1).fun_add h2).fun_add h3

private lemma fderiv_g_zero : fderiv ℂ g 0 = 0 := by
  ext v
  simp [fderiv_g_apply]

private lemma singular_eq_zero (p : C4) (_ : g p = 0) (hd : fderiv ℂ g p = 0) : p = 0 := by
  have heval : ∀ j : Fin 4,
      2 * p 0 * ((Pi.single j (1 : ℂ) : C4) 0) +
        4 * p 1 ^ 3 * ((Pi.single j (1 : ℂ) : C4) 1) +
        4 * p 2 ^ 3 * ((Pi.single j (1 : ℂ) : C4) 2) +
        3 * p 3 ^ 2 * ((Pi.single j (1 : ℂ) : C4) 3) = 0 := by
    intro j
    rw [← fderiv_g_apply p (Pi.single j (1 : ℂ)), hd]
    rfl
  have hp0 : p 0 = 0 := by simpa using heval 0
  have hp1 : p 1 = 0 := by simpa using heval 1
  have hp2 : p 2 = 0 := by simpa using heval 2
  have hp3 : p 3 = 0 := by simpa using heval 3
  ext i
  fin_cases i <;> simp [hp0, hp1, hp2, hp3]

private lemma fourth_power_three_derivs_zero {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0)
    (hu0 : u 0 = 0) :
    HasDerivAt (fun z => u z ^ 4) 0 0 ∧
      HasDerivAt (deriv (fun z => u z ^ 4)) 0 0 ∧
      HasDerivAt (deriv (deriv (fun z => u z ^ 4))) 0 0 := by
  have hu_ev : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ u z := hu.eventually_analyticAt
  have hpow1 : ∀ᶠ z in 𝓝 (0 : ℂ),
      HasDerivAt (fun w => u w ^ 4) (4 * u z ^ 3 * deriv u z) z := by
    filter_upwards [hu_ev] with z hz
    simpa [mul_assoc] using (hz.differentiableAt.hasDerivAt.fun_pow 4)
  have hpow1_eq : deriv (fun w => u w ^ 4) =ᶠ[𝓝 (0 : ℂ)] fun z => 4 * u z ^ 3 * deriv u z :=
    hpow1.mono fun z hz => hz.deriv
  have hd1 : HasDerivAt (fun z => u z ^ 4) 0 0 := by
    simpa [hu0] using hpow1.self_of_nhds
  have hu1_ev : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ (deriv u) z :=
    hu.deriv.eventually_analyticAt
  have hpow2 : ∀ᶠ z in 𝓝 (0 : ℂ),
      HasDerivAt (fun w => 4 * u w ^ 3 * deriv u w)
        (4 * (3 * u z ^ 2 * deriv u z) * deriv u z + 4 * u z ^ 3 * deriv (deriv u) z) z := by
    filter_upwards [hu_ev, hu1_ev] with z hz hz1
    have hA : HasDerivAt (fun w => 4 * u w ^ 3) (4 * (3 * u z ^ 2 * deriv u z)) z := by
      simpa [mul_assoc] using ((hz.differentiableAt.hasDerivAt.fun_pow 3).const_mul 4)
    exact hA.fun_mul hz1.differentiableAt.hasDerivAt
  have hpow2' : ∀ᶠ z in 𝓝 (0 : ℂ),
      HasDerivAt (deriv (fun w => u w ^ 4))
        (4 * (3 * u z ^ 2 * deriv u z) * deriv u z + 4 * u z ^ 3 * deriv (deriv u) z) z := by
    filter_upwards [hpow2, hpow1_eq.eventuallyEq_nhds] with z hz hEq
    exact hz.congr_of_eventuallyEq hEq
  have hd2 : HasDerivAt (deriv (fun w => u w ^ 4)) 0 0 := by
    simpa [hu0] using hpow2'.self_of_nhds
  have hpow2_eq : deriv (deriv (fun w => u w ^ 4)) =ᶠ[𝓝 (0 : ℂ)]
      fun z => 4 * (3 * u z ^ 2 * deriv u z) * deriv u z + 4 * u z ^ 3 * deriv (deriv u) z :=
    hpow2'.mono fun z hz => hz.deriv
  have hterm1 : HasDerivAt (fun z => 4 * (3 * u z ^ 2 * deriv u z) * deriv u z) 0 0 := by
    have ha : HasDerivAt (fun z => 12 * u z ^ 2) 0 0 := by
      simpa [hu0] using ((hu.differentiableAt.hasDerivAt.fun_pow 2).const_mul (12 : ℂ))
    have hb : HasDerivAt (fun z => deriv u z * deriv u z)
        (deriv (deriv u) 0 * deriv u 0 + deriv u 0 * deriv (deriv u) 0) 0 :=
      hu.deriv.differentiableAt.hasDerivAt.fun_mul hu.deriv.differentiableAt.hasDerivAt
    have hprod := ha.fun_mul hb
    have hfn : (fun z => (12 * u z ^ 2) * (deriv u z * deriv u z)) =
        (fun z => 4 * (3 * u z ^ 2 * deriv u z) * deriv u z) := by
      ext z; ring
    rw [hfn] at hprod
    simpa [hu0] using hprod
  have hterm2 : HasDerivAt (fun z => 4 * u z ^ 3 * deriv (deriv u) z) 0 0 := by
    have ha : HasDerivAt (fun z => 4 * u z ^ 3) 0 0 := by
      simpa [hu0] using ((hu.differentiableAt.hasDerivAt.fun_pow 3).const_mul (4 : ℂ))
    have hprod := ha.fun_mul hu.deriv.deriv.differentiableAt.hasDerivAt
    simpa [hu0] using hprod
  have hd3 : HasDerivAt (deriv (deriv (fun w => u w ^ 4))) 0 0 := by
    simpa using (hterm1.add hterm2).congr_of_eventuallyEq hpow2_eq
  exact ⟨hd1, hd2, hd3⟩

private lemma sq_three_derivs {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (hu0 : u 0 = 0) :
    HasDerivAt (fun z => u z ^ 2) 0 0 ∧
      HasDerivAt (deriv (fun z => u z ^ 2)) (2 * deriv u 0 ^ 2) 0 ∧
      (deriv u 0 = 0 → HasDerivAt (deriv (deriv (fun z => u z ^ 2))) 0 0) := by
  have hu_ev : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ u z := hu.eventually_analyticAt
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun w => u w ^ 2) (2 * u z * deriv u z) z := by
    filter_upwards [hu_ev] with z hz
    simpa [Nat.cast_ofNat, pow_one, mul_assoc] using (hz.differentiableAt.hasDerivAt.fun_pow 2)
  have h1_eq : deriv (fun w => u w ^ 2) =ᶠ[𝓝 (0 : ℂ)] fun z => 2 * u z * deriv u z :=
    h1.mono fun z hz => hz.deriv
  have hd1 : HasDerivAt (fun z => u z ^ 2) 0 0 := by
    simpa [hu0] using h1.self_of_nhds
  have hu1_ev : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ (deriv u) z :=
    hu.deriv.eventually_analyticAt
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ),
      HasDerivAt (fun w => 2 * u w * deriv u w)
        (2 * deriv u z * deriv u z + 2 * u z * deriv (deriv u) z) z := by
    filter_upwards [hu_ev, hu1_ev] with z hz hz1
    have hA : HasDerivAt (fun w => 2 * u w) (2 * deriv u z) z :=
      hz.differentiableAt.hasDerivAt.const_mul 2
    exact hA.fun_mul hz1.differentiableAt.hasDerivAt
  have h2' : ∀ᶠ z in 𝓝 (0 : ℂ),
      HasDerivAt (deriv (fun w => u w ^ 2))
        (2 * deriv u z * deriv u z + 2 * u z * deriv (deriv u) z) z := by
    filter_upwards [h2, h1_eq.eventuallyEq_nhds] with z hz hEq
    exact hz.congr_of_eventuallyEq hEq
  have hd2 : HasDerivAt (deriv (fun w => u w ^ 2)) (2 * deriv u 0 ^ 2) 0 := by
    simpa [hu0, pow_two, mul_assoc] using h2'.self_of_nhds
  have h2_eq : deriv (deriv (fun w => u w ^ 2)) =ᶠ[𝓝 (0 : ℂ)]
      fun z => 2 * deriv u z * deriv u z + 2 * u z * deriv (deriv u) z :=
    h2'.mono fun z hz => hz.deriv
  refine ⟨hd1, hd2, fun hdu0 => ?_⟩
  have hterm1 : HasDerivAt (fun z => 2 * deriv u z * deriv u z) 0 0 := by
    have ha : HasDerivAt (fun z => 2 * deriv u z) (2 * deriv (deriv u) 0) 0 :=
      hu.deriv.differentiableAt.hasDerivAt.const_mul 2
    have hprod := ha.fun_mul hu.deriv.differentiableAt.hasDerivAt
    simpa [hdu0] using hprod
  have hterm2 : HasDerivAt (fun z => 2 * u z * deriv (deriv u) z) 0 0 := by
    have ha : HasDerivAt (fun z => 2 * u z) 0 0 := by
      simpa [hdu0] using (hu.differentiableAt.hasDerivAt.const_mul 2)
    have hprod := ha.fun_mul hu.deriv.deriv.differentiableAt.hasDerivAt
    simpa [hu0] using hprod
  simpa using (hterm1.add hterm2).congr_of_eventuallyEq h2_eq

private lemma no_local_hol_section : ¬ ∃ f : ℂ → C4, IsLocalHolSectionAtZero f := by
  rintro ⟨f, hf, hf0, hev⟩
  have hf_coord : ∀ i : Fin 4, AnalyticAt ℂ (fun ζ => f ζ i) 0 := fun i =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i).analyticAt (f 0) |>.comp hf
  have hf0_coord : ∀ i : Fin 4, f 0 i = 0 := fun i => by rw [hf0]; rfl
  let u₀ := fun ζ => f ζ 0
  let u₁ := fun ζ => f ζ 1
  let u₂ := fun ζ => f ζ 2
  let F : ℂ → ℂ := fun ζ => u₀ ζ ^ 2 + u₁ ζ ^ 4 + u₂ ζ ^ 4 + ζ ^ 3
  have hF_zero : F =ᶠ[𝓝 (0 : ℂ)] fun _ => (0 : ℂ) := by
    filter_upwards [hev] with ζ hζ
    rcases hζ with ⟨hg, hh⟩
    change f ζ 0 ^ 2 + f ζ 1 ^ 4 + f ζ 2 ^ 4 + f ζ 3 ^ 3 = 0 at hg
    change f ζ 3 = ζ at hh
    dsimp [F, u₀, u₁, u₂]
    rw [hh] at hg
    exact hg
  have hs0 := sq_three_derivs (hf_coord 0) (hf0_coord 0)
  have hs1 := fourth_power_three_derivs_zero (hf_coord 1) (hf0_coord 1)
  have hs2 := fourth_power_three_derivs_zero (hf_coord 2) (hf0_coord 2)
  have hu_ev : ∀ i : Fin 4, ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ (fun ζ => f ζ i) z :=
    fun i => (hf_coord i).eventually_analyticAt
  have hc1 : ∀ᶠ z in 𝓝 (0 : ℂ),
      HasDerivAt (fun w : ℂ => w ^ 3) (3 * z ^ 2) z := by
    filter_upwards with z
    simpa using (hasDerivAt_id z).fun_pow 3
  have hF1 : deriv F =ᶠ[𝓝 (0 : ℂ)] fun z =>
      deriv (fun w => u₀ w ^ 2) z + deriv (fun w => u₁ w ^ 4) z +
        deriv (fun w => u₂ w ^ 4) z + 3 * z ^ 2 := by
    filter_upwards [hu_ev 0, hu_ev 1, hu_ev 2, hc1] with z hz0 hz1 hz2 hzc
    have hd0 : DifferentiableAt ℂ (fun w => u₀ w ^ 2) z := (hz0.fun_pow 2).differentiableAt
    have hd1 : DifferentiableAt ℂ (fun w => u₁ w ^ 4) z := (hz1.fun_pow 4).differentiableAt
    have hd2 : DifferentiableAt ℂ (fun w => u₂ w ^ 4) z := (hz2.fun_pow 4).differentiableAt
    have hsum := ((hd0.hasDerivAt.fun_add hd1.hasDerivAt).fun_add hd2.hasDerivAt).fun_add hzc
    exact hsum.deriv
  have hF1_zero : deriv F =ᶠ[𝓝 (0 : ℂ)] fun _ => (0 : ℂ) := by
    filter_upwards [hF_zero.deriv] with z hz
    simpa using hz
  have hF2_val : deriv (deriv F) 0 = 2 * deriv u₀ 0 ^ 2 := by
    have h0d := hs0.2.1
    have h1d := hs1.2.1
    have h2d := hs2.2.1
    have hcd : HasDerivAt (fun z : ℂ => 3 * z ^ 2) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).fun_pow 2).const_mul (3 : ℂ)
    have hsum := ((h0d.fun_add h1d).fun_add h2d).fun_add hcd
    have hsum' := hsum.congr_of_eventuallyEq hF1
    simpa using hsum'.deriv
  have hF2_zero : deriv (deriv F) =ᶠ[𝓝 (0 : ℂ)] fun _ => (0 : ℂ) := by
    filter_upwards [hF1_zero.deriv] with z hz
    simpa using hz
  have hdu0 : deriv u₀ 0 = 0 := by
    have h00 : deriv (deriv F) 0 = 0 := hF2_zero.self_of_nhds
    rw [hF2_val] at h00
    have : deriv u₀ 0 ^ 2 = 0 := by
      have h2ne : (2 : ℂ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp h00).resolve_left h2ne
    exact sq_eq_zero_iff.mp this
  have hF2_eq : deriv (deriv F) =ᶠ[𝓝 (0 : ℂ)] fun z =>
      deriv (deriv (fun w => u₀ w ^ 2)) z + deriv (deriv (fun w => u₁ w ^ 4)) z +
        deriv (deriv (fun w => u₂ w ^ 4)) z + 6 * z := by
    filter_upwards [hu_ev 0, hu_ev 1, hu_ev 2, hF1.eventuallyEq_nhds] with z hz0 hz1 hz2 hF1z
    have hd0 : DifferentiableAt ℂ (deriv (fun w => u₀ w ^ 2)) z :=
      (hz0.fun_pow 2).deriv.differentiableAt
    have hd1 : DifferentiableAt ℂ (deriv (fun w => u₁ w ^ 4)) z :=
      (hz1.fun_pow 4).deriv.differentiableAt
    have hd2 : DifferentiableAt ℂ (deriv (fun w => u₂ w ^ 4)) z :=
      (hz2.fun_pow 4).deriv.differentiableAt
    have hdc : HasDerivAt (fun w : ℂ => 3 * w ^ 2) (6 * z) z := by
      have hmul : HasDerivAt (fun w : ℂ => 3 * (w * w)) (3 * (1 * z + z * 1)) z :=
        ((hasDerivAt_id z).fun_mul (hasDerivAt_id z)).const_mul 3
      convert hmul using 1
      · ext w; ring
      · ring
    have hsum := ((hd0.hasDerivAt.fun_add hd1.hasDerivAt).fun_add hd2.hasDerivAt).fun_add hdc
    exact (hsum.congr_of_eventuallyEq hF1z).deriv
  have hF3_val : deriv (deriv (deriv F)) 0 = 6 := by
    have h0d := hs0.2.2 hdu0
    have h1d := hs1.2.2
    have h2d := hs2.2.2
    have hcd : HasDerivAt (fun z : ℂ => 6 * z) 6 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (6 : ℂ)
    have hsum := ((h0d.fun_add h1d).fun_add h2d).fun_add hcd
    have hsum' := hsum.congr_of_eventuallyEq hF2_eq
    simpa using hsum'.deriv
  have hF3_zero : deriv (deriv (deriv F)) 0 = 0 := by
    rw [hF2_zero.deriv_eq]
    simp
  have h60 : (6 : ℂ) = 0 := hF3_val ▸ hF3_zero
  norm_num at h60

end OMA.P_mo_196114

/-- Proves `OMA.S_mo_196114.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_196114.main := by
  refine ⟨by simp [OMA.S_mo_196114.g], OMA.P_mo_196114.fderiv_g_zero,
    OMA.P_mo_196114.singular_eq_zero, ?_, OMA.P_mo_196114.no_local_hol_section⟩
  intro t
  refine ⟨Pi.single 3 t, ?_, ?_⟩
  · simp [OMA.S_mo_196114.zariskiTangent, OMA.P_mo_196114.fderiv_g_zero]
  · simp [OMA.S_mo_196114.h]
