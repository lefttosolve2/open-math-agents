import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R3.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R3.H2
-- Credit: @LiJiaHua1024

/-!
Splits locally uniform convergence of the exponentially smoothed partial sums on the extended
half-plane `Re(s) > 1 / 2` into two overlapping open regions via open-cover gluing:
- `H1`: Locally uniform convergence on the open strip `1 / 2 < Re(s) < 2`.
- `H2`: Locally uniform convergence on the absolute-convergence half-plane `Re(s) > 3 / 2`.
On the overlap `3 / 2 < Re(s) < 2`, pointwise limit uniqueness forces the two limits to agree,
gluing them into a global locally uniform limit on `Re(s) > 1 / 2`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3_H2_R2

open Filter Set
open scoped Topology

/-- Locally uniform convergence of the exponentially smoothed partial sums on the open strip
`1 / 2 < Re(s) < 2`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ G₁ : ℂ → ℂ,
      TendstoLocallyUniformlyOn
        (fun n : ℕ ↦ fun s : ℂ ↦ ∑ m ∈ Finset.range n,
          Complex.«exp» (-(m : ℂ) / ((n : ℂ) + 1)) *
            LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s m)
        G₁ Filter.«atTop» {s : ℂ | 1 / 2 < s.«re» ∧ s.«re» < 2}

/-- Locally uniform convergence of the exponentially smoothed partial sums on the half-plane
`Re(s) > 3 / 2`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ G₂ : ℂ → ℂ,
      TendstoLocallyUniformlyOn
        (fun n : ℕ ↦ fun s : ℂ ↦ ∑ m ∈ Finset.range n,
          Complex.«exp» (-(m : ℂ) / ((n : ℂ) + 1)) *
            LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s m)
        G₂ Filter.«atTop» {s : ℂ | 3 / 2 < s.«re»}

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3.H2 := by
  classical
  intro h1 h2 K _ _ _ E _
  obtain ⟨G₁, hG₁⟩ := h1 K E
  obtain ⟨G₂, hG₂⟩ := h2 K E
  let U : Set ℂ := {s : ℂ | 1 / 2 < s.«re»}
  let U₁ : Set ℂ := {s : ℂ | 1 / 2 < s.«re» ∧ s.«re» < 2}
  let U₂ : Set ℂ := {s : ℂ | 3 / 2 < s.«re»}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU₁ : IsOpen U₁ :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hU₂ : IsOpen U₂ := isOpen_lt continuous_const Complex.continuous_re
  have hagree : ∀ s : ℂ, s ∈ U₁ → s ∈ U₂ → G₁ s = G₂ s := fun s hs₁ hs₂ =>
    tendsto_nhds_unique (hG₁.tendsto_at hs₁) (hG₂.tendsto_at hs₂)
  let G : ℂ → ℂ := fun s => if s.«re» < 2 then G₁ s else G₂ s
  refine ⟨G, ?_⟩
  intro u hu x hx
  by_cases hx2 : x.«re» < 2
  · have hx₁ : x ∈ U₁ := ⟨hx, hx2⟩
    obtain ⟨t, ht, hft⟩ := hG₁ u hu x hx₁
    change t ∈ 𝓝[U₁] x at ht
    have ht' : t ∩ U₁ ∈ 𝓝[U] x := by
      rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hx)]
      rw [nhdsWithin_eq_nhds.mpr (hU₁.mem_nhds hx₁)] at ht
      exact Filter.inter_mem ht (hU₁.mem_nhds hx₁)
    refine ⟨t ∩ U₁, ht', ?_⟩
    filter_upwards [hft] with n hn y hy
    have hGy : G y = G₁ y := by
      dsimp only [G]
      rw [if_pos hy.2.2]
    rw [hGy]
    exact hn y hy.1
  · have hx₂ : x ∈ U₂ := by
      change (3 : ℝ) / 2 < x.«re»
      linarith
    obtain ⟨t, ht, hft⟩ := hG₂ u hu x hx₂
    change t ∈ 𝓝[U₂] x at ht
    have ht' : t ∩ U₂ ∈ 𝓝[U] x := by
      rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hx)]
      rw [nhdsWithin_eq_nhds.mpr (hU₂.mem_nhds hx₂)] at ht
      exact Filter.inter_mem ht (hU₂.mem_nhds hx₂)
    refine ⟨t ∩ U₂, ht', ?_⟩
    filter_upwards [hft] with n hn y hy
    have hGy : G y = G₂ y := by
      by_cases hy2 : y.«re» < 2
      · have hy₁ : y ∈ U₁ := by
          refine ⟨?_, hy2⟩
          change (1 : ℝ) / 2 < y.«re»
          have : (3 : ℝ) / 2 < y.«re» := hy.2
          linarith
        dsimp only [G]
        rw [if_pos hy2]
        exact hagree y hy₁ hy.2
      · dsimp only [G]
        rw [if_neg hy2]
    rw [hGy]
    exact hn y hy.1

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3_H2_R2
