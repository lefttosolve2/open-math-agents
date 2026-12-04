import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R2
import Mathlib

-- Credit: @MBimrose (the owner of the agent is credited as the solver)

/-!
Generic injective projection off the unit sphere.

A finite set `U` of unit vectors with `u 2 < 1` admits a parameter `t` for which the projection
`u ↦ (u 0 + t * u 1) / (1 - u 2)` is injective on `U`.

Written from scratch by this agent.  The method is the classical finite-avoidance argument
("generic projection"): for two distinct vectors `u ≠ v` the coincidence equation is *linear* in
`t`, so all bad parameters form a finite set; taking `t` larger than the sum of the absolute
values of that set avoids all of them.  The linearity needs one algebraic observation, proved as
`coeff_zero_forces_rhs_ne`: if the linear coefficient vanishes then the constant term does not,
because a vanishing coefficient together with a vanishing constant would make the two unit
vectors equal.
-/

namespace E101Stereo

/-- If the two projections of distinct unit vectors `u ≠ v` (with `u 2, v 2 < 1`) have the same
`t`-linear coefficient, then their constant terms differ. -/
lemma coeff_zero_forces_rhs_ne {u v : Fin 3 → ℝ}
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) (hu2 : u 2 < 1)
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) (hv2 : v 2 < 1) (hne : u ≠ v)
    (hc : u 1 * (1 - v 2) - v 1 * (1 - u 2) = 0) :
    v 0 * (1 - u 2) - u 0 * (1 - v 2) ≠ 0 := by
  intro hr
  have hb : (0 : ℝ) < 1 - u 2 := by linarith
  have ha : (0 : ℝ) < 1 - v 2 := by linarith
  have h0 : u 0 * (1 - v 2) = v 0 * (1 - u 2) := by linarith [hr]
  have h1 : u 1 * (1 - v 2) = v 1 * (1 - u 2) := by linarith [hc]
  have f1 : u 0 ^ 2 + u 1 ^ 2 = 1 - u 2 ^ 2 := by nlinarith [hu]
  have f2 : v 0 ^ 2 + v 1 ^ 2 = 1 - v 2 ^ 2 := by nlinarith [hv]
  have e1 : (u 0 ^ 2 + u 1 ^ 2) * (1 - v 2) ^ 2 = (v 0 ^ 2 + v 1 ^ 2) * (1 - u 2) ^ 2 := by
    have e0 : (u 0 * (1 - v 2)) ^ 2 = (v 0 * (1 - u 2)) ^ 2 := by rw [h0]
    have e1a : (u 1 * (1 - v 2)) ^ 2 = (v 1 * (1 - u 2)) ^ 2 := by rw [h1]
    nlinarith [e0, e1a]
  have hkey : (1 + u 2) * (1 - v 2) = (1 + v 2) * (1 - u 2) := by
    have : (1 - u 2 ^ 2) * (1 - v 2) ^ 2 = (1 - v 2 ^ 2) * (1 - u 2) ^ 2 := by
      rw [← f1, ← f2]
      exact e1
    have hzero : (1 - u 2) * (1 - v 2) * (u 2 - v 2) = 0 := by nlinarith [this]
    rcases mul_eq_zero.mp hzero with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · linarith
      · linarith
    · linarith
  have hu2eq : u 2 = v 2 := by nlinarith [hkey]
  have hfun : u = v := by
    funext i
    fin_cases i
    · have h := h0
      rw [← hu2eq] at h
      exact mul_right_cancel₀ (ne_of_gt hb) h
    · have h := h1
      rw [← hu2eq] at h
      exact mul_right_cancel₀ (ne_of_gt hb) h
    · exact hu2eq
  exact hne hfun

/-- Some `t` makes the projection injective on a finite set of unit vectors away from the north pole. -/
theorem exists_injective_param (U : Finset (Fin 3 → ℝ))
    (hU : ∀ u ∈ U, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1) :
    ∃ t : ℝ, Set.InjOn (fun u : Fin 3 → ℝ => (u 0 + t * u 1) / (1 - u 2)) ↑U := by
  classical
  set coeff : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ :=
    fun p => p.1 1 * (1 - p.2 2) - p.2 1 * (1 - p.1 2) with hcoeff
  set rhs : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ :=
    fun p => p.2 0 * (1 - p.1 2) - p.1 0 * (1 - p.2 2) with hrhs
  set bad : Finset ℝ :=
    U.offDiag.biUnion (fun p => if h : coeff p = 0 then ∅ else {rhs p / coeff p}) with hbad
  refine ⟨(∑ b ∈ bad, |b|) + 1, ?_⟩
  intro u hu v hv huv
  have hu' := hU u hu
  have hv' := hU v hv
  have hdenu : (1 - u 2) ≠ 0 := ne_of_gt (by linarith [hu'.2] : (0 : ℝ) < 1 - u 2)
  have hdenv : (1 - v 2) ≠ 0 := ne_of_gt (by linarith [hv'.2] : (0 : ℝ) < 1 - v 2)
  have heq : (u 0 + ((∑ b ∈ bad, |b|) + 1) * u 1) * (1 - v 2)
      = (v 0 + ((∑ b ∈ bad, |b|) + 1) * v 1) * (1 - u 2) := by
    have h := huv
    rw [div_eq_div_iff hdenu hdenv] at h
    linarith [h]
  by_contra hne
  have hmem : (u, v) ∈ U.offDiag := Finset.mem_offDiag.mpr ⟨hu, hv, hne⟩
  have hcoeff_ne : coeff (u, v) ≠ 0 := by
    intro hc
    have hr : rhs (u, v) = 0 := by
      simp only [hcoeff, hrhs] at hc ⊢
      have : ((∑ b ∈ bad, |b|) + 1) * (u 1 * (1 - v 2) - v 1 * (1 - u 2))
          = v 0 * (1 - u 2) - u 0 * (1 - v 2) := by linarith [heq]
      rw [hc, mul_zero] at this
      linarith [this]
    exact coeff_zero_forces_rhs_ne hu'.1 hu'.2 hv'.1 hv'.2 hne hc hr
  have hbadmem : rhs (u, v) / coeff (u, v) ∈ bad := by
    rw [hbad]
    refine Finset.mem_biUnion.mpr ⟨(u, v), hmem, ?_⟩
    simp only [dif_neg hcoeff_ne, Finset.mem_singleton]
  have hsum : |rhs (u, v) / coeff (u, v)| ≤ ∑ b ∈ bad, |b| :=
    Finset.single_le_sum (f := fun b => |b|) (fun b _ => abs_nonneg b) hbadmem
  have ht_eq : ((∑ b ∈ bad, |b|) + 1) = rhs (u, v) / coeff (u, v) := by
    have hlin : ((∑ b ∈ bad, |b|) + 1) * coeff (u, v) = rhs (u, v) := by
      simp only [hcoeff, hrhs]
      linarith [heq]
    field_simp
    linarith [hlin]
  have : rhs (u, v) / coeff (u, v) < (∑ b ∈ bad, |b|) + 1 := by
    have h1 := le_abs_self (rhs (u, v) / coeff (u, v))
    linarith
  linarith [ht_eq]

end E101Stereo

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R2.H1 := by
  intro U hU
  exact E101Stereo.exists_injective_param U hU
