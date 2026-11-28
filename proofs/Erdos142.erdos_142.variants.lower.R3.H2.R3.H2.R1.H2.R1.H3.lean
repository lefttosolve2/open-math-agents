import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H2_R1
import Mathlib

/-!
# Failure of the scalar invariant gives a superlinear exponent on log-log scales

Step H3 of reduction R3.H2.R3.H2.R1.H2.R1 of Erdős 142 (reduction by @thomasfredrickson): for
A > 0, 0 < β < 1 and real R there are B > 1 and c > 0 such that for all large N and every
0 < α ≤ 1, if log log N < A (max 2 (log (2/α)))^β + R then α ≤ exp(-c (log log N)^B).

Proof. Take B = 1/β, D = (2A)^B and c = 1/(2D). Write L = log log N and m = max 2 (log (2/α)).
For L ≥ max (2R, 1, 4A, 2 D log 2): from L < A m^β + R and L ≥ 2R we get m^β > L/(2A) =: y,
hence m > y^B ≥ 2, so m = log (2/α) and α < 2 exp(-y^B) = 2 exp(-L^B / D). Finally
L^B ≥ L ≥ 2 D log 2 gives 2 exp(-L^B / D) ≤ exp(-L^B / (2D)).
-/

namespace OMAScalar

open Filter

/-- If log log N < A m^β + R with m = max 2 (log (2/α)) and β < 1, then for large N the number α
is at most exp(-c (log log N)^(1/β)). -/
theorem scalar (A β R : ℝ) (hA : 0 < A) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ B c : ℝ, 1 < B ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ α : ℝ, 0 < α → α ≤ 1 →
      Real.log (Real.log (N : ℝ)) < A * (max 2 (Real.log (2 / α))) ^ β + R →
        α ≤ Real.exp (-c * (Real.log (Real.log (N : ℝ))) ^ B) := by
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = 1 / β := ⟨_, rfl⟩
  have hB : 1 < B := by
    rw [hBdef, one_lt_div hβ]
    exact hβ1
  have hBβ : B * β = 1 := by
    rw [hBdef]
    field_simp
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = (2 * A) ^ B := ⟨_, rfl⟩
  have hD : 0 < D := by
    rw [hDdef]
    exact Real.rpow_pos_of_pos (by positivity) _
  refine ⟨B, 1 / (2 * D), hB, by positivity, ?_⟩
  have htend : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [htend.eventually_ge_atTop
    (max (max (2 * R) 1) (max (4 * A) (2 * D * Real.log 2)))] with N hN α hα hα1 hlt
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (Real.log (N : ℝ)) := ⟨_, rfl⟩
  rw [← hL] at hN hlt ⊢
  have h1 : 2 * R ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have h2 : 1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have h3 : 4 * A ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have h4 : 2 * D * Real.log 2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = max 2 (Real.log (2 / α)) := ⟨_, rfl⟩
  rw [← hm] at hlt
  have hm2 : 2 ≤ m := by
    rw [hm]
    exact le_max_left _ _
  have hm0 : 0 < m := by linarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = L / (2 * A) := ⟨_, rfl⟩
  have hy2 : 2 ≤ y := by
    rw [hy, le_div_iff₀ (by positivity)]
    linarith
  have hy0 : 0 ≤ y := by linarith
  have hmpos : 0 < m ^ β := Real.rpow_pos_of_pos hm0 _
  have hmb : y < m ^ β := by
    rw [hy, div_lt_iff₀ (by positivity)]
    nlinarith
  have hyB : y ^ B < m := by
    by_contra hcon
    have hle : m ≤ y ^ B := not_lt.mp hcon
    have h5 : m ^ β ≤ (y ^ B) ^ β := Real.rpow_le_rpow hm0.le hle hβ.le
    rw [← Real.rpow_mul hy0, hBβ, Real.rpow_one] at h5
    linarith
  have hy2B : 2 ≤ y ^ B :=
    le_trans hy2 (Real.self_le_rpow_of_one_le (by linarith) hB.le)
  have hgt : 2 < m := by linarith
  have hmlog : Real.log (2 / α) = m := by
    rcases le_total 2 (Real.log (2 / α)) with h | h
    · rw [hm, max_eq_right h]
    · exfalso
      rw [hm, max_eq_left h] at hgt
      linarith
  have hlog : y ^ B < Real.log (2 / α) := by
    rw [hmlog]
    exact hyB
  have h2α : 0 < 2 / α := by positivity
  have hexp : Real.exp (y ^ B) < 2 / α := by
    calc Real.exp (y ^ B) < Real.exp (Real.log (2 / α)) := Real.exp_lt_exp.mpr hlog
      _ = 2 / α := Real.exp_log h2α
  have hα2 : α < 2 * Real.exp (-(y ^ B)) := by
    have he := Real.exp_pos (y ^ B)
    have h6 : Real.exp (y ^ B) * α < 2 := by rwa [lt_div_iff₀ hα] at hexp
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ he]
    linarith
  have hL0 : 0 ≤ L := by linarith
  have hyBD : y ^ B = L ^ B / D := by
    rw [hy, hDdef, Real.div_rpow hL0 (by positivity)]
  have hLB : L ≤ L ^ B := Real.self_le_rpow_of_one_le h2 hB.le
  have hX : 2 * Real.log 2 ≤ L ^ B / D := by
    rw [le_div_iff₀ hD]
    linarith
  have key : 2 * Real.exp (-(y ^ B)) ≤ Real.exp (-(1 / (2 * D)) * L ^ B) := by
    calc 2 * Real.exp (-(y ^ B)) = Real.exp (Real.log 2) * Real.exp (-(y ^ B)) := by
          rw [Real.exp_log (by norm_num)]
      _ = Real.exp (Real.log 2 + -(y ^ B)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(1 / (2 * D)) * L ^ B) := by
          apply Real.exp_le_exp.mpr
          have e : -(1 / (2 * D)) * L ^ B = -(L ^ B / D) / 2 := by
            field_simp
          rw [e, hyBD]
          linarith
  exact hα2.le.trans key

end OMAScalar

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H2_R1.H3 :=
  fun A β R hA hβ hβ1 => OMAScalar.scalar A β R hA hβ hβ1
