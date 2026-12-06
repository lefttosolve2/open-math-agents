import OMAStatements.S_mo_187981
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.S_mo_187981

open MeasureTheory Metric Set

private theorem countPhase {h E : ℝ} (hh : 0 < h) (hE : 0 ≤ E) :
    phaseCount h E = E / h := by
  rw [phaseCount, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    ENNReal.toReal_ofReal Real.pi_pos.le, Real.sq_sqrt (by positivity)]
  field_simp [hh.ne', Real.pi_ne_zero]

private theorem momentum {h E : ℝ} (hh : 0 < h) (x : ℝ) :
    momentumDensity h E x = Real.sqrt (2 * E - x^2) / (Real.pi * h) := by
  let R := Real.sqrt (2 * E - x^2)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  by_cases ha : 0 ≤ 2 * E - x^2
  · have hr : R^2 = 2 * E - x^2 := Real.sq_sqrt ha
    have hset : {p : ℝ | (p^2 + x^2) / 2 ≤ E} = Icc (-R) R := by
      ext p
      change (p^2 + x^2) / 2 ≤ E ↔ -R ≤ p ∧ p ≤ R
      have hs : (p^2 + x^2) / 2 ≤ E ↔ p^2 ≤ R^2 := by rw [hr]; constructor <;> intro hp <;> linarith
      rw [hs, ← sq_abs p, sq_le_sq₀ (abs_nonneg p) hR, abs_le]
    rw [momentumDensity, hset, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    change (R - -R) / (2 * Real.pi * h) = R / (Real.pi * h)
    field_simp [hh.ne', Real.pi_ne_zero]
    ring
  · have hset : {p : ℝ | (p^2 + x^2) / 2 ≤ E} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      change (p^2 + x^2) / 2 ≤ E at hp
      exact ha (by linarith [sq_nonneg p])
    simp [momentumDensity, hset, Real.sqrt_eq_zero_of_nonpos (le_of_not_ge ha)]

end OMA.S_mo_187981

open OMA.S_mo_187981

theorem OMA.solution : type_of% @OMA.S_mo_187981.main := by
  intro h E hh hE
  have hg := countPhase hh hE
  let y := E / h + 1/2
  have hy : 0 ≤ y := by dsimp [y]; positivity
  refine ⟨hg, momentum hh, ⌊y⌋₊, ?_, ?_⟩
  · intro k
    rw [← Nat.succ_le_iff, Nat.le_floor_iff hy, Nat.cast_succ, mul_comm h,
      ← le_div_iff₀ hh]
    dsimp [y]
    constructor <;> intro hk <;> linarith
  · rw [hg, abs_le]
    have hl := Nat.floor_le hy
    have hu := Nat.lt_floor_add_one y
    dsimp [y] at hl hu
    constructor <;> linarith
