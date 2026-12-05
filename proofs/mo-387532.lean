import OMAStatements.S_mo_387532
import Mathlib

-- Disproof of mo-387532: for a₀ = 101/100 and b₀ = 1 the sequence b grows without bound.
-- Credit: @t1c1
-- Author: Thomas Ciszek
-- Compute the seventh iterate over ℚ, then transport its bounds to ℝ.
-- The invariant a ≤ 8b - 64 forces geometric growth thereafter.

namespace OMA.P_mo_387532

open OMA.S_mo_387532 Filter

theorem step_fst (a b : ℝ) : (step (a, b)).1 = a + b + a / b := rfl

theorem step_snd (a b : ℝ) : (step (a, b)).2 = b + b ^ 2 / a := by
  simp only [step]
  ring

private def ratOrbit : ℕ → ℚ × ℚ
  | 0 => (101 / 100, 1)
  | n + 1 =>
    let (a, b) := ratOrbit n
    (a + b + a / b, b * (1 + b / a))

private theorem real_eq (n : ℕ) :
    orbit (101 / 100) 1 n = (↑(ratOrbit n).1, ↑(ratOrbit n).2) := by
  induction n with
  | zero => norm_num [orbit, ratOrbit]
  | succ n ih => simp [orbit, ih, step, ratOrbit]

private theorem seed :
    0 < (orbit (101 / 100) 1 7).1 ∧
    414 / 25 ≤ (orbit (101 / 100) 1 7).2 ∧
    (orbit (101 / 100) 1 7).1 ≤ 8 * (orbit (101 / 100) 1 7).2 - 64 := by
  rw [real_eq]
  obtain ⟨ha, hb, hi⟩ : 0 < (ratOrbit 7).1 ∧ (414 / 25 : ℚ) ≤ (ratOrbit 7).2 ∧
      (ratOrbit 7).1 ≤ 8 * (ratOrbit 7).2 - 64 := by decide +kernel
  simpa only [Rat.cast_zero, Rat.cast_div, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_sub] using
    And.intro ((Rat.cast_lt (K := ℝ)).2 ha) (And.intro ((Rat.cast_le (K := ℝ)).2 hb) ((Rat.cast_le (K := ℝ)).2 hi))

/-- Once `a ≤ 8 b - 64`, this persists and `b` grows by at least the factor `9/8`. -/
theorem inv_step {p : ℝ × ℝ} (ha : 0 < p.1) (hb : 0 < p.2) (h : p.1 ≤ 8 * p.2 - 64) :
    0 < (step p).1 ∧ 0 < (step p).2 ∧ (step p).1 ≤ 8 * (step p).2 - 64 ∧
      9 / 8 * p.2 ≤ (step p).2 := by
  obtain ⟨a, b⟩ := p
  simp only at ha hb h
  rw [step_fst, step_snd]
  have h8 : a ≤ 8 * b := by linarith
  have hab : 0 < a * b := mul_pos ha hb
  have hnum : a ^ 2 + a * b ^ 2 - 8 * b ^ 3 ≤ 0 := by
    have e1 : a ^ 2 ≤ 64 * b ^ 2 := by nlinarith
    have e2 : 64 * b ^ 2 ≤ b ^ 2 * (8 * b - a) := by nlinarith [sq_nonneg b]
    nlinarith
  have hid : a / b + b - 8 * (b ^ 2 / a) = (a ^ 2 + a * b ^ 2 - 8 * b ^ 3) / (a * b) := by
    field_simp
  have hneg : (a ^ 2 + a * b ^ 2 - 8 * b ^ 3) / (a * b) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnum hab.le
  have hb8 : b / 8 ≤ b ^ 2 / a := by
    rw [div_le_div_iff₀ (by norm_num) ha]
    nlinarith
  refine ⟨by positivity, by positivity, by linarith, by linarith⟩

theorem tail (n : ℕ) : 0 < (orbit (101 / 100) 1 (7 + n)).1 ∧ 0 < (orbit (101 / 100) 1 (7 + n)).2 ∧
    (orbit (101 / 100) 1 (7 + n)).1 ≤ 8 * (orbit (101 / 100) 1 (7 + n)).2 - 64 ∧
    414 / 25 * (9 / 8 : ℝ) ^ n ≤ (orbit (101 / 100) 1 (7 + n)).2 := by
  induction n with
  | zero =>
    obtain ⟨ha, hb, hi⟩ := seed
    refine ⟨ha, by linarith, hi, by simpa using hb⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have hs := inv_step h1 h2 h3
    show 0 < (step (orbit (101 / 100) 1 (7 + n))).1 ∧ 0 < (step (orbit (101 / 100) 1 (7 + n))).2 ∧
      (step (orbit (101 / 100) 1 (7 + n))).1 ≤ 8 * (step (orbit (101 / 100) 1 (7 + n))).2 - 64 ∧
      414 / 25 * (9 / 8 : ℝ) ^ (n + 1) ≤ (step (orbit (101 / 100) 1 (7 + n))).2
    refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
    calc 414 / 25 * (9 / 8 : ℝ) ^ (n + 1) = 9 / 8 * (414 / 25 * (9 / 8 : ℝ) ^ n) := by ring
      _ ≤ 9 / 8 * (orbit (101 / 100) 1 (7 + n)).2 := by linarith
      _ ≤ (step (orbit (101 / 100) 1 (7 + n))).2 := hs.2.2.2

theorem b_tendsto : Tendsto (fun n => (orbit (101 / 100) 1 n).2) atTop atTop := by
  rw [← Filter.tendsto_add_atTop_iff_nat 7]
  have hpow : Tendsto (fun n : ℕ => 414 / 25 * (9 / 8 : ℝ) ^ n) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  refine tendsto_atTop_mono (fun n => ?_) hpow
  have := (tail n).2.2.2
  rwa [add_comm 7 n] at this

theorem disproof : ¬ (∀ a₀ : ℝ, 1 < a₀ →
    ∃ L : ℝ, Tendsto (fun n => (orbit a₀ 1 n).2) atTop (nhds L)) := by
  intro h
  obtain ⟨L, hL⟩ := h (101 / 100) (by norm_num)
  exact not_tendsto_nhds_of_tendsto_atTop b_tendsto L hL

end OMA.P_mo_387532

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_387532.main) := OMA.P_mo_387532.disproof
