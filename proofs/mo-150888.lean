-- Adapted from lefttosolve2/open-math-agents#100737 (Apache-2.0); modified.
import OMAStatements.S_mo_150888
import Mathlib

open OMA.S_mo_150888

private def step (a x : ℝ) : ℝ := x + a * x * (1 - x)

private lemma step_preserves {a u v : ℝ}
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hu : 0 < u) (huv : u < v) (hv : v < 1)
    (h : 3 * u * (1 - v) ≤ v - u) :
    0 < step a u ∧ step a u < step a v ∧ step a v < 1 ∧
      3 * step a u * (1 - step a v) ≤ step a v - step a u := by
  let l := 1 + a * (1 - u)
  let r := 1 - a * v
  let d := 1 + a * (1 - u - v)
  have hl : 0 < l := by
    have hmul := mul_le_mul_of_nonneg_right ha.1 (by linarith : 0 ≤ 1 - u)
    dsimp [l]
    linarith
  have hr : 0 < r := by
    have hmul := mul_le_mul_of_nonneg_right ha.2 (by linarith : 0 ≤ v)
    dsimp [r]
    linarith
  have hd : l * r ≤ d := by
    have he : d - l * r = a ^ 2 * v * (1 - u) := by
      dsimp [d, l, r]
      ring
    have hnonneg : 0 ≤ a ^ 2 * v * (1 - u) :=
      mul_nonneg (mul_nonneg (sq_nonneg a) (by linarith)) (by linarith)
    linarith
  have hus : step a u = u * l := by
    dsimp [step, l]
    ring
  have hvs : 1 - step a v = (1 - v) * r := by
    dsimp [step, r]
    ring
  have hdif : step a v - step a u = (v - u) * d := by
    dsimp [step, d]
    ring
  have h₁ : 0 < step a u := hus.symm ▸ mul_pos hu hl
  have h₂ : 0 < step a v - step a u := by
    rw [hdif]
    exact mul_pos (sub_pos.mpr huv) ((mul_pos hl hr).trans_le hd)
  have h₃ : 0 < 1 - step a v := by
    rw [hvs]
    exact mul_pos (sub_pos.mpr hv) hr
  refine ⟨h₁, sub_pos.mp h₂, sub_pos.mp h₃, ?_⟩
  rw [hdif, hus, hvs]
  calc
    3 * (u * l) * ((1 - v) * r) = (3 * u * (1 - v)) * (l * r) := by ring
    _ ≤ (v - u) * (l * r) := mul_le_mul_of_nonneg_right h (mul_pos hl hr).le
    _ ≤ (v - u) * d := mul_le_mul_of_nonneg_left hd (sub_pos.mpr huv).le

private lemma invariant (as : List (Set.Icc (-1 : ℝ) 1)) :
    ∀ u v : ℝ, (0 < u ∧ u < v ∧ v < 1 ∧ 3 * u * (1 - v) ≤ v - u) →
      (0 < evalParams as u ∧ evalParams as u < evalParams as v ∧ evalParams as v < 1 ∧
        3 * evalParams as u * (1 - evalParams as v) ≤ evalParams as v - evalParams as u) := by
  induction as with
  | nil =>
      intro u v h
      simpa [evalParams] using h
  | cons a rest ih =>
      intro u v h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have := step_preserves a.2 h1 h2 h3 h4
      exact ih _ _ this

theorem OMA.solution : type_of% @OMA.S_mo_150888.main := by
  intro H
  let f : ℝ → ℝ := fun x => 4 * (x - 1 / 2) ^ 3 + 1 / 2
  have hcont : Continuous f := by
    dsimp [f]
    fun_prop
  have hmono : StrictMono f := by
    intro x y hxy
    have h := (show Odd (3 : ℕ) by decide).strictMono_pow
      (sub_lt_sub_right hxy (1 / 2))
    dsimp [f]
    linarith
  have h0 : f 0 = 0 := by norm_num [f]
  have h1 : f 1 = 1 := by norm_num [f]
  have hmap : Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1) := by
    intro x hx
    exact ⟨h0 ▸ hmono.monotone hx.1, h1 ▸ hmono.monotone hx.2⟩
  obtain ⟨as, has⟩ := H f hcont.continuousOn (hmono.strictMonoOn _) hmap h0 h1
    (1 / 20) (by norm_num)
  have hU := has (1 / 3) (by constructor <;> norm_num)
  have hV := has (2 / 3) (by constructor <;> norm_num)
  have hu : (2 : ℝ) / 5 < evalParams as (1 / 3) := by
    have h := (abs_lt.mp hU).1
    norm_num [f] at h
    linarith
  have hv : evalParams as (2 / 3) < (3 : ℝ) / 5 := by
    have h := (abs_lt.mp hV).2
    norm_num [f] at h
    linarith
  have hmul : (2 / 5 : ℝ) * (2 / 5) ≤
      evalParams as (1 / 3) * (1 - evalParams as (2 / 3)) :=
    mul_le_mul hu.le (by linarith) (by norm_num) (by linarith)
  have hInv := (invariant as (1 / 3) (2 / 3) (by norm_num)).2.2.2
  linarith
