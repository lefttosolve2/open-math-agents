import OMAStatements.S_mo_461291
import Mathlib

open MeasureTheory Set OMA.S_mo_461291
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461291.main) := by
  intro h
  let L (x y : ℝ) : ℝ := 1 / 2 + x * (1 - x) * (1 - y)
  have hl : (1 / 2 : ℝ) ∈ I := by norm_num [I]
  have hL (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ I) : L x y ∈ I := by
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨hy0, hy1⟩ := hy
    have hprod : 0 ≤ x * (1 - x) := mul_nonneg hx0 (sub_nonneg.mpr hx1)
    have hquarter : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    have hsmall := mul_le_of_le_one_right hprod (show 1 - y ≤ 1 by linarith)
    have hnonneg := mul_nonneg hprod (sub_nonneg.mpr hy1)
    exact ⟨by dsimp [L]; linarith, by dsimp [L]; linarith⟩
  have hcont : Continuous (fun p : ℝ × ℝ => L p.1 p.2) := by
    unfold L
    fun_prop
  have hxd (y : ℝ) : ContDiff ℝ ∞ (fun x => L x y) := by
    unfold L
    fun_prop
  have hyd (x : ℝ) : ContDiff ℝ ∞ (L x) := by
    unfold L
    fun_prop
  obtain ⟨n, g, γ, _, hg, hγ, hsum, heq⟩ :=
    h L (1 / 2) hl hL hcont.continuousOn
      (fun y _ => (hxd y).contDiffOn) (fun x _ => ⟨∅, (hyd x).contDiffOn⟩)
      (fun x _ => ⟨1, by norm_num [I], by simp [L]⟩) (fun _ _ => by simp [L])
  have hx : (1 / 4 : ℝ) ∈ I := by norm_num [I]
  have hbound (i : Fin n) :
      (33 / 64 : ℝ) ≤ (∫ t in 0..(1 / 4), g i t) +
        (1 - 1 / 4) * L (1 / 4) ((∫ t in 0..(1 / 4), g i t) / (1 / 4)) := by
    have hnonneg := intervalIntegral.integral_nonneg (μ := volume)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (fun t ht => (hg i t ⟨ht.1, by linarith [ht.2]⟩).1)
    dsimp [L]
    linarith
  have hlower := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hbound i) (hγ i))
  rw [← Finset.sum_mul, hsum, one_mul, ← heq _ hx] at hlower
  norm_num at hlower
