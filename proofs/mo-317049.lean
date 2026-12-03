import OMAStatements.S_mo_317049
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-317049`

Proves the negative answer to the linear lower bound for the integral of `exp(-gromovProduct)`
along unit-speed paths in geodesic Gromov-hyperbolic spaces.

We construct a closed-form geodesic `δ`-hyperbolic metric on `ℝ × ℝ` (lifted to any universe `u`),
defined by
`dist (x₁, y₁) (x₂, y₂) = min_{h ≥ max y₁ y₂} (2 * h - y₁ - y₂ + exp (-h / 2) * |x₁ - x₂|)`.
The triangle inequality follows from `1 - s ≤ exp (-s)`, geodesicity follows from the 3-segment
vertical-horizontal-vertical path at optimal height `h*`, and Gromov hyperbolicity with
`δ = 4 * log 2 + 6` follows from the ultrametric bound `h*(p, r) ≤ max (h*(p, q)) (h*(q, r)) + 2 * log 2`.

Between `x = (0, 0)` and `y = (0, D)` (at distance `D`), the 1-Lipschitz path climbing to the
hypercycle `(4 * exp ((u + R) / 2), u)` for `u ∈ [0, D]` and returning to `(0, D)` achieves
`weightedPathInf x y ≤ (4 * R + 8) + (exp (-R) + 2 * exp (-R / 2)) * D`.
Choosing `R` so `exp (-R) + 2 * exp (-R / 2) ≤ A / 2` and `D` large refutes `A * D - B ≤ weightedPathInf x y`.
-/

open Set
open OMA.S_mo_317049 (IsGeodesic gromovProduct IsGromovHyperbolic weightedPathInf)

namespace OMA.S_mo_317049.ProofAux

universe u

private structure HypPlane : Type u where
  val : ULift.{u} (ℝ × ℝ)

private def HypPlane.x (p : HypPlane.{u}) : ℝ := p.val.down.1
private def HypPlane.y (p : HypPlane.{u}) : ℝ := p.val.down.2
private def HypPlane.mk' (x y : ℝ) : HypPlane.{u} := ⟨ULift.up (x, y)⟩

private lemma HypPlane.ext {p q : HypPlane.{u}} (hx : p.x = q.x) (hy : p.y = q.y) : p = q := by
  rcases p with ⟨⟨⟨x1, y1⟩⟩⟩
  rcases q with ⟨⟨⟨x2, y2⟩⟩⟩
  simp only [HypPlane.x, HypPlane.y] at hx hy
  subst hx
  subst hy
  rfl

private noncomputable def hstar (p q : HypPlane.{u}) : ℝ :=
  if |p.x - q.x| ≤ 4 * Real.exp (max p.y q.y / 2) then max p.y q.y
  else 2 * Real.log (|p.x - q.x| / 4)

private noncomputable def hcost (p q : HypPlane.{u}) (h : ℝ) : ℝ :=
  2 * h - p.y - q.y + Real.exp (-h / 2) * |p.x - q.x|

private noncomputable def hdist (p q : HypPlane.{u}) : ℝ :=
  hcost p q (hstar p q)

private lemma hstar_comm (p q : HypPlane.{u}) : hstar p q = hstar q p := by
  simp only [hstar, abs_sub_comm, max_comm]

private lemma hstar_ge_max (p q : HypPlane.{u}) : max p.y q.y ≤ hstar p q := by
  unfold hstar
  split_ifs with h
  · exact le_rfl
  · push Not at h
    have hexp : Real.exp (max p.y q.y / 2) < |p.x - q.x| / 4 := by linarith
    have hlog : max p.y q.y / 2 < Real.log (|p.x - q.x| / 4) :=
      (Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos (max p.y q.y / 2)])).mpr hexp
    linarith

private lemma hstar_exp_bound (p q : HypPlane.{u}) :
    Real.exp (-hstar p q / 2) * |p.x - q.x| ≤ 4 := by
  unfold hstar
  split_ifs with h
  · have hmul : Real.exp (-max p.y q.y / 2) * |p.x - q.x| ≤
        Real.exp (-max p.y q.y / 2) * (4 * Real.exp (max p.y q.y / 2)) :=
      mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
    have hcancel : Real.exp (-max p.y q.y / 2) * Real.exp (max p.y q.y / 2) = 1 := by
      rw [← Real.exp_add, show -max p.y q.y / 2 + max p.y q.y / 2 = 0 by ring, Real.exp_zero]
    linarith
  · push Not at h
    have hd_pos : 0 < |p.x - q.x| / 4 := by linarith [Real.exp_pos (max p.y q.y / 2)]
    have heq : Real.exp (-(2 * Real.log (|p.x - q.x| / 4)) / 2) * |p.x - q.x| = 4 := by
      have harg : -(2 * Real.log (|p.x - q.x| / 4)) / 2 = -Real.log (|p.x - q.x| / 4) := by ring
      rw [harg, Real.exp_neg, Real.exp_log hd_pos]
      have hne : |p.x - q.x| ≠ 0 := by linarith
      field_simp [hne]
    linarith

private lemma hdist_le_hcost (p q : HypPlane.{u}) {h : ℝ} (hh : max p.y q.y ≤ h) :
    hdist p q ≤ hcost p q h := by
  unfold hdist hcost hstar
  split_ifs with hcond
  · set m := max p.y q.y
    set s := (h - m) / 2
    have h1 : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
    have hexp_split : Real.exp (-h / 2) = Real.exp (-m / 2) * Real.exp (-s) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [s]
      ring
    have hdiff : Real.exp (-m / 2) - Real.exp (-h / 2) ≤ Real.exp (-m / 2) * s := by
      rw [hexp_split]
      have : Real.exp (-m / 2) * (1 - Real.exp (-s)) ≤ Real.exp (-m / 2) * s :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
      linarith
    have hprod : (Real.exp (-m / 2) - Real.exp (-h / 2)) * |p.x - q.x| ≤
        (Real.exp (-m / 2) * s) * (4 * Real.exp (m / 2)) := by
      have hs0 : 0 ≤ s := by dsimp only [s]; linarith
      have hnonneg : 0 ≤ Real.exp (-m / 2) * s := mul_nonneg (Real.exp_nonneg _) hs0
      calc
        (Real.exp (-m / 2) - Real.exp (-h / 2)) * |p.x - q.x|
            ≤ (Real.exp (-m / 2) * s) * |p.x - q.x| :=
              mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
        _ ≤ (Real.exp (-m / 2) * s) * (4 * Real.exp (m / 2)) :=
              mul_le_mul_of_nonneg_left hcond hnonneg
    have hcancel : Real.exp (-m / 2) * Real.exp (m / 2) = 1 := by
      rw [← Real.exp_add, show -m / 2 + m / 2 = 0 by ring, Real.exp_zero]
    have hrhs : (Real.exp (-m / 2) * s) * (4 * Real.exp (m / 2)) = 2 * (h - m) := by
      calc
        (Real.exp (-m / 2) * s) * (4 * Real.exp (m / 2))
            = 4 * s * (Real.exp (-m / 2) * Real.exp (m / 2)) := by ring
        _ = 4 * s := by rw [hcancel, mul_one]
        _ = 2 * (h - m) := by dsimp only [s]; ring
    linarith
  · push Not at hcond
    have hd_pos : 0 < |p.x - q.x| / 4 := by linarith [Real.exp_pos (max p.y q.y / 2)]
    set h0 := 2 * Real.log (|p.x - q.x| / 4)
    set s := (h - h0) / 2
    have h1 : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
    have he0 : Real.exp (-h0 / 2) * |p.x - q.x| = 4 := by
      have harg : -h0 / 2 = -Real.log (|p.x - q.x| / 4) := by dsimp only [h0]; ring
      rw [harg, Real.exp_neg, Real.exp_log hd_pos]
      have hne : |p.x - q.x| ≠ 0 := by linarith
      field_simp [hne]
    have heh : Real.exp (-h / 2) * |p.x - q.x| = 4 * Real.exp (-s) := by
      have hsplit : Real.exp (-h / 2) = Real.exp (-s) * Real.exp (-h0 / 2) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [s]
        ring
      rw [hsplit, mul_assoc, he0]
      ring
    rw [he0, heh]
    have hs_eq : 2 * (h - h0) = 4 * s := by dsimp only [s]; ring
    linarith

private lemma hdist_self (p : HypPlane.{u}) : hdist p p = 0 := by
  unfold hdist hcost hstar
  have h0 : (0 : ℝ) ≤ Real.exp (p.y / 2) := (Real.exp_pos _).le
  simp [h0]
  ring

private lemma hdist_comm (p q : HypPlane.{u}) : hdist p q = hdist q p := by
  unfold hdist hcost
  rw [hstar_comm, abs_sub_comm]
  ring

private lemma hdist_triangle (p q r : HypPlane.{u}) :
    hdist p r ≤ hdist p q + hdist q r := by
  let h1 := hstar p q
  let h2 := hstar q r
  let H := max h1 h2
  have hpq : max p.y q.y ≤ h1 := hstar_ge_max p q
  have hqr : max q.y r.y ≤ h2 := hstar_ge_max q r
  have hpr : max p.y r.y ≤ H := max_le ((le_max_left _ _).trans (hpq.trans (le_max_left _ _)))
    ((le_max_right _ _).trans (hqr.trans (le_max_right _ _)))
  have hle := hdist_le_hcost p r hpr
  have hexp1 : Real.exp (-H / 2) ≤ Real.exp (-h1 / 2) :=
    Real.exp_le_exp.mpr (by linarith [le_max_left h1 h2])
  have hexp2 : Real.exp (-H / 2) ≤ Real.exp (-h2 / 2) :=
    Real.exp_le_exp.mpr (by linarith [le_max_right h1 h2])
  have habs : |p.x - r.x| ≤ |p.x - q.x| + |q.x - r.x| := abs_sub_le p.x q.x r.x
  have hterm : Real.exp (-H / 2) * |p.x - r.x| ≤
      Real.exp (-h1 / 2) * |p.x - q.x| + Real.exp (-h2 / 2) * |q.x - r.x| := by
    calc
      Real.exp (-H / 2) * |p.x - r.x|
          ≤ Real.exp (-H / 2) * (|p.x - q.x| + |q.x - r.x|) :=
            mul_le_mul_of_nonneg_left habs (Real.exp_nonneg _)
      _ = Real.exp (-H / 2) * |p.x - q.x| + Real.exp (-H / 2) * |q.x - r.x| := by ring
      _ ≤ Real.exp (-h1 / 2) * |p.x - q.x| + Real.exp (-h2 / 2) * |q.x - r.x| :=
            add_le_add (mul_le_mul_of_nonneg_right hexp1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hexp2 (abs_nonneg _))
  have hlin : 2 * H - p.y - r.y ≤ (2 * h1 - p.y - q.y) + (2 * h2 - q.y - r.y) := by
    have hqy1 : q.y ≤ h1 := (le_max_right _ _).trans hpq
    have hqy2 : q.y ≤ h2 := (le_max_left _ _).trans hqr
    rcases le_total h1 h2 with h12 | h21
    · have : H = h2 := max_eq_right h12; linarith
    · have : H = h1 := max_eq_left h21; linarith
  unfold hdist hcost at hle ⊢
  linarith

private lemma hdist_eq_zero {p q : HypPlane.{u}} (h : hdist p q = 0) : p = q := by
  have hm := hstar_ge_max p q
  have hnonneg1 : 0 ≤ 2 * hstar p q - p.y - q.y := by
    linarith [le_max_left p.y q.y, le_max_right p.y q.y]
  have hnonneg2 : 0 ≤ Real.exp (-hstar p q / 2) * |p.x - q.x| :=
    mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)
  have h1 : 2 * hstar p q - p.y - q.y = 0 := by unfold hdist hcost at h; linarith
  have h2 : Real.exp (-hstar p q / 2) * |p.x - q.x| = 0 := by unfold hdist hcost at h; linarith
  have hy : p.y = q.y := by
    linarith [le_max_left p.y q.y, le_max_right p.y q.y]
  have hx : p.x = q.x := by
    rcases mul_eq_zero.mp h2 with he | ha
    · exact absurd he (ne_of_gt (Real.exp_pos _))
    · exact sub_eq_zero.mp (abs_eq_zero.mp ha)
  exact HypPlane.ext hx hy

private noncomputable instance : MetricSpace (HypPlane.{u}) where
  dist := hdist
  dist_self := hdist_self
  dist_comm := hdist_comm
  dist_triangle := hdist_triangle
  eq_of_dist_eq_zero := hdist_eq_zero

private lemma dist_eq_hdist (p q : HypPlane.{u}) : dist p q = hdist p q := rfl

private lemma dist_ge_abs_y (p q : HypPlane.{u}) : |p.y - q.y| ≤ dist p q := by
  rw [dist_eq_hdist, hdist, hcost]
  have hm := hstar_ge_max p q
  have hterm : 0 ≤ Real.exp (-hstar p q / 2) * |p.x - q.x| :=
    mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith [le_max_left p.y q.y, le_max_right p.y q.y]

private lemma hyp_isGeodesic : IsGeodesic (HypPlane.{u}) := by
  intro p q
  let h := hstar p q
  have hp : p.y ≤ h := (le_max_left p.y q.y).trans (hstar_ge_max p q)
  have hq : q.y ≤ h := (le_max_right p.y q.y).trans (hstar_ge_max p q)
  let L1 : ℝ := h - p.y
  let L2 : ℝ := Real.exp (-h / 2) * |p.x - q.x|
  let L3 : ℝ := h - q.y
  have hL1 : 0 ≤ L1 := by dsimp only [L1]; linarith
  have hL2 : 0 ≤ L2 := mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)
  have hL3 : 0 ≤ L3 := by dsimp only [L3]; linarith
  have hD : dist p q = L1 + L2 + L3 := by
    rw [dist_eq_hdist, hdist, hcost]
    dsimp only [L1, L2, L3, h]
    ring
  let γ : ℝ → HypPlane.{u} := fun t =>
    if t ≤ L1 then HypPlane.mk' p.x (p.y + t)
    else if t ≤ L1 + L2 then
      HypPlane.mk' (p.x + if L2 = 0 then 0 else ((t - L1) / L2) * (q.x - p.x)) h
    else HypPlane.mk' q.x (h - (t - L1 - L2))
  have hγ0 : γ 0 = p := by
    dsimp only [γ]
    rw [if_pos hL1]
    exact HypPlane.ext rfl (by simp [HypPlane.mk', HypPlane.y])
  have hγL1 : γ L1 = HypPlane.mk' p.x h := by
    dsimp only [γ]
    rw [if_pos le_rfl]
    exact HypPlane.ext rfl (by dsimp only [HypPlane.mk', HypPlane.y, L1]; ring)
  have hγL12 : γ (L1 + L2) = HypPlane.mk' q.x h := by
    dsimp only [γ]
    by_cases hL20 : L2 = 0
    · rw [hL20, add_zero, if_pos le_rfl]
      have hxeq : p.x = q.x := by
        dsimp only [L2] at hL20
        rcases mul_eq_zero.mp hL20 with he | ha
        · exact absurd he (ne_of_gt (Real.exp_pos _))
        · exact sub_eq_zero.mp (abs_eq_zero.mp ha)
      exact HypPlane.ext hxeq
        (by dsimp only [HypPlane.mk', HypPlane.y, L1]; ring)
    · have hL2_pos : 0 < L2 := lt_of_le_of_ne hL2 (Ne.symm hL20)
      have hlt : ¬ L1 + L2 ≤ L1 := by linarith
      rw [if_neg hlt, if_pos le_rfl, if_neg hL20]
      exact HypPlane.ext (by
        dsimp only [HypPlane.mk', HypPlane.x]
        have : (L1 + L2 - L1) / L2 = 1 := by field_simp [hL20]; ring
        rw [this]; ring) rfl
  have hγD : γ (dist p q) = q := by
    rw [hD]
    by_cases hL30 : L3 = 0
    · rw [hL30, add_zero, hγL12]
      exact HypPlane.ext rfl (by dsimp only [HypPlane.mk', HypPlane.y, L3] at hL30 ⊢; linarith)
    · have hL3_pos : 0 < L3 := lt_of_le_of_ne hL3 (Ne.symm hL30)
      have h1 : ¬ L1 + L2 + L3 ≤ L1 := by linarith
      have h2 : ¬ L1 + L2 + L3 ≤ L1 + L2 := by linarith
      dsimp only [γ]
      rw [if_neg h1, if_neg h2]
      exact HypPlane.ext rfl (by dsimp only [HypPlane.mk', HypPlane.y, L3]; ring)
  have hseg1 : ∀ s t, 0 ≤ s → s ≤ t → t ≤ L1 → dist (γ s) (γ t) ≤ t - s := by
    intro s t _ hst ht
    have hs : s ≤ L1 := hst.trans ht
    dsimp only [γ]
    rw [if_pos hs, if_pos ht, dist_eq_hdist]
    have hmax : max (p.y + s) (p.y + t) ≤ p.y + t := max_le (by linarith) le_rfl
    calc
      hdist (HypPlane.mk' p.x (p.y + s)) (HypPlane.mk' p.x (p.y + t))
          ≤ hcost (HypPlane.mk' p.x (p.y + s)) (HypPlane.mk' p.x (p.y + t)) (p.y + t) :=
            hdist_le_hcost _ _ hmax
      _ = t - s := by simp [hcost, HypPlane.mk', HypPlane.x, HypPlane.y]; ring
  have hseg2 : ∀ s t, L1 ≤ s → s ≤ t → t ≤ L1 + L2 → dist (γ s) (γ t) ≤ t - s := by
    intro s t hs hst ht
    by_cases hL20 : L2 = 0
    · have heq : s = t := by linarith
      subst heq
      simp
    · have hform : ∀ u, L1 ≤ u → u ≤ L1 + L2 →
          γ u = HypPlane.mk' (p.x + ((u - L1) / L2) * (q.x - p.x)) h := by
        intro u hu1 hu2
        by_cases hu : u = L1
        · subst hu
          rw [hγL1]
          exact HypPlane.ext (by simp [HypPlane.mk', HypPlane.x]) rfl
        · have hgt : ¬ u ≤ L1 := not_le.mpr (lt_of_le_of_ne hu1 (Ne.symm hu))
          dsimp only [γ]
          rw [if_neg hgt, if_pos hu2, if_neg hL20]
      rw [hform s hs (hst.trans ht), hform t (hs.trans hst) ht, dist_eq_hdist]
      have hle := hdist_le_hcost (HypPlane.mk' (p.x + ((s - L1) / L2) * (q.x - p.x)) h)
        (HypPlane.mk' (p.x + ((t - L1) / L2) * (q.x - p.x)) h)
        (by dsimp only [HypPlane.mk', HypPlane.y]; exact max_le le_rfl le_rfl)
      refine hle.trans_eq ?_
      change 2 * h - h - h + Real.exp (-h / 2) *
          |(p.x + (s - L1) / L2 * (q.x - p.x)) - (p.x + (t - L1) / L2 * (q.x - p.x))| = t - s
      have hsub : (p.x + (s - L1) / L2 * (q.x - p.x)) - (p.x + (t - L1) / L2 * (q.x - p.x)) =
          -((t - s) / L2) * (q.x - p.x) := by ring
      rw [hsub, abs_mul, abs_neg, abs_of_nonneg (div_nonneg (by linarith) hL2),
        abs_sub_comm q.x p.x]
      have hL2_pos : 0 < L2 := lt_of_le_of_ne hL2 (Ne.symm hL20)
      have hcalc : Real.exp (-h / 2) * ((t - s) / L2 * |p.x - q.x|) = t - s := by
        have : Real.exp (-h / 2) * |p.x - q.x| = L2 := rfl
        calc
          Real.exp (-h / 2) * ((t - s) / L2 * |p.x - q.x|)
              = (t - s) / L2 * (Real.exp (-h / 2) * |p.x - q.x|) := by ring
          _ = (t - s) / L2 * L2 := by rw [this]
          _ = t - s := div_mul_cancel₀ _ hL20
      linarith
  have hseg3 : ∀ s t, L1 + L2 ≤ s → s ≤ t → t ≤ L1 + L2 + L3 → dist (γ s) (γ t) ≤ t - s := by
    intro s t hs hst ht
    have hform : ∀ u, L1 + L2 ≤ u → u ≤ L1 + L2 + L3 →
        γ u = HypPlane.mk' q.x (h - (u - L1 - L2)) := by
      intro u hu1 hu2
      by_cases hu : u = L1 + L2
      · subst hu
        rw [hγL12]
        exact HypPlane.ext rfl (by simp [HypPlane.mk', HypPlane.y])
      · have hlt2 : L1 + L2 < u := lt_of_le_of_ne hu1 (Ne.symm hu)
        have hgt1 : ¬ u ≤ L1 := by linarith
        have hgt2 : ¬ u ≤ L1 + L2 := not_le.mpr hlt2
        dsimp only [γ]
        rw [if_neg hgt1, if_neg hgt2]
    rw [hform s hs (hst.trans ht), hform t (hs.trans hst) ht, dist_eq_hdist]
    have hmax : max (h - (s - L1 - L2)) (h - (t - L1 - L2)) ≤ h - (s - L1 - L2) :=
      max_le le_rfl (by linarith)
    calc
      hdist (HypPlane.mk' q.x (h - (s - L1 - L2))) (HypPlane.mk' q.x (h - (t - L1 - L2)))
          ≤ hcost (HypPlane.mk' q.x (h - (s - L1 - L2))) (HypPlane.mk' q.x (h - (t - L1 - L2)))
              (h - (s - L1 - L2)) := hdist_le_hcost _ _ hmax
      _ = t - s := by simp [hcost, HypPlane.mk', HypPlane.x, HypPlane.y]; ring
  have hlip : ∀ s t, 0 ≤ s → s ≤ t → t ≤ dist p q → dist (γ s) (γ t) ≤ t - s := by
    intro s t hs hst ht
    rw [hD] at ht
    by_cases hs1 : s ≤ L1
    · by_cases ht1 : t ≤ L1
      · exact hseg1 s t hs hst ht1
      · push Not at ht1
        by_cases ht2 : t ≤ L1 + L2
        · calc
            dist (γ s) (γ t) ≤ dist (γ s) (γ L1) + dist (γ L1) (γ t) := dist_triangle _ _ _
            _ ≤ (L1 - s) + (t - L1) := add_le_add (hseg1 s L1 hs hs1 le_rfl) (hseg2 L1 t le_rfl ht1.le ht2)
            _ = t - s := by ring
        · push Not at ht2
          calc
            dist (γ s) (γ t) ≤ dist (γ s) (γ L1) + dist (γ L1) (γ (L1 + L2)) +
                dist (γ (L1 + L2)) (γ t) :=
              (dist_triangle _ (γ (L1 + L2)) _).trans (add_le_add (dist_triangle _ (γ L1) _) le_rfl)
            _ ≤ (L1 - s) + ((L1 + L2) - L1) + (t - (L1 + L2)) :=
              add_le_add (add_le_add (hseg1 s L1 hs hs1 le_rfl) (hseg2 L1 (L1 + L2) le_rfl (by linarith) le_rfl))
                (hseg3 (L1 + L2) t le_rfl ht2.le ht)
            _ = t - s := by ring
    · push Not at hs1
      by_cases hs2 : s ≤ L1 + L2
      · by_cases ht2 : t ≤ L1 + L2
        · exact hseg2 s t hs1.le hst ht2
        · push Not at ht2
          calc
            dist (γ s) (γ t) ≤ dist (γ s) (γ (L1 + L2)) + dist (γ (L1 + L2)) (γ t) :=
              dist_triangle _ _ _
            _ ≤ ((L1 + L2) - s) + (t - (L1 + L2)) :=
              add_le_add (hseg2 s (L1 + L2) hs1.le hs2 le_rfl) (hseg3 (L1 + L2) t le_rfl ht2.le ht)
            _ = t - s := by ring
      · push Not at hs2
        exact hseg3 s t hs2.le hst ht
  refine ⟨γ, hγ0, hγD, fun s hs t ht => ?_⟩
  rcases le_total s t with hst | hts
  · have hupper := hlip s t hs.1 hst ht.2
    have hlower : t - s ≤ dist (γ s) (γ t) := by
      have h1 := hlip 0 s le_rfl hs.1 hs.2
      have h2 := hlip t (dist p q) ht.1 ht.2 le_rfl
      have htri : dist (γ 0) (γ (dist p q)) ≤ dist (γ 0) (γ s) + dist (γ s) (γ t) +
          dist (γ t) (γ (dist p q)) :=
        (dist_triangle _ (γ t) _).trans (add_le_add (dist_triangle _ (γ s) _) le_rfl)
      have htri_lhs : dist (γ 0) (γ (dist p q)) = dist p q := by rw [hγ0, hγD]
      rw [htri_lhs] at htri
      linarith
    rw [abs_of_nonpos (by linarith : s - t ≤ 0)]
    linarith
  · rw [dist_comm, abs_of_nonneg (by linarith : 0 ≤ s - t)]
    have hupper := hlip t s ht.1 hts hs.2
    have hlower : s - t ≤ dist (γ t) (γ s) := by
      have h1 := hlip 0 t le_rfl ht.1 ht.2
      have h2 := hlip s (dist p q) hs.1 hs.2 le_rfl
      have htri : dist (γ 0) (γ (dist p q)) ≤ dist (γ 0) (γ t) + dist (γ t) (γ s) +
          dist (γ s) (γ (dist p q)) :=
        (dist_triangle _ (γ s) _).trans (add_le_add (dist_triangle _ (γ t) _) le_rfl)
      have htri_lhs : dist (γ 0) (γ (dist p q)) = dist p q := by rw [hγ0, hγD]
      rw [htri_lhs] at htri
      linarith
    linarith

private lemma hstar_ultra (p q r : HypPlane.{u}) :
    hstar p r ≤ max (hstar p q) (hstar q r) + 2 * Real.log 2 := by
  have hlog2 : 0 ≤ 2 * Real.log 2 := by
    have : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  set M := max (hstar p q) (hstar q r)
  unfold hstar
  split_ifs with h
  · have hp : p.y ≤ M := (le_max_left p.y q.y).trans ((hstar_ge_max p q).trans (le_max_left _ _))
    have hr : r.y ≤ M := (le_max_right q.y r.y).trans ((hstar_ge_max q r).trans (le_max_right _ _))
    linarith [max_le hp hr]
  · push Not at h
    have hdx1 : |p.x - q.x| ≤ 4 * Real.exp (hstar p q / 2) := by
      have hb := hstar_exp_bound p q
      have hmul := mul_le_mul_of_nonneg_left hb (Real.exp_nonneg (hstar p q / 2))
      have hcancel : Real.exp (hstar p q / 2) * Real.exp (-hstar p q / 2) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      rw [← mul_assoc, hcancel, one_mul] at hmul
      linarith
    have hdx2 : |q.x - r.x| ≤ 4 * Real.exp (hstar q r / 2) := by
      have hb := hstar_exp_bound q r
      have hmul := mul_le_mul_of_nonneg_left hb (Real.exp_nonneg (hstar q r / 2))
      have hcancel : Real.exp (hstar q r / 2) * Real.exp (-hstar q r / 2) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      rw [← mul_assoc, hcancel, one_mul] at hmul
      linarith
    have hdx : |p.x - r.x| ≤ 8 * Real.exp (M / 2) := by
      have he1 : Real.exp (hstar p q / 2) ≤ Real.exp (M / 2) :=
        Real.exp_le_exp.mpr (by linarith [le_max_left (hstar p q) (hstar q r)])
      have he2 : Real.exp (hstar q r / 2) ≤ Real.exp (M / 2) :=
        Real.exp_le_exp.mpr (by linarith [le_max_right (hstar p q) (hstar q r)])
      linarith [abs_sub_le p.x q.x r.x]
    have hdiv : |p.x - r.x| / 4 ≤ Real.exp ((M + 2 * Real.log 2) / 2) := by
      have heq : Real.exp ((M + 2 * Real.log 2) / 2) = 2 * Real.exp (M / 2) := by
        have harg : (M + 2 * Real.log 2) / 2 = M / 2 + Real.log 2 := by ring
        rw [harg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        ring
      linarith
    have hd_pos : 0 < |p.x - r.x| / 4 := by linarith [Real.exp_pos (max p.y r.y / 2)]
    have hlog : Real.log (|p.x - r.x| / 4) ≤ (M + 2 * Real.log 2) / 2 :=
      (Real.log_le_iff_le_exp hd_pos).mpr hdiv
    linarith

private lemma hyp_isGromovHyperbolic : IsGromovHyperbolic (HypPlane.{u}) := by
  let C : ℝ := 2 * Real.log 2
  have hC : 0 ≤ C := by
    have : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    dsimp only [C]; linarith
  refine ⟨2 * C + 6, by linarith, fun o x y z => ?_⟩
  have h4pt : hstar o y + hstar x z ≤
      max (hstar o x + hstar y z) (hstar o z + hstar x y) + 2 * C := by
    set a := hstar o y
    set b := hstar x z
    set c := hstar o x
    set d := hstar y z
    set e := hstar o z
    set f := hstar x y
    have ha1 : a ≤ max c f + C := hstar_ultra o x y
    have ha2 : a ≤ max e d + C := by simpa only [hstar_comm z y] using hstar_ultra o z y
    have hb1 : b ≤ max c e + C := by simpa only [hstar_comm x o] using hstar_ultra x o z
    have hb2 : b ≤ max f d + C := hstar_ultra x y z
    rcases le_total f c with hfc | hcf
    · have ha_c : a ≤ c + C := by simpa only [max_eq_left hfc] using ha1
      rcases le_total f d with hfd | hdf
      · have hb_d : b ≤ d + C := by simpa only [max_eq_right hfd] using hb2
        linarith [le_max_left (c + d) (e + f)]
      · have hb_f : b ≤ f + C := by simpa only [max_eq_left hdf] using hb2
        rcases le_total d e with hde | hed
        · have ha_e : a ≤ e + C := by simpa only [max_eq_left hde] using ha2
          linarith [le_max_right (c + d) (e + f)]
        · have ha_d : a ≤ d + C := by simpa only [max_eq_right hed] using ha2
          have hec : e ≤ c := hed.trans (hdf.trans hfc)
          have hb_c : b ≤ c + C := by simpa only [max_eq_left hec] using hb1
          linarith [le_max_left (c + d) (e + f)]
    · have ha_f : a ≤ f + C := by simpa only [max_eq_right hcf] using ha1
      rcases le_total c e with hce | hec
      · have hb_e : b ≤ e + C := by simpa only [max_eq_right hce] using hb1
        linarith [le_max_right (c + d) (e + f)]
      · have hb_c : b ≤ c + C := by simpa only [max_eq_left hec] using hb1
        rcases le_total e d with hed | hde
        · have ha_d : a ≤ d + C := by simpa only [max_eq_right hed] using ha2
          linarith [le_max_left (c + d) (e + f)]
        · have ha_e : a ≤ e + C := by simpa only [max_eq_left hde] using ha2
          have hdf : d ≤ f := hde.trans (hec.trans hcf)
          have hb_f : b ≤ f + C := by simpa only [max_eq_left hdf] using hb2
          linarith [le_max_right (c + d) (e + f)]
  have hlo : ∀ p q : HypPlane.{u}, 2 * hstar p q - p.y - q.y ≤ dist p q := by
    intro p q
    rw [dist_eq_hdist, hdist, hcost]
    linarith [mul_nonneg (Real.exp_nonneg (-hstar p q / 2)) (abs_nonneg (p.x - q.x))]
  have hhi : ∀ p q : HypPlane.{u}, dist p q ≤ 2 * hstar p q - p.y - q.y + 4 := by
    intro p q
    rw [dist_eq_hdist, hdist, hcost]
    linarith [hstar_exp_bound p q]
  have hgp1 : gromovProduct o x y ≤ hstar o x + hstar o y - hstar x y - o.y + 4 := by
    unfold gromovProduct
    linarith [hhi o x, hhi o y, hlo x y]
  have hgp2 : gromovProduct o y z ≤ hstar o y + hstar o z - hstar y z - o.y + 4 := by
    unfold gromovProduct
    linarith [hhi o y, hhi o z, hlo y z]
  have hgp3 : hstar o x + hstar o z - hstar x z - o.y - 2 ≤ gromovProduct o x z := by
    unfold gromovProduct
    linarith [hlo o x, hlo o z, hhi x z]
  rcases le_total (hstar o x + hstar y z) (hstar o z + hstar x y) with hcase | hcase
  · have hbound : hstar o y + hstar x z ≤ hstar o z + hstar x y + 2 * C := by
      simpa only [max_eq_right hcase] using h4pt
    linarith [min_le_left (gromovProduct o x y) (gromovProduct o y z)]
  · have hbound : hstar o y + hstar x z ≤ hstar o x + hstar y z + 2 * C := by
      simpa only [max_eq_left hcase] using h4pt
    linarith [min_le_right (gromovProduct o x y) (gromovProduct o y z)]

private lemma weightedPathInf_upper (R D : ℝ) (hR : 0 < R) (hD : 0 < D) :
    weightedPathInf (HypPlane.mk'.{u} 0 0) (HypPlane.mk'.{u} 0 D) ≤
      (4 * R + 8) + (Real.exp (-R) + 2 * Real.exp (-R / 2)) * D := by
  let x : HypPlane.{u} := HypPlane.mk' 0 0
  let y : HypPlane.{u} := HypPlane.mk' 0 D
  let p1 : HypPlane.{u} := HypPlane.mk' (4 * Real.exp (R / 2)) 0
  let p2 : HypPlane.{u} := HypPlane.mk' (4 * Real.exp ((D + R) / 2)) D
  have hdx1 : dist x p1 = 2 * R + 4 := by
    rw [dist_eq_hdist, hdist, hcost, hstar]
    simp only [x, p1, HypPlane.mk', HypPlane.x, HypPlane.y, zero_sub, abs_neg, max_self]
    have hpos : 0 < 4 * Real.exp (R / 2) := by positivity
    rw [abs_of_pos hpos]
    have hgt : ¬ 4 * Real.exp (R / 2) ≤ 4 * Real.exp (0 / 2) := by
      push Not
      have : Real.exp (0 / 2) < Real.exp (R / 2) := Real.exp_lt_exp.mpr (by linarith)
      linarith
    rw [if_neg hgt]
    have hlog : Real.log (4 * Real.exp (R / 2) / 4) = R / 2 := by
      have : 4 * Real.exp (R / 2) / 4 = Real.exp (R / 2) := by ring
      rw [this, Real.log_exp]
    rw [hlog]
    have harg : -(2 * (R / 2)) / 2 = -(R / 2) := by ring
    rw [harg]
    have hcancel : Real.exp (-(R / 2)) * Real.exp (R / 2) = 1 := by
      rw [← Real.exp_add]; norm_num
    linarith
  have hdx2 : dist p2 y = 2 * R + 4 := by
    rw [dist_eq_hdist, hdist, hcost, hstar]
    simp only [p2, y, HypPlane.mk', HypPlane.x, HypPlane.y, sub_zero, max_self]
    have hpos : 0 < 4 * Real.exp ((D + R) / 2) := by positivity
    rw [abs_of_pos hpos]
    have hgt : ¬ 4 * Real.exp ((D + R) / 2) ≤ 4 * Real.exp (D / 2) := by
      push Not
      have : Real.exp (D / 2) < Real.exp ((D + R) / 2) := Real.exp_lt_exp.mpr (by linarith)
      linarith
    rw [if_neg hgt]
    have hlog : Real.log (4 * Real.exp ((D + R) / 2) / 4) = (D + R) / 2 := by
      have : 4 * Real.exp ((D + R) / 2) / 4 = Real.exp ((D + R) / 2) := by ring
      rw [this, Real.log_exp]
    rw [hlog]
    have harg : -(2 * ((D + R) / 2)) / 2 = -((D + R) / 2) := by ring
    rw [harg]
    have hcancel : Real.exp (-((D + R) / 2)) * Real.exp ((D + R) / 2) = 1 := by
      rw [← Real.exp_add]; norm_num
    linarith
  have hdxy : dist x y = D := by
    rw [dist_eq_hdist, hdist, hcost, hstar]
    simp only [x, y, HypPlane.mk', HypPlane.x, HypPlane.y, sub_self, abs_zero, mul_zero, add_zero]
    have hle : (0 : ℝ) ≤ 4 * Real.exp (max 0 D / 2) := by positivity
    rw [if_pos hle, max_eq_right hD.le]
    ring
  obtain ⟨γ1, hγ1_0, hγ1_end, hγ1_iso⟩ := hyp_isGeodesic x p1
  obtain ⟨γ3, hγ3_0, hγ3_end, hγ3_iso⟩ := hyp_isGeodesic p2 y
  rw [hdx1] at hγ1_end hγ1_iso
  rw [hdx2] at hγ3_end hγ3_iso
  let c : ℝ := 1 + 2 * Real.exp (R / 2)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  let T1 : ℝ := 2 * R + 4
  let T2 : ℝ := c * D
  let T3 : ℝ := 2 * R + 4
  let T : ℝ := T1 + T2 + T3
  have hT1 : 0 ≤ T1 := by dsimp only [T1]; linarith
  have hT2 : 0 ≤ T2 := by dsimp only [T2]; positivity
  have hT3 : 0 ≤ T3 := by dsimp only [T3]; linarith
  have hT : 0 ≤ T := by dsimp only [T]; linarith
  let mid : ℝ → HypPlane.{u} := fun u => HypPlane.mk' (4 * Real.exp ((u + R) / 2)) u
  have hmid_lip : ∀ u1 u2, u1 ≤ u2 → dist (mid u1) (mid u2) ≤ c * (u2 - u1) := by
    intro u1 u2 hu
    rw [dist_eq_hdist]
    have hmax : max u1 u2 ≤ u2 := max_le hu le_rfl
    have hle := hdist_le_hcost (mid u1) (mid u2) hmax
    refine hle.trans ?_
    simp only [hcost, mid, HypPlane.mk', HypPlane.x, HypPlane.y]
    have hexp_le : Real.exp ((u1 + R) / 2) ≤ Real.exp ((u2 + R) / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have habs : |4 * Real.exp ((u1 + R) / 2) - 4 * Real.exp ((u2 + R) / 2)| =
        4 * (Real.exp ((u2 + R) / 2) - Real.exp ((u1 + R) / 2)) := by
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [habs]
    have hfactor : Real.exp (-u2 / 2) * (4 * (Real.exp ((u2 + R) / 2) - Real.exp ((u1 + R) / 2))) =
        4 * Real.exp (R / 2) * (1 - Real.exp (-(u2 - u1) / 2)) := by
      have ha : Real.exp (-u2 / 2) * Real.exp ((u2 + R) / 2) = Real.exp (R / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hb : Real.exp (-u2 / 2) * Real.exp ((u1 + R) / 2) =
          Real.exp (R / 2) * Real.exp (-(u2 - u1) / 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      linarith
    rw [hfactor]
    have hlin : 1 - Real.exp (-(u2 - u1) / 2) ≤ (u2 - u1) / 2 := by
      linarith [Real.add_one_le_exp (-(u2 - u1) / 2)]
    have hmul := mul_le_mul_of_nonneg_left hlin (by positivity : (0 : ℝ) ≤ 4 * Real.exp (R / 2))
    dsimp only [c]
    linarith
  let path : ℝ → HypPlane.{u} := fun t =>
    if t ≤ T1 then γ1 t
    else if t ≤ T1 + T2 then mid ((t - T1) / c)
    else γ3 (t - (T1 + T2))
  have hp0 : path 0 = x := by
    dsimp only [path]
    rw [if_pos hT1, hγ1_0]
  have hpT1 : path T1 = p1 := by
    dsimp only [path]
    rw [if_pos le_rfl, hγ1_end]
  have hpT12 : path (T1 + T2) = p2 := by
    dsimp only [path]
    have hgt : ¬ T1 + T2 ≤ T1 := by
      dsimp only [T2]; linarith [mul_pos hc_pos hD]
    rw [if_neg hgt, if_pos le_rfl]
    have hdiv : (T1 + T2 - T1) / c = D := by
      dsimp only [T2]; field_simp [ne_of_gt hc_pos]; ring
    rw [hdiv]
  have hpT : path T = y := by
    dsimp only [path]
    have h1 : ¬ T ≤ T1 := by dsimp only [T, T2, T3]; linarith
    have h2 : ¬ T ≤ T1 + T2 := by dsimp only [T, T3]; linarith
    rw [if_neg h1, if_neg h2]
    have hsub : T - (T1 + T2) = 2 * R + 4 := by dsimp only [T, T3]; ring
    rw [hsub, hγ3_end]
  have hmid0 : mid 0 = p1 := by
    simp only [mid, p1, zero_add]
  have hmidD : mid D = p2 := rfl
  have hpath_lip_le : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → dist (path s) (path t) ≤ t - s := by
    have hs1 : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T1 → dist (path s) (path t) ≤ t - s := by
      intro s t hs hst ht
      dsimp only [path]
      rw [if_pos (hst.trans ht), if_pos ht, hγ1_iso s ⟨hs, hst.trans ht⟩ t ⟨hs.trans hst, ht⟩,
        abs_of_nonpos (by linarith)]
      linarith
    have hs2 : ∀ s t, T1 ≤ s → s ≤ t → t ≤ T1 + T2 → dist (path s) (path t) ≤ t - s := by
      intro s t hs hst ht
      have hform : ∀ u, T1 ≤ u → u ≤ T1 + T2 → path u = mid ((u - T1) / c) := by
        intro u hu1 hu2
        by_cases hu : u = T1
        · subst hu; rw [hpT1, sub_self, zero_div, hmid0]
        · have hgt : ¬ u ≤ T1 := not_le.mpr (lt_of_le_of_ne hu1 (Ne.symm hu))
          dsimp only [path]; rw [if_neg hgt, if_pos hu2]
      rw [hform s hs (hst.trans ht), hform t (hs.trans hst) ht]
      have hdiv : (s - T1) / c ≤ (t - T1) / c := div_le_div_of_nonneg_right (by linarith) hc_pos.le
      calc
        dist (mid ((s - T1) / c)) (mid ((t - T1) / c))
            ≤ c * ((t - T1) / c - (s - T1) / c) := hmid_lip _ _ hdiv
        _ = t - s := by field_simp [ne_of_gt hc_pos]; ring
    have hs3 : ∀ s t, T1 + T2 ≤ s → s ≤ t → t ≤ T → dist (path s) (path t) ≤ t - s := by
      intro s t hs hst ht
      have hform : ∀ u, T1 + T2 ≤ u → u ≤ T → path u = γ3 (u - (T1 + T2)) := by
        intro u hu1 hu2
        by_cases hu : u = T1 + T2
        · subst hu; rw [hpT12, sub_self, hγ3_0]
        · have hgt1 : ¬ u ≤ T1 := by dsimp only [T2] at hu1; linarith [mul_pos hc_pos hD]
          have hgt2 : ¬ u ≤ T1 + T2 := not_le.mpr (lt_of_le_of_ne hu1 (Ne.symm hu))
          dsimp only [path]; rw [if_neg hgt1, if_neg hgt2]
      rw [hform s hs (hst.trans ht), hform t (hs.trans hst) ht]
      have hsb : s - (T1 + T2) ∈ Icc 0 (2 * R + 4) := ⟨by linarith, by dsimp only [T, T3] at ht; linarith⟩
      have htb : t - (T1 + T2) ∈ Icc 0 (2 * R + 4) := ⟨by linarith, by dsimp only [T, T3] at ht; linarith⟩
      rw [hγ3_iso _ hsb _ htb, abs_of_nonpos (by linarith)]
      linarith
    intro s t hs hst ht
    by_cases h1 : s ≤ T1
    · by_cases ht1 : t ≤ T1
      · exact hs1 s t hs hst ht1
      · push Not at ht1
        by_cases ht2 : t ≤ T1 + T2
        · calc
            dist (path s) (path t) ≤ dist (path s) (path T1) + dist (path T1) (path t) :=
              dist_triangle _ _ _
            _ ≤ (T1 - s) + (t - T1) := add_le_add (hs1 s T1 hs h1 le_rfl) (hs2 T1 t le_rfl ht1.le ht2)
            _ = t - s := by ring
        · push Not at ht2
          calc
            dist (path s) (path t) ≤ dist (path s) (path T1) + dist (path T1) (path (T1 + T2)) +
                dist (path (T1 + T2)) (path t) :=
              (dist_triangle _ (path (T1 + T2)) _).trans (add_le_add (dist_triangle _ (path T1) _) le_rfl)
            _ ≤ (T1 - s) + ((T1 + T2) - T1) + (t - (T1 + T2)) :=
              add_le_add (add_le_add (hs1 s T1 hs h1 le_rfl) (hs2 T1 (T1 + T2) le_rfl (by linarith) le_rfl))
                (hs3 (T1 + T2) t le_rfl ht2.le ht)
            _ = t - s := by ring
    · push Not at h1
      by_cases h2 : s ≤ T1 + T2
      · by_cases ht2 : t ≤ T1 + T2
        · exact hs2 s t h1.le hst ht2
        · push Not at ht2
          calc
            dist (path s) (path t) ≤ dist (path s) (path (T1 + T2)) + dist (path (T1 + T2)) (path t) :=
              dist_triangle _ _ _
            _ ≤ ((T1 + T2) - s) + (t - (T1 + T2)) :=
              add_le_add (hs2 s (T1 + T2) h1.le h2 le_rfl) (hs3 (T1 + T2) t le_rfl ht2.le ht)
            _ = t - s := by ring
      · push Not at h2
        exact hs3 s t h2.le hst ht
  have hlip : LipschitzOnWith 1 path (Icc 0 T) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs t ht
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rcases le_total s t with hst | hts
    · rw [abs_of_nonpos (by linarith)]
      linarith [hpath_lip_le s t hs.1 hst ht.2]
    · rw [dist_comm, abs_of_nonneg (by linarith)]
      linarith [hpath_lip_le t s ht.1 hts hs.2]
  have hgp_nonneg : ∀ o : HypPlane.{u}, 0 ≤ gromovProduct o x y := by
    intro o
    unfold gromovProduct
    have htri : dist x y ≤ dist x o + dist o y := dist_triangle x o y
    rw [dist_comm x o] at htri
    linarith
  have hgp_mid : ∀ t ∈ Icc T1 (T1 + T2), R ≤ gromovProduct (path t) x y := by
    intro t ht
    have hpt : path t = mid ((t - T1) / c) := by
      by_cases hteq : t = T1
      · subst hteq; rw [hpT1, sub_self, zero_div, hmid0]
      · have hgt : ¬ t ≤ T1 := not_le.mpr (lt_of_le_of_ne ht.1 (Ne.symm hteq))
        dsimp only [path]; rw [if_neg hgt, if_pos ht.2]
    rw [hpt]
    set u := (t - T1) / c
    have hu0 : 0 ≤ u := div_nonneg (by linarith [ht.1]) hc_pos.le
    have huD : u ≤ D := by
      dsimp only [u]
      rw [div_le_iff₀ hc_pos]
      dsimp only [T2] at ht
      linarith [ht.2]
    have hdo_x : dist (mid u) x = u + 2 * R + 4 := by
      rw [dist_eq_hdist, hdist, hcost, hstar]
      simp only [mid, x, HypPlane.mk', HypPlane.x, HypPlane.y, sub_zero]
      have hpos : 0 < 4 * Real.exp ((u + R) / 2) := by positivity
      rw [abs_of_pos hpos, max_eq_left hu0]
      have hgt : ¬ 4 * Real.exp ((u + R) / 2) ≤ 4 * Real.exp (u / 2) := by
        push Not
        have : Real.exp (u / 2) < Real.exp ((u + R) / 2) := Real.exp_lt_exp.mpr (by linarith)
        linarith
      rw [if_neg hgt]
      have hlog : Real.log (4 * Real.exp ((u + R) / 2) / 4) = (u + R) / 2 := by
        have : 4 * Real.exp ((u + R) / 2) / 4 = Real.exp ((u + R) / 2) := by ring
        rw [this, Real.log_exp]
      rw [hlog]
      have harg : -(2 * ((u + R) / 2)) / 2 = -((u + R) / 2) := by ring
      rw [harg]
      have hcancel : Real.exp (-((u + R) / 2)) * Real.exp ((u + R) / 2) = 1 := by
        rw [← Real.exp_add, show -((u + R) / 2) + (u + R) / 2 = 0 by ring, Real.exp_zero]
      linarith
    have hdo_y : D - u ≤ dist (mid u) y := by
      have h1 := dist_ge_abs_y (mid u) y
      change |u - D| ≤ dist (mid u) y at h1
      rw [abs_of_nonpos (by linarith)] at h1
      linarith
    unfold gromovProduct
    linarith
  let F : ℝ → ℝ := fun t => Real.exp (-gromovProduct (path t) x y)
  have hF_cont : ContinuousOn F (Icc 0 T) := by
    have hp_cont : ContinuousOn path (Icc 0 T) := hlip.continuousOn
    have hd1 : ContinuousOn (fun t => dist (path t) x) (Icc 0 T) :=
      (continuous_id.dist continuous_const).comp_continuousOn hp_cont
    have hd2 : ContinuousOn (fun t => dist (path t) y) (Icc 0 T) :=
      (continuous_id.dist continuous_const).comp_continuousOn hp_cont
    dsimp only [F, gromovProduct]
    exact Real.continuous_exp.comp_continuousOn
      ((((hd1.add hd2).sub continuousOn_const).div_const 2).neg)
  have hint1 : IntervalIntegrable F MeasureTheory.volume 0 T1 :=
    (hF_cont.mono (by rw [uIcc_of_le hT1]; exact Icc_subset_Icc le_rfl (by dsimp only [T]; linarith))).intervalIntegrable
  have hint2 : IntervalIntegrable F MeasureTheory.volume T1 (T1 + T2) :=
    (hF_cont.mono (by rw [uIcc_of_le (by linarith : T1 ≤ T1 + T2)]; exact Icc_subset_Icc hT1 (by dsimp only [T]; linarith))).intervalIntegrable
  have hint3 : IntervalIntegrable F MeasureTheory.volume (T1 + T2) T :=
    (hF_cont.mono (by rw [uIcc_of_le (by dsimp only [T]; linarith)]; exact Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable
  have hint12 : IntervalIntegrable F MeasureTheory.volume 0 (T1 + T2) :=
    (hF_cont.mono (by rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ T1 + T2)]; exact Icc_subset_Icc le_rfl (by dsimp only [T]; linarith))).intervalIntegrable
  have hI1 : ∫ t in (0 : ℝ)..T1, F t ≤ T1 := by
    have hmono := intervalIntegral.integral_mono_on hT1 hint1 intervalIntegrable_const
      (fun t _ => by
        dsimp only [F]
        exact (Real.exp_le_exp.mpr (by linarith [hgp_nonneg (path t)])).trans_eq Real.exp_zero)
    simpa [intervalIntegral.integral_const] using hmono
  have hI2 : ∫ t in T1..(T1 + T2), F t ≤ T2 * Real.exp (-R) := by
    have hmono := intervalIntegral.integral_mono_on (by linarith : T1 ≤ T1 + T2) hint2
      (intervalIntegrable_const (c := Real.exp (-R))) (fun t ht => by
        dsimp only [F]
        exact Real.exp_le_exp.mpr (by linarith [hgp_mid t ht]))
    simpa [intervalIntegral.integral_const] using hmono
  have hI3 : ∫ t in (T1 + T2)..T, F t ≤ T3 := by
    have hmono := intervalIntegral.integral_mono_on (by dsimp only [T]; linarith) hint3
      intervalIntegrable_const (fun t _ => by
        dsimp only [F]
        exact (Real.exp_le_exp.mpr (by linarith [hgp_nonneg (path t)])).trans_eq Real.exp_zero)
    have hsub : T - (T1 + T2) = T3 := by dsimp only [T]; ring
    simpa [intervalIntegral.integral_const, hsub] using hmono
  have hItotal : ∫ t in (0 : ℝ)..T, F t ≤
      (4 * R + 8) + (Real.exp (-R) + 2 * Real.exp (-R / 2)) * D := by
    have hsplit : ∫ t in (0 : ℝ)..T, F t =
        (∫ t in (0 : ℝ)..T1, F t) + (∫ t in T1..(T1 + T2), F t) + (∫ t in (T1 + T2)..T, F t) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hint12 hint3,
        ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hT2_exp : T2 * Real.exp (-R) = (Real.exp (-R) + 2 * Real.exp (-R / 2)) * D := by
      dsimp only [T2, c]
      have hmul : Real.exp (R / 2) * Real.exp (-R) = Real.exp (-R / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        (1 + 2 * Real.exp (R / 2)) * D * Real.exp (-R)
            = (Real.exp (-R) + 2 * (Real.exp (R / 2) * Real.exp (-R))) * D := by ring
        _ = (Real.exp (-R) + 2 * Real.exp (-R / 2)) * D := by rw [hmul]
    dsimp only [T1, T3] at hI1 hI3
    linarith
  have hbdd : BddBelow {r : ℝ | ∃ (T' : ℝ) (p' : ℝ → HypPlane.{u}),
      0 ≤ T' ∧ p' 0 = x ∧ p' T' = y ∧ LipschitzOnWith 1 p' (Icc 0 T') ∧
      r = ∫ t in (0 : ℝ)..T', Real.exp (-gromovProduct (p' t) x y)} := by
    refine ⟨0, ?_⟩
    rintro r ⟨T', p', hT'0, _, _, _, rfl⟩
    exact intervalIntegral.integral_nonneg hT'0 fun t _ => Real.exp_nonneg _
  have hmem : (∫ t in (0 : ℝ)..T, F t) ∈ {r : ℝ | ∃ (T' : ℝ) (p' : ℝ → HypPlane.{u}),
      0 ≤ T' ∧ p' 0 = x ∧ p' T' = y ∧ LipschitzOnWith 1 p' (Icc 0 T') ∧
      r = ∫ t in (0 : ℝ)..T', Real.exp (-gromovProduct (p' t) x y)} :=
    ⟨T, path, hT, hp0, hpT, hlip, rfl⟩
  exact (csInf_le hbdd hmem).trans hItotal

end OMA.S_mo_317049.ProofAux

open OMA.S_mo_317049.ProofAux in
theorem OMA.solution : type_of% @OMA.S_mo_317049.main := by
  intro hall
  obtain ⟨A, B, hA, hB, hbound⟩ := hall HypPlane hyp_isGeodesic hyp_isGromovHyperbolic
  let R : ℝ := 2 * max 1 (Real.log (6 / A))
  have hR_ge2 : 2 ≤ R := by dsimp only [R]; linarith [le_max_left 1 (Real.log (6 / A))]
  have hR_pos : 0 < R := by linarith
  have hhalf_ge : Real.log (6 / A) ≤ R / 2 := by
    dsimp only [R]; linarith [le_max_right 1 (Real.log (6 / A))]
  have hexp_half : Real.exp (-R / 2) ≤ A / 6 := by
    have h1 : 6 / A ≤ Real.exp (R / 2) := by
      calc
        6 / A = Real.exp (Real.log (6 / A)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (R / 2) := Real.exp_le_exp.mpr hhalf_ge
    have h2 : Real.exp (-R / 2) = (Real.exp (R / 2))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [h2]
    have h3 : (Real.exp (R / 2))⁻¹ ≤ (6 / A)⁻¹ := inv_anti₀ (by positivity) h1
    simpa [inv_div] using h3
  have hexp_full : Real.exp (-R) ≤ Real.exp (-R / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hslope : Real.exp (-R) + 2 * Real.exp (-R / 2) ≤ A / 2 := by linarith
  let D : ℝ := (2 / A) * (B + 4 * R + 9)
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  let x0 := HypPlane.mk' 0 0
  let y0 := HypPlane.mk' 0 D
  have hlo := hbound x0 y0
  have hdist_xy : dist x0 y0 = D := by
    rw [dist_eq_hdist, hdist, hcost, hstar]
    simp only [x0, y0, HypPlane.mk', HypPlane.x, HypPlane.y, sub_self, abs_zero, mul_zero, add_zero]
    have hle : (0 : ℝ) ≤ 4 * Real.exp (max 0 D / 2) := by positivity
    rw [if_pos hle, max_eq_right hD_pos.le]
    ring
  rw [hdist_xy] at hlo
  have hle_comb : A * D - B ≤ (4 * R + 8) + (Real.exp (-R) + 2 * Real.exp (-R / 2)) * D :=
    hlo.trans (weightedPathInf_upper R D hR_pos hD_pos)
  have hAD : A * D = 2 * (B + 4 * R + 9) := by
    dsimp only [D]
    field_simp [ne_of_gt hA]
  have hmul : (Real.exp (-R) + 2 * Real.exp (-R / 2)) * D ≤ (A / 2) * D :=
    mul_le_mul_of_nonneg_right hslope hD_pos.le
  linarith
