import OMAStatements.S_mo_247975
import Mathlib

open OMA.S_mo_247975

open Set in
/-- Phi need not even be continuous. Put a = h1 0, b = h1 1; a = b is impossible since then
1 = Phi (h1 1 + h2 1) = Phi (h1 0 + h2 1) = 0. Phi vanishes on h1 x + h2 0, hence (by the
intermediate value theorem) on the whole segment from a + h2 0 to b + h2 0. Take x' with
h1 x' = (a + b) / 2 and a point (x, t) with x, t > 0 close to (x', 0): then h1 x + h2 t lies in
that segment, so x * t = 0, a contradiction. -/
theorem OMA.solution : type_of% @OMA.S_mo_247975.main := by
  rintro ⟨Φ, h₁, h₂, c1, c2, -, hf⟩
  have I01 : uIcc (0:ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  have hab : h₁ 0 ≠ h₁ 1 := by
    intro h
    have e1 := hf 1 m1 1 m1
    have e0 := hf 0 m0 1 m1
    rw [h] at e0
    rw [← e0] at e1
    norm_num at e1
  have hzero : ∀ v ∈ uIcc (h₁ 0) (h₁ 1), Φ (v + h₂ 0) = 0 := by
    intro v hv
    have := intermediate_value_uIcc (by rw [I01]; exact c1) hv
    obtain ⟨x, hx, rfl⟩ := this
    rw [I01] at hx
    rw [← hf x hx 0 m0]; ring
  set m := (h₁ 0 + h₁ 1) / 2 with hmdef
  set r := |h₁ 1 - h₁ 0| / 2 with hrdef
  have hr : 0 < r := by
    have : h₁ 1 - h₁ 0 ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
    positivity
  have hm : m ∈ uIcc (h₁ 0) (h₁ 1) := by
    rw [mem_uIcc]
    rcases le_total (h₁ 0) (h₁ 1) with h | h
    · left; constructor <;> linarith [hmdef]
    · right; constructor <;> linarith [hmdef]
  obtain ⟨x', hx', hx'm⟩ := intermediate_value_uIcc (by rw [I01]; exact c1) hm
  rw [I01] at hx'
  obtain ⟨δ1, hδ1, H1⟩ := Metric.continuousWithinAt_iff.1 (c1 x' hx') (r / 2) (by linarith)
  obtain ⟨δ2, hδ2, H2⟩ := Metric.continuousWithinAt_iff.1 (c2 0 m0) (r / 2) (by linarith)
  set t := min (min δ1 δ2) 1 / 2 with htdef
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 2 := by
    have : min (min δ1 δ2) 1 ≤ 1 := min_le_right _ _
    linarith [htdef]
  have htd1 : t < δ1 := by
    have : min (min δ1 δ2) 1 ≤ δ1 := (min_le_left _ _).trans (min_le_left _ _)
    have : 0 < min (min δ1 δ2) 1 := by positivity
    linarith [htdef]
  have htd2 : t < δ2 := by
    have : min (min δ1 δ2) 1 ≤ δ2 := (min_le_left _ _).trans (min_le_right _ _)
    have : 0 < min (min δ1 δ2) 1 := by positivity
    linarith [htdef]
  set x := x' + t * (1 - x')
  have hxpos : t ≤ x := by nlinarith [hx'.1, hx'.2]
  have hxI : x ∈ Icc (0:ℝ) 1 := ⟨by linarith, by nlinarith [hx'.1, hx'.2]⟩
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht0.le, by linarith⟩
  have d1 : dist (h₁ x) (h₁ x') < r / 2 := by
    apply H1 hxI
    rw [Real.dist_eq]
    have : x - x' = t * (1 - x') := by ring
    rw [this, abs_of_nonneg (by nlinarith [hx'.2])]
    nlinarith [hx'.1, hx'.2]
  have d2 : dist (h₂ t) (h₂ 0) < r / 2 := by
    apply H2 htI
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htd2
  rw [Real.dist_eq, hx'm] at d1
  rw [Real.dist_eq] at d2
  have hv : h₁ x + h₂ t - h₂ 0 ∈ uIcc (h₁ 0) (h₁ 1) := by
    rw [mem_uIcc]
    have a1 := abs_lt.1 d1
    have a2 := abs_lt.1 d2
    rcases le_total (h₁ 0) (h₁ 1) with h | h
    · left
      have : r = (h₁ 1 - h₁ 0) / 2 := by rw [hrdef, abs_of_nonneg (by linarith)]
      constructor <;> linarith [hmdef]
    · right
      have : r = (h₁ 0 - h₁ 1) / 2 := by rw [hrdef, abs_of_nonpos (by linarith)]; ring
      constructor <;> linarith [hmdef]
  have := hzero _ hv
  rw [show h₁ x + h₂ t - h₂ 0 + h₂ 0 = h₁ x + h₂ t by ring, ← hf x hxI t htI] at this
  have : 0 < x * t := mul_pos (by linarith) ht0
  linarith
