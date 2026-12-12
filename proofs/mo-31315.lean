import OMAStatements.S_mo_31315
import Mathlib

open OMA.S_mo_31315

private lemma coordinate_bounds (x y : Point)
    (h : sqDist x y ≤ 1) :
    x.1 ≤ y.1 + 1 ∧ y.1 ≤ x.1 + 1 ∧
    x.2 ≤ y.2 + 1 ∧ y.2 ≤ x.2 + 1 := by
  unfold sqDist at h
  have hx : (x.1 - y.1)^2 ≤ 1 := by nlinarith [sq_nonneg (x.2 - y.2)]
  have hy : (x.2 - y.2)^2 ≤ 1 := by nlinarith [sq_nonneg (x.1 - y.1)]
  constructor
  · nlinarith [sq_nonneg (x.1 - y.1 - 1)]
  constructor
  · nlinarith [sq_nonneg (x.1 - y.1 + 1)]
  constructor
  · nlinarith [sq_nonneg (x.2 - y.2 - 1)]
  · nlinarith [sq_nonneg (x.2 - y.2 + 1)]

theorem OMA.solution : type_of% @OMA.S_mo_31315.main := by
  constructor
  · intro S hd
    by_cases hS : S.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hS
      let A : Set ℝ := {z | ∃ x ∈ S, z = x.1}
      let B : Set ℝ := {z | ∃ x ∈ S, z = x.2}
      have hAn : A.Nonempty := ⟨x₀.1, x₀, hx₀, rfl⟩
      have hBn : B.Nonempty := ⟨x₀.2, x₀, hx₀, rfl⟩
      have hAb : BddBelow A := by
        refine ⟨x₀.1 - 1, ?_⟩
        rintro z ⟨x, hx, rfl⟩
        have h := coordinate_bounds x₀ x (hd x₀ hx₀ x hx)
        linarith [h.1]
      have hBb : BddBelow B := by
        refine ⟨x₀.2 - 1, ?_⟩
        rintro z ⟨x, hx, rfl⟩
        have h := coordinate_bounds x₀ x (hd x₀ hx₀ x hx)
        linarith [h.2.2.1]
      refine ⟨sInf A, sInf B, ?_⟩
      intro x hx
      change sInf A ≤ x.1 ∧ x.1 ≤ sInf A + 1 ∧
        sInf B ≤ x.2 ∧ x.2 ≤ sInf B + 1
      refine ⟨csInf_le hAb ⟨x, hx, rfl⟩, ?_,
        csInf_le hBb ⟨x, hx, rfl⟩, ?_⟩
      · have h : x.1 - 1 ≤ sInf A := by
          apply le_csInf hAn
          rintro z ⟨y, hy, rfl⟩
          have hb := coordinate_bounds x y (hd x hx y hy)
          linarith [hb.1]
        linarith
      · have h : x.2 - 1 ≤ sInf B := by
          apply le_csInf hBn
          rintro z ⟨y, hy, rfl⟩
          have hb := coordinate_bounds x y (hd x hx y hy)
          linarith [hb.2.2.1]
        linarith
    · refine ⟨0, 0, ?_⟩
      intro x hx
      exact False.elim (hS ⟨x, hx⟩)
  · intro a b x hx y hy
    change a ≤ x.1 ∧ x.1 ≤ a + 1 ∧
      b ≤ x.2 ∧ x.2 ≤ b + 1 at hx
    change a ≤ y.1 ∧ y.1 ≤ a + 1 ∧
      b ≤ y.2 ∧ y.2 ≤ b + 1 at hy
    have hlow1 : 0 ≤ 1 - (x.1 - y.1) := by linarith
    have hhi1 : 0 ≤ 1 + (x.1 - y.1) := by linarith
    have hlow2 : 0 ≤ 1 - (x.2 - y.2) := by linarith
    have hhi2 : 0 ≤ 1 + (x.2 - y.2) := by linarith
    have hsq1 : (x.1 - y.1)^2 ≤ 1 := by
      nlinarith [mul_nonneg hlow1 hhi1]
    have hsq2 : (x.2 - y.2)^2 ≤ 1 := by
      nlinarith [mul_nonneg hlow2 hhi2]
    unfold sqDist
    linarith
