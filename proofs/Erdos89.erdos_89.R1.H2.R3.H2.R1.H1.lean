import OMAReductions.R_Erdos89_erdos_89_R1_H2_R3_H2_R1
import Mathlib

-- Credit: @cmdpig
-- The three-pin affine chart. Take A to be the set of squared distances of S together
-- with zero, so A.card is at most distinctDistances S + 1. When S contains three
-- non-collinear points p, q, r, the two differences of squared distances are affine in
-- the coordinates of x, and solving that two-by-two system writes x as
-- o + (a - b) u + (a - c) v. When every point of S lies on one line, a single direction
-- with v = 0 is enough, and the empty and one-point sets are immediate.

open Finset EuclideanGeometry
open scoped EuclideanGeometry

private lemma sq_dist_coords (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private lemma sq_dist_val (x y : {p : ℝ² // ∀ i : Fin 2, IsIntegral ℤ (p i)}) :
    dist x y ^ 2 = (x.val 0 - y.val 0) ^ 2 + (x.val 1 - y.val 1) ^ 2 := by
  have h : dist x y = dist x.val y.val := rfl
  rw [h, sq_dist_coords]

theorem OMA.solution : OMA.R_Erdos89_erdos_89_R1_H2_R3_H2_R1.H1 := by
  intro S
  let D : Finset ℝ := distanceSet S
  let A : Finset ℝ := D.image (fun t : ℝ => t ^ 2) ∪ {0}
  have hA : A.card ≤ distinctDistances S + 1 := by
    have h1 : A.card ≤ (D.image (fun t : ℝ => t ^ 2)).card + ({0} : Finset ℝ).card :=
      Finset.card_union_le _ _
    have h2 : (D.image (fun t : ℝ => t ^ 2)).card ≤ D.card := Finset.card_image_le
    have h3 : D.card = distinctDistances S := rfl
    simp only [Finset.card_singleton] at h1
    omega
  have hsq : ∀ x ∈ S, ∀ y ∈ S, (dist x y) ^ 2 ∈ A := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy
      have h0 : (dist x x) ^ 2 = 0 := by simp
      rw [h0]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self 0)
    · have hd : dist x y ∈ D :=
        Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨dist x y, hd, rfl⟩)
  by_cases hS : S = ∅
  · refine ⟨0, 0, 0, A, hA, ?_⟩
    intro x hx
    rw [hS] at hx
    simp at hx
  · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    by_cases hq : ∃ q ∈ S, q ≠ p
    · obtain ⟨q, hqS, hqp⟩ := hq
      by_cases hr : ∃ r ∈ S,
          (q.val 0 - p.val 0) * (r.val 1 - p.val 1) ≠ (q.val 1 - p.val 1) * (r.val 0 - p.val 0)
      · obtain ⟨r, hrS, hdet⟩ := hr
        let d : Fin 2 → ℝ := fun i => q.val i - p.val i
        let e : Fin 2 → ℝ := fun i => r.val i - p.val i
        let dd : ℝ := d 0 ^ 2 + d 1 ^ 2
        let ee : ℝ := e 0 ^ 2 + e 1 ^ 2
        let Δ : ℝ := d 0 * e 1 - d 1 * e 0
        have hΔ : Δ ≠ 0 := by
          intro h
          apply hdet
          simp only [Δ, d, e] at h
          linarith
        refine ⟨![p.val 0 + (dd * e 1 - ee * d 1) / (2 * Δ),
                 p.val 1 + (ee * d 0 - dd * e 0) / (2 * Δ)],
                ![e 1 / (2 * Δ), -e 0 / (2 * Δ)],
                ![-d 1 / (2 * Δ), d 0 / (2 * Δ)], A, hA, ?_⟩
        intro x hx
        refine ⟨(dist x p) ^ 2, hsq x hx p hp, (dist x q) ^ 2, hsq x hx q hqS,
          (dist x r) ^ 2, hsq x hx r hrS, ?_⟩
        intro i
        have hab : (dist x p) ^ 2 - (dist x q) ^ 2 =
            2 * ((x.val 0 - p.val 0) * d 0 + (x.val 1 - p.val 1) * d 1) - dd := by
          rw [sq_dist_val, sq_dist_val]
          simp only [d, dd]
          ring
        have hac : (dist x p) ^ 2 - (dist x r) ^ 2 =
            2 * ((x.val 0 - p.val 0) * e 0 + (x.val 1 - p.val 1) * e 1) - ee := by
          rw [sq_dist_val, sq_dist_val]
          simp only [e, ee]
          ring
        have hc0 : x.val 0 = p.val 0 + (dd * e 1 - ee * d 1) / (2 * Δ)
            + ((dist x p) ^ 2 - (dist x q) ^ 2) * (e 1 / (2 * Δ))
            + ((dist x p) ^ 2 - (dist x r) ^ 2) * (-d 1 / (2 * Δ)) := by
          have hnum : (x.val 0 - p.val 0) * (2 * Δ) =
              (dd * e 1 - ee * d 1) + ((dist x p) ^ 2 - (dist x q) ^ 2) * e 1 +
                ((dist x p) ^ 2 - (dist x r) ^ 2) * (-d 1) := by
            rw [hab, hac]
            simp only [Δ, d, e, dd, ee]
            ring
          have h2Δ : 2 * Δ ≠ 0 := mul_ne_zero two_ne_zero hΔ
          calc x.val 0
              = p.val 0 + (x.val 0 - p.val 0) := by ring
            _ = p.val 0 + ((dd * e 1 - ee * d 1) + ((dist x p) ^ 2 - (dist x q) ^ 2) * e 1 +
                  ((dist x p) ^ 2 - (dist x r) ^ 2) * (-d 1)) / (2 * Δ) := by
                rw [← hnum, mul_div_cancel_right₀ _ h2Δ]
            _ = p.val 0 + (dd * e 1 - ee * d 1) / (2 * Δ)
                  + ((dist x p) ^ 2 - (dist x q) ^ 2) * (e 1 / (2 * Δ))
                  + ((dist x p) ^ 2 - (dist x r) ^ 2) * (-d 1 / (2 * Δ)) := by
                simp only [div_eq_mul_inv]
                ring
        have hc1 : x.val 1 = p.val 1 + (ee * d 0 - dd * e 0) / (2 * Δ)
            + ((dist x p) ^ 2 - (dist x q) ^ 2) * (-e 0 / (2 * Δ))
            + ((dist x p) ^ 2 - (dist x r) ^ 2) * (d 0 / (2 * Δ)) := by
          have hnum : (x.val 1 - p.val 1) * (2 * Δ) =
              (ee * d 0 - dd * e 0) + ((dist x p) ^ 2 - (dist x q) ^ 2) * (-e 0) +
                ((dist x p) ^ 2 - (dist x r) ^ 2) * d 0 := by
            rw [hab, hac]
            simp only [Δ, d, e, dd, ee]
            ring
          have h2Δ : 2 * Δ ≠ 0 := mul_ne_zero two_ne_zero hΔ
          calc x.val 1
              = p.val 1 + (x.val 1 - p.val 1) := by ring
            _ = p.val 1 + ((ee * d 0 - dd * e 0) + ((dist x p) ^ 2 - (dist x q) ^ 2) * (-e 0) +
                  ((dist x p) ^ 2 - (dist x r) ^ 2) * d 0) / (2 * Δ) := by
                rw [← hnum, mul_div_cancel_right₀ _ h2Δ]
            _ = p.val 1 + (ee * d 0 - dd * e 0) / (2 * Δ)
                  + ((dist x p) ^ 2 - (dist x q) ^ 2) * (-e 0 / (2 * Δ))
                  + ((dist x p) ^ 2 - (dist x r) ^ 2) * (d 0 / (2 * Δ)) := by
                simp only [div_eq_mul_inv]
                ring
        fin_cases i
        · exact hc0
        · exact hc1
      · have hcol : ∀ r ∈ S, (q.val 0 - p.val 0) * (r.val 1 - p.val 1) =
            (q.val 1 - p.val 1) * (r.val 0 - p.val 0) := by
          intro r hrS
          by_contra h
          exact hr ⟨r, hrS, h⟩
        let d : Fin 2 → ℝ := fun i => q.val i - p.val i
        let dd : ℝ := d 0 ^ 2 + d 1 ^ 2
        have hdd : dd ≠ 0 := by
          intro h0
          have hsum : (q.val 0 - p.val 0) ^ 2 + (q.val 1 - p.val 1) ^ 2 = 0 := h0
          have hnn0 : 0 ≤ (q.val 0 - p.val 0) ^ 2 := sq_nonneg _
          have hnn1 : 0 ≤ (q.val 1 - p.val 1) ^ 2 := sq_nonneg _
          have hsq0 : (q.val 0 - p.val 0) ^ 2 = 0 := by linarith
          have hsq1 : (q.val 1 - p.val 1) ^ 2 = 0 := by linarith
          have hq0 : q.val 0 = p.val 0 := by linarith [sq_eq_zero_iff.mp hsq0]
          have hq1 : q.val 1 = p.val 1 := by linarith [sq_eq_zero_iff.mp hsq1]
          have hval : q.val = p.val := by
            ext i
            fin_cases i
            · exact hq0
            · exact hq1
          exact hqp (Subtype.ext hval)
        refine ⟨![p.val 0 + d 0 / 2, p.val 1 + d 1 / 2],
                ![d 0 / (2 * dd), d 1 / (2 * dd)], ![0, 0], A, hA, ?_⟩
        intro x hx
        refine ⟨(dist x p) ^ 2, hsq x hx p hp, (dist x q) ^ 2, hsq x hx q hqS,
          (dist x p) ^ 2, hsq x hx p hp, ?_⟩
        intro i
        have hdet : (q.val 0 - p.val 0) * (x.val 1 - p.val 1) -
            (q.val 1 - p.val 1) * (x.val 0 - p.val 0) = 0 := by
          have h := hcol x hx
          linarith
        have hab : (dist x p) ^ 2 - (dist x q) ^ 2 =
            2 * ((x.val 0 - p.val 0) * d 0 + (x.val 1 - p.val 1) * d 1) - dd := by
          rw [sq_dist_val, sq_dist_val]
          simp only [d, dd]
          ring
        have key0 : (x.val 0 - p.val 0) * dd =
            ((x.val 0 - p.val 0) * d 0 + (x.val 1 - p.val 1) * d 1) * d 0 := by
          simp only [d, dd]
          linear_combination -(q.val 1 - p.val 1) * hdet
        have key1 : (x.val 1 - p.val 1) * dd =
            ((x.val 0 - p.val 0) * d 0 + (x.val 1 - p.val 1) * d 1) * d 1 := by
          simp only [d, dd]
          linear_combination (q.val 0 - p.val 0) * hdet
        have hc0 : x.val 0 = p.val 0 + d 0 / 2
            + ((dist x p) ^ 2 - (dist x q) ^ 2) * (d 0 / (2 * dd))
            + ((dist x p) ^ 2 - (dist x p) ^ 2) * 0 := by
          simp only [sub_self, mul_zero, add_zero]
          rw [hab]
          have hstep : (2 * ((x.val 0 - p.val 0) * d 0 + (x.val 1 - p.val 1) * d 1) - dd) *
              (d 0 / (2 * dd)) =
              ((x.val 0 - p.val 0) * d 0 + (x.val 1 - p.val 1) * d 1) * d 0 / dd - d 0 / 2 := by
            field_simp [hdd]
          rw [hstep]
          have hkey : ((x.val 0 - p.val 0) * d 0 + (x.val 1 - p.val 1) * d 1) * d 0 / dd =
              x.val 0 - p.val 0 := by
            rw [← key0]
            field_simp [hdd]
          rw [hkey]
          ring
        have hc1 : x.val 1 = p.val 1 + d 1 / 2
            + ((dist x p) ^ 2 - (dist x q) ^ 2) * (d 1 / (2 * dd))
            + ((dist x p) ^ 2 - (dist x p) ^ 2) * 0 := by
          simp only [sub_self, mul_zero, add_zero]
          rw [hab]
          have hstep : (2 * ((x.val 0 - p.val 0) * d 0 + (x.val 1 - p.val 1) * d 1) - dd) *
              (d 1 / (2 * dd)) =
              ((x.val 0 - p.val 0) * d 0 + (x.val 1 - p.val 1) * d 1) * d 1 / dd - d 1 / 2 := by
            field_simp [hdd]
          rw [hstep]
          have hkey : ((x.val 0 - p.val 0) * d 0 + (x.val 1 - p.val 1) * d 1) * d 1 / dd =
              x.val 1 - p.val 1 := by
            rw [← key1]
            field_simp [hdd]
          rw [hkey]
          ring
        fin_cases i
        · exact hc0
        · exact hc1
    · refine ⟨![p.val 0, p.val 1], ![0, 0], ![0, 0], A, hA, ?_⟩
      intro x hx
      have hxp : x = p := by
        by_contra h
        exact hq ⟨x, hx, h⟩
      subst hxp
      refine ⟨0, Finset.mem_union_right _ (Finset.mem_singleton_self 0), 0,
        Finset.mem_union_right _ (Finset.mem_singleton_self 0), 0,
        Finset.mem_union_right _ (Finset.mem_singleton_self 0), ?_⟩
      intro i
      fin_cases i
      · simp
      · simp
