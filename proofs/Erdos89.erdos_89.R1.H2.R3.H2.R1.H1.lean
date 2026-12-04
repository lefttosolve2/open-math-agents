import OMAReductions.R_Erdos89_erdos_89_R1_H2_R3_H2_R1
import Mathlib

/-!
# Proof of Erdos89.erdos_89.R1.H2.R3.H2.R1.H1

Three-pin coordinate chart lemma for finite subsets `S` of the integer lattice `X ⊆ ℝ²`:
every point `x ∈ S` can be written as `o + (a - b) * u + (a - c) * v` with `a, b, c ∈ A`,
where `A = insert 0 ((distanceSet S).image (· ^ 2))` satisfies `A.card ≤ distinctDistances S + 1`.

* If `S` has 3 non-collinear points `p₀, p₁, p₂`, the displacements `w₁ = p₁ - p₀` and
  `w₂ = p₂ - p₀` have nonzero determinant `Δ = w₁₀ w₂₁ - w₁₁ w₂₀`, and solving the 2×2
  linear system `2 ⟨x - p₀, w_j⟩ = ‖x - p₀‖² - ‖x - p_j‖² + ‖w_j‖²` gives explicit `o, u, v`.
* If `S` is collinear with at least 2 distinct points `p₀ ≠ p₁`, every `x ∈ S` lies on the
  line through `p₀, p₁` (`(x - p₀) ⨯ (p₁ - p₀) = 0`), so `x` is recovered from `‖x - p₀‖² - ‖x - p₁‖²`
  with `v = 0`.
* If `S.card ≤ 1`, take `u = v = 0` and `o` equal to the unique point (or `0`).
-/

open Finset EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos89_erdos_89_R1_H2_R3_H2_R1.H1 := by
  classical
  unfold OMA.R_Erdos89_erdos_89_R1_H2_R3_H2_R1.H1
  dsimp only
  intro S
  let X := {p : ℝ² // ∀ i : Fin 2, IsIntegral ℤ (p i)}
  let A : Finset ℝ := insert 0 ((distanceSet S).image (fun d => d ^ 2))
  have hA_card : A.card ≤ distinctDistances S + 1 := by
    have h1 : A.card ≤ ((distanceSet S).image (fun d => d ^ 2)).card + 1 :=
      Finset.card_insert_le _ _
    have h2 : ((distanceSet S).image (fun d => d ^ 2)).card ≤ (distanceSet S).card :=
      Finset.card_image_le
    rw [distinctDistances]
    omega
  have hsq_mem : ∀ p ∈ S, ∀ q ∈ S,
      (p.val 0 - q.val 0) ^ 2 + (p.val 1 - q.val 1) ^ 2 ∈ A := by
    intro p hp q hq
    have hdist : (p.val 0 - q.val 0) ^ 2 + (p.val 1 - q.val 1) ^ 2 = dist p q ^ 2 := by
      change _ = dist p.val q.val ^ 2
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
      simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
    rw [hdist]
    by_cases hpq : p = q
    · subst hpq; simp [A]
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨dist p q,
        Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩, rfl⟩
  have h0_mem : (0 : ℝ) ∈ A := Finset.mem_insert_self _ _
  -- Check whether S contains two distinct points
  by_cases h2 : ∃ p₀ ∈ S, ∃ p₁ ∈ S, p₀ ≠ p₁
  · obtain ⟨p₀, hp₀, p₁, hp₁, hne01⟩ := h2
    let w10 : ℝ := p₁.val 0 - p₀.val 0
    let w11 : ℝ := p₁.val 1 - p₀.val 1
    have hw1_ne : w10 ^ 2 + w11 ^ 2 ≠ 0 := by
      intro h0
      have h00 : w10 = 0 := by nlinarith
      have h01 : w11 = 0 := by nlinarith
      apply hne01
      apply Subtype.ext
      ext i
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl
      · dsimp only [w10] at h00; linarith
      · dsimp only [w11] at h01; linarith
    -- Check whether S contains a third point not collinear with p₀, p₁
    by_cases h3 : ∃ p₂ ∈ S, w10 * (p₂.val 1 - p₀.val 1) - w11 * (p₂.val 0 - p₀.val 0) ≠ 0
    · obtain ⟨p₂, hp₂, hdet⟩ := h3
      let w20 : ℝ := p₂.val 0 - p₀.val 0
      let w21 : ℝ := p₂.val 1 - p₀.val 1
      let D : ℝ := w10 * w21 - w11 * w20
      have hD : D ≠ 0 := hdet
      let u : Fin 2 → ℝ := fun i => if i.val = 0 then w21 / (2 * D) else -w20 / (2 * D)
      let v : Fin 2 → ℝ := fun i => if i.val = 0 then -w11 / (2 * D) else w10 / (2 * D)
      let n1 : ℝ := w10 ^ 2 + w11 ^ 2
      let n2 : ℝ := w20 ^ 2 + w21 ^ 2
      let o : Fin 2 → ℝ := fun i => p₀.val i + n1 * u i + n2 * v i
      refine ⟨o, u, v, A, hA_card, fun x hx => ?_⟩
      refine ⟨(x.val 0 - p₀.val 0) ^ 2 + (x.val 1 - p₀.val 1) ^ 2, hsq_mem x hx p₀ hp₀,
              (x.val 0 - p₁.val 0) ^ 2 + (x.val 1 - p₁.val 1) ^ 2, hsq_mem x hx p₁ hp₁,
              (x.val 0 - p₂.val 0) ^ 2 + (x.val 1 - p₂.val 1) ^ 2, hsq_mem x hx p₂ hp₂, fun i => ?_⟩
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl <;>
        · dsimp only [o, u, v, n1, n2, D, w10, w11, w20, w21] at hD ⊢
          simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero]
          field_simp [hD]
          ring
    · -- Collinear case: every `x ∈ S` satisfies `w10 * (x₁ - p₀₁) - w11 * (x₀ - p₀₀) = 0`
      push Not at h3
      let n1 : ℝ := w10 ^ 2 + w11 ^ 2
      let u : Fin 2 → ℝ := fun i => if i.val = 0 then w10 / (2 * n1) else w11 / (2 * n1)
      let v : Fin 2 → ℝ := fun _ => 0
      let o : Fin 2 → ℝ := fun i => p₀.val i + n1 * u i
      refine ⟨o, u, v, A, hA_card, fun x hx => ?_⟩
      have hcol : w10 * (x.val 1 - p₀.val 1) - w11 * (x.val 0 - p₀.val 0) = 0 := h3 x hx
      refine ⟨(x.val 0 - p₀.val 0) ^ 2 + (x.val 1 - p₀.val 1) ^ 2, hsq_mem x hx p₀ hp₀,
              (x.val 0 - p₁.val 0) ^ 2 + (x.val 1 - p₁.val 1) ^ 2, hsq_mem x hx p₁ hp₁,
              0, h0_mem, fun i => ?_⟩
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl
      · dsimp only [o, u, v, n1, w10, w11] at hw1_ne hcol ⊢
        simp only [Fin.val_zero, ↓reduceIte, mul_zero, add_zero]
        field_simp [hw1_ne]
        linear_combination -2 * w11 * hcol
      · dsimp only [o, u, v, n1, w10, w11] at hw1_ne hcol ⊢
        simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte, mul_zero, add_zero]
        field_simp [hw1_ne]
        linear_combination 2 * w10 * hcol
  · -- At most 1 point in `S`
    push Not at h2
    by_cases hne : S.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      refine ⟨fun i => p₀.val i, fun _ => 0, fun _ => 0, A, hA_card, fun x hx => ?_⟩
      have hxeq : x = p₀ := h2 x hx p₀ hp₀
      subst hxeq
      exact ⟨0, h0_mem, 0, h0_mem, 0, h0_mem, fun _ => by ring⟩
    · refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, A, hA_card, fun x hx => ?_⟩
      exact absurd ⟨x, hx⟩ hne
