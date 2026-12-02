import OMAReductions.R_Erdos101_erdos_101_R48
import Mathlib

/-! The Euler line, side midpoints of the nine-point circle, and concurrence of the altitudes. -/

open scoped EuclideanGeometry

private lemma point_eq_of_coords {P Q : ℝ²} (h₀ : P 0 = Q 0) (h₁ : P 1 = Q 1) :
    P = Q := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h₀
  · exact h₁

private lemma lineMap_coord (P Q : ℝ²) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap P Q t) i = t * (Q i - P i) + P i := by
  simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul]

private lemma solve_linear_system {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) (u v : ℝ) :
    ∃ x y : ℝ, a * x + b * y = u ∧ c * x + d * y = v := by
  have hx := div_mul_cancel₀ (u * d - b * v) hdet
  have hy := div_mul_cancel₀ (a * v - u * c) hdet
  refine ⟨(u * d - b * v) / (a * d - b * c), (a * v - u * c) / (a * d - b * c),
    ?_, ?_⟩
  · apply mul_right_cancel₀ hdet
    linear_combination a * hx + b * hy
  · apply mul_right_cancel₀ hdet
    linear_combination c * hx + d * hy

private lemma eq_zero_of_linear_system {a b c d x y : ℝ} (hdet : a * d - b * c ≠ 0)
    (hx : a * x + b * y = 0) (hy : c * x + d * y = 0) : x = 0 ∧ y = 0 := by
  constructor
  · apply (mul_eq_zero.mp ?_).resolve_left hdet
    linear_combination d * hx - b * hy
  · apply (mul_eq_zero.mp ?_).resolve_left hdet
    linear_combination a * hy - c * hx

private lemma mem_altitude_iff {L : AffineSubspace ℝ ℝ²} {P Q R X : ℝ²}
    (hL : line[ℝ, P, X] = L) (hne : X ≠ P) (hside : R ≠ Q)
    (hX : (X 0 - P 0) * (R 0 - Q 0) + (X 1 - P 1) * (R 1 - Q 1) = 0)
    (Y : ℝ²) :
    Y ∈ L ↔ (Y 0 - P 0) * (R 0 - Q 0) + (Y 1 - P 1) * (R 1 - Q 1) = 0 := by
  rw [← hL, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [lineMap_coord]
    linear_combination t * hX
  · intro hY
    let x := X 0 - P 0
    let y := X 1 - P 1
    let u := Y 0 - P 0
    let v := Y 1 - P 1
    -- Both displacements are perpendicular to the same nonzero side vector.
    have hcross : x * v - y * u = 0 := by
      by_contra hcross
      obtain ⟨h₀, h₁⟩ := eq_zero_of_linear_system hcross hX hY
      exact hside (point_eq_of_coords (sub_eq_zero.mp h₀) (sub_eq_zero.mp h₁))
    have hnorm : x ^ 2 + y ^ 2 ≠ 0 := by
      intro hzero
      have hx : x ^ 2 = 0 := by linarith only [hzero, sq_nonneg x, sq_nonneg y]
      have hy : y ^ 2 = 0 := by linarith only [hzero, hx]
      exact hne (point_eq_of_coords (sub_eq_zero.mp (sq_eq_zero_iff.mp hx))
        (sub_eq_zero.mp (sq_eq_zero_iff.mp hy)))
    let t := (u * x + v * y) / (x ^ 2 + y ^ 2)
    have ht : t * (x ^ 2 + y ^ 2) = u * x + v * y := div_mul_cancel₀ _ hnorm
    refine ⟨t, point_eq_of_coords ?_ ?_⟩
    · have h : t * x = u := by
        apply mul_right_cancel₀ hnorm
        linear_combination x * ht + y * hcross
      rw [lineMap_coord]
      change t * x + P 0 = Y 0
      rw [h]
      exact sub_add_cancel _ _
    · have h : t * y = v := by
        apply mul_right_cancel₀ hnorm
        linear_combination y * ht - x * hcross
      rw [lineMap_coord]
      change t * y + P 1 = Y 1
      rw [h]
      exact sub_add_cancel _ _

open OMA.R_Erdos101_erdos_101_R48 (line_through) in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R48.H1 := by
  intro S B hB A B₀ C hdet
  -- The circumcenter solves the two perpendicular bisector equations.
  let u := ((B₀ 0) ^ 2 + (B₀ 1) ^ 2 - ((A 0) ^ 2 + (A 1) ^ 2)) / 2
  let v := ((C 0) ^ 2 + (C 1) ^ 2 - ((A 0) ^ 2 + (A 1) ^ 2)) / 2
  obtain ⟨x, y, hx, hy⟩ := solve_linear_system hdet u v
  let O : ℝ² := WithLp.toLp 2 ![x, y]
  have hO₀ : O 0 = x := rfl
  have hO₁ : O 1 = y := rfl
  have hOB : (B₀ 0 - O 0) ^ 2 + (B₀ 1 - O 1) ^ 2 =
      (A 0 - O 0) ^ 2 + (A 1 - O 1) ^ 2 := by
    rw [hO₀, hO₁]
    dsimp only [u] at hx
    linear_combination -2 * hx
  have hOC : (C 0 - O 0) ^ 2 + (C 1 - O 1) ^ 2 =
      (A 0 - O 0) ^ 2 + (A 1 - O 1) ^ 2 := by
    rw [hO₀, hO₁]
    dsimp only [v] at hy
    linear_combination -2 * hy
  let H : ℝ² := A + B₀ + C - (2 : ℝ) • O
  have hH (i : Fin 2) : H i = A i + B₀ i + C i - 2 * O i := by
    simp only [H, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨O, H, hOB, hOC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lineMap_coord, hH]
    ring
  · rw [lineMap_coord, hH]
    ring
  · simp only [lineMap_coord, hH]
    ring
  · rw [← hOB]
    simp only [lineMap_coord, hH]
    ring
  · rw [← hOC]
    simp only [lineMap_coord, hH]
    ring
  · intro L₁ hL₁ L₂ hL₂ L₃ hL₃ X₁ X₂ X₃ hA hX₁ hne₁ hdot₁ hB₀ hX₂ hne₂ hdot₂ hC hX₃ hne₃ hdot₃
    have hCB : C ≠ B₀ := by
      rintro rfl
      exact hdet (by ring)
    have hAC : A ≠ C := by
      rintro rfl
      exact hdet (by ring)
    have hBA : B₀ ≠ A := by
      rintro rfl
      exact hdet (by ring)
    have hmem₁ := mem_altitude_iff (line_through (hB L₁ hL₁) hA hX₁ hne₁.symm) hne₁ hCB hdot₁
    have hmem₂ := mem_altitude_iff (line_through (hB L₂ hL₂) hB₀ hX₂ hne₂.symm) hne₂ hAC hdot₂
    have hmem₃ := mem_altitude_iff (line_through (hB L₃ hL₃) hC hX₃ hne₃.symm) hne₃ hBA hdot₃
    have horth₁ : (H 0 - A 0) * (C 0 - B₀ 0) + (H 1 - A 1) * (C 1 - B₀ 1) = 0 := by
      simp only [hH]
      linear_combination hOC - hOB
    have horth₂ : (H 0 - B₀ 0) * (A 0 - C 0) + (H 1 - B₀ 1) * (A 1 - C 1) = 0 := by
      simp only [hH]
      linear_combination -hOC
    have horth₃ : (H 0 - C 0) * (B₀ 0 - A 0) + (H 1 - C 1) * (B₀ 1 - A 1) = 0 := by
      simp only [hH]
      linear_combination hOB
    refine ⟨(hmem₁ H).mpr horth₁, (hmem₂ H).mpr horth₂, (hmem₃ H).mpr horth₃, ?_⟩
    intro H' hH'₁ hH'₂
    have hdot₁' := (hmem₁ H').mp hH'₁
    have hdot₂' := (hmem₂ H').mp hH'₂
    have hdet' : (C 0 - B₀ 0) * (A 1 - C 1) - (C 1 - B₀ 1) * (A 0 - C 0) ≠ 0 := by
      intro hz
      apply hdet
      linear_combination hz
    obtain ⟨e₀, e₁⟩ := eq_zero_of_linear_system (x := H' 0 - H 0) (y := H' 1 - H 1) hdet'
      (by linear_combination hdot₁' - horth₁) (by linear_combination hdot₂' - horth₂)
    exact point_eq_of_coords (sub_eq_zero.mp e₀) (sub_eq_zero.mp e₁)
