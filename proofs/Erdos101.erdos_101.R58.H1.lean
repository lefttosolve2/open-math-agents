import OMAReductions.R_Erdos101_erdos_101_R58
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `Erdos101.erdos_101.R58.H1`

Proves the Heron–Qin Jiushao algebraic squared-area identity for any triangle `(A, B₀, C)` in `ℝ²`,
deduces the Cayley–Menger collinear squared-distance syzygy on any line `L ∈ B`, and establishes
segment additivity and the Euler–Ptolemy collinear metric equality along ordered quadruples
`p₀, p₁, p₂, p₃` parameterized by `0 ≤ r₁ ≤ r₂ ≤ 1`.
-/

private lemma lineMap_coord (A B : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    AffineMap.lineMap A B t i = (1 - t) * A i + t * B i := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R58.H1 := by
  have hheron : ∀ A B₀ C : EuclideanSpace ℝ (Fin 2),
      let a₂ := (C 0 - B₀ 0) ^ 2 + (C 1 - B₀ 1) ^ 2
      let b₂ := (A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2
      let c₂ := (B₀ 0 - A 0) ^ 2 + (B₀ 1 - A 1) ^ 2
      4 * ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) ^ 2 =
        2 * (a₂ * b₂ + b₂ * c₂ + c₂ * a₂) - (a₂ ^ 2 + b₂ ^ 2 + c₂ ^ 2) := by
    intro A B₀ C
    dsimp only
    ring
  refine ⟨hheron, fun _ _ hB L hL => ⟨?_, ?_⟩⟩
  · intro X Y Z hX hY hZ
    dsimp only
    obtain ⟨⟨p, _, q, _, _, rfl⟩, _⟩ := hB L hL
    obtain ⟨sX, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hX
    obtain ⟨sY, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hY
    obtain ⟨sZ, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hZ
    have hdet :
        (AffineMap.lineMap p q sY 0 - AffineMap.lineMap p q sX 0) *
            (AffineMap.lineMap p q sZ 1 - AffineMap.lineMap p q sX 1) -
          (AffineMap.lineMap p q sY 1 - AffineMap.lineMap p q sX 1) *
            (AffineMap.lineMap p q sZ 0 - AffineMap.lineMap p q sX 0) = 0 := by
      simp only [lineMap_coord]
      ring
    have hh := hheron (AffineMap.lineMap p q sX) (AffineMap.lineMap p q sY)
      (AffineMap.lineMap p q sZ)
    dsimp only at hh
    rw [hdet] at hh
    linarith
  · intro p₀ p₁ p₂ p₃ r₁ r₂ _ _ hr₁ hr₁₂ hr₂ hp₁ hp₂
    subst hp₁
    subst hp₂
    have h01 : dist p₀ (AffineMap.lineMap p₀ p₃ r₁) = r₁ * dist p₀ p₃ := by
      rw [dist_left_lineMap, Real.norm_of_nonneg hr₁]
    have h12 : dist (AffineMap.lineMap p₀ p₃ r₁) (AffineMap.lineMap p₀ p₃ r₂) =
        (r₂ - r₁) * dist p₀ p₃ := by
      rw [dist_lineMap_lineMap, Real.dist_eq, abs_of_nonpos (by linarith)]
      ring
    have h23 : dist (AffineMap.lineMap p₀ p₃ r₂) p₃ = (1 - r₂) * dist p₀ p₃ := by
      rw [dist_lineMap_right, Real.norm_of_nonneg (by linarith)]
    have h02 : dist p₀ (AffineMap.lineMap p₀ p₃ r₂) = r₂ * dist p₀ p₃ := by
      rw [dist_left_lineMap, Real.norm_of_nonneg (hr₁.trans hr₁₂)]
    have h13 : dist (AffineMap.lineMap p₀ p₃ r₁) p₃ = (1 - r₁) * dist p₀ p₃ := by
      rw [dist_lineMap_right, Real.norm_of_nonneg (by linarith)]
    rw [h01, h12, h23, h02, h13]
    constructor
    · ring
    · ring
