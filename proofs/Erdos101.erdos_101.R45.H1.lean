import OMAReductions.R_Erdos101_erdos_101_R45
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `Erdos101.erdos_101.R45.H1`

Proves Steiner's secant power-of-a-point identity along any affine line through two cospherical
points `P, Q`, and proves Monge's three-circle radical center theorem: three non-collinear circles
determine pairwise radical axes whose linear equations have nonzero determinant and hence meet at
a unique concurrent radical center `R ∈ L₁₂ ∩ L₂₃ ∩ L₃₁`.
-/

private lemma lineMap_coord (A B : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    AffineMap.lineMap A B t i = (1 - t) * A i + t * B i := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private lemma pow_eq_to_linear {O₁ O₂ X : EuclideanSpace ℝ (Fin 2)} {ρ₁ ρ₂ : ℝ}
    (h : (X 0 - O₁ 0) ^ 2 + (X 1 - O₁ 1) ^ 2 - ρ₁ =
      (X 0 - O₂ 0) ^ 2 + (X 1 - O₂ 1) ^ 2 - ρ₂) :
    (O₂ 0 - O₁ 0) * X 0 + (O₂ 1 - O₁ 1) * X 1 =
      ((O₂ 0 ^ 2 + O₂ 1 ^ 2 - ρ₂) - (O₁ 0 ^ 2 + O₁ 1 ^ 2 - ρ₁)) / 2 := by
  linear_combination h / 2

private lemma radical_line_iff {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ EuclideanGeometry.linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))))
    {U V : EuclideanSpace ℝ (Fin 2)} (hUV : U ≠ V) (hU : U ∈ L) (hV : V ∈ L)
    {ax ay rhs : ℝ} (hdir : ax ≠ 0 ∨ ay ≠ 0)
    (hUeq : ax * U 0 + ay * U 1 = rhs) (hVeq : ax * V 0 + ay * V 1 = rhs)
    (X : EuclideanSpace ℝ (Fin 2)) :
    X ∈ L ↔ ax * X 0 + ay * X 1 = rhs := by
  rw [← OMA.R_Erdos101_erdos_101_R45.line_through hL hU hV hUV,
    mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [lineMap_coord]
    linear_combination (1 - t) * hUeq + t * hVeq
  · intro hXeq
    have hdet : (V 0 - U 0) * (X 1 - U 1) - (V 1 - U 1) * (X 0 - U 0) = 0 := by
      rcases hdir with hax | hay
      · have hmul : ax * ((V 0 - U 0) * (X 1 - U 1) - (V 1 - U 1) * (X 0 - U 0)) = 0 := by
          linear_combination (X 1 - U 1) * (hVeq - hUeq) - (V 1 - U 1) * (hXeq - hUeq)
        exact (mul_eq_zero.mp hmul).resolve_left hax
      · have hmul : ay * ((V 0 - U 0) * (X 1 - U 1) - (V 1 - U 1) * (X 0 - U 0)) = 0 := by
          linear_combination (V 0 - U 0) * (hXeq - hUeq) - (X 0 - U 0) * (hVeq - hUeq)
        exact (mul_eq_zero.mp hmul).resolve_left hay
    by_cases hx : V 0 - U 0 = 0
    · have hy : V 1 - U 1 ≠ 0 := by
        intro hy0
        apply hUV
        ext i
        fin_cases i
        · exact (sub_eq_zero.mp hx).symm
        · exact (sub_eq_zero.mp hy0).symm
      refine ⟨(X 1 - U 1) / (V 1 - U 1), ?_⟩
      ext i
      fin_cases i
      · change AffineMap.lineMap U V ((X 1 - U 1) / (V 1 - U 1)) 0 = X 0
        rw [lineMap_coord]
        have hX0 : X 0 = U 0 := by
          have hmul : (V 1 - U 1) * (X 0 - U 0) = 0 := by
            linear_combination -hdet + (X 1 - U 1) * hx
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hy)
        rw [hX0]
        linear_combination ((X 1 - U 1) / (V 1 - U 1)) * hx
      · change AffineMap.lineMap U V ((X 1 - U 1) / (V 1 - U 1)) 1 = X 1
        rw [lineMap_coord]
        field_simp
        ring
    · refine ⟨(X 0 - U 0) / (V 0 - U 0), ?_⟩
      ext i
      fin_cases i
      · change AffineMap.lineMap U V ((X 0 - U 0) / (V 0 - U 0)) 0 = X 0
        rw [lineMap_coord]
        field_simp
        ring
      · change AffineMap.lineMap U V ((X 0 - U 0) / (V 0 - U 0)) 1 = X 1
        rw [lineMap_coord]
        apply mul_right_cancel₀ hx
        have hsimp :
            ((1 - (X 0 - U 0) / (V 0 - U 0)) * U 1 +
              (X 0 - U 0) / (V 0 - U 0) * V 1) * (V 0 - U 0) =
              (V 0 - U 0) * U 1 + (X 0 - U 0) * (V 1 - U 1) := by
          field_simp
          ring
        rw [hsimp]
        linear_combination -hdet

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R45.H1 := by
  intro _ _ hB
  refine ⟨?_, ?_⟩
  · intro O P Q ρ t hP hQ
    simp only [lineMap_coord]
    linear_combination (1 - t) * hP + t * hQ
  · intro O₁ O₂ O₃ ρ₁ ρ₂ ρ₃ hdet L₁₂ hL₁₂ L₂₃ hL₂₃ L₃₁ hL₃₁ U₁₂ V₁₂ U₂₃ V₂₃ U₃₁ V₃₁
      hUV₁₂ hU₁₂ hV₁₂ hpU₁₂ hpV₁₂ hUV₂₃ hU₂₃ hV₂₃ hpU₂₃ hpV₂₃ hUV₃₁ hU₃₁ hV₃₁ hpU₃₁ hpV₃₁
    set dx₁₂ : ℝ := O₂ 0 - O₁ 0
    set dy₁₂ : ℝ := O₂ 1 - O₁ 1
    set dx₂₃ : ℝ := O₃ 0 - O₂ 0
    set dy₂₃ : ℝ := O₃ 1 - O₂ 1
    set dx₃₁ : ℝ := O₁ 0 - O₃ 0
    set dy₃₁ : ℝ := O₁ 1 - O₃ 1
    set c₁ : ℝ := O₁ 0 ^ 2 + O₁ 1 ^ 2 - ρ₁
    set c₂ : ℝ := O₂ 0 ^ 2 + O₂ 1 ^ 2 - ρ₂
    set c₃ : ℝ := O₃ 0 ^ 2 + O₃ 1 ^ 2 - ρ₃
    set rhs₁₂ : ℝ := (c₂ - c₁) / 2
    set rhs₂₃ : ℝ := (c₃ - c₂) / 2
    set rhs₃₁ : ℝ := (c₁ - c₃) / 2
    set D : ℝ := dx₁₂ * dy₂₃ - dy₁₂ * dx₂₃
    have hD_eq : D =
        (O₂ 0 - O₁ 0) * (O₃ 1 - O₁ 1) - (O₂ 1 - O₁ 1) * (O₃ 0 - O₁ 0) := by
      dsimp only [D, dx₁₂, dy₁₂, dx₂₃, dy₂₃]
      ring
    have hD : D ≠ 0 := hD_eq.symm ▸ hdet
    have hdir₁₂ : dx₁₂ ≠ 0 ∨ dy₁₂ ≠ 0 := by
      by_cases h0 : dx₁₂ = 0
      · right
        intro h1
        apply hD
        dsimp only [D]
        rw [h0, h1]
        ring
      · exact Or.inl h0
    have hdir₂₃ : dx₂₃ ≠ 0 ∨ dy₂₃ ≠ 0 := by
      by_cases h0 : dx₂₃ = 0
      · right
        intro h1
        apply hD
        dsimp only [D]
        rw [h0, h1]
        ring
      · exact Or.inl h0
    have hdir₃₁ : dx₃₁ ≠ 0 ∨ dy₃₁ ≠ 0 := by
      by_cases h0 : dx₃₁ = 0
      · right
        intro h1
        dsimp only [dx₃₁] at h0
        dsimp only [dy₃₁] at h1
        apply hdet
        linear_combination -(O₂ 0 - O₁ 0) * h1 + (O₂ 1 - O₁ 1) * h0
      · exact Or.inl h0
    have hiff₁₂ : ∀ X : EuclideanSpace ℝ (Fin 2), X ∈ L₁₂ ↔ dx₁₂ * X 0 + dy₁₂ * X 1 = rhs₁₂ :=
      radical_line_iff (hB L₁₂ hL₁₂) hUV₁₂ hU₁₂ hV₁₂ hdir₁₂
        (pow_eq_to_linear hpU₁₂) (pow_eq_to_linear hpV₁₂)
    have hiff₂₃ : ∀ X : EuclideanSpace ℝ (Fin 2), X ∈ L₂₃ ↔ dx₂₃ * X 0 + dy₂₃ * X 1 = rhs₂₃ :=
      radical_line_iff (hB L₂₃ hL₂₃) hUV₂₃ hU₂₃ hV₂₃ hdir₂₃
        (pow_eq_to_linear hpU₂₃) (pow_eq_to_linear hpV₂₃)
    have hiff₃₁ : ∀ X : EuclideanSpace ℝ (Fin 2), X ∈ L₃₁ ↔ dx₃₁ * X 0 + dy₃₁ * X 1 = rhs₃₁ :=
      radical_line_iff (hB L₃₁ hL₃₁) hUV₃₁ hU₃₁ hV₃₁ hdir₃₁
        (pow_eq_to_linear hpU₃₁) (pow_eq_to_linear hpV₃₁)
    let R : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![(rhs₁₂ * dy₂₃ - dy₁₂ * rhs₂₃) / D, (dx₁₂ * rhs₂₃ - rhs₁₂ * dx₂₃) / D]
    have hR0 : R 0 = (rhs₁₂ * dy₂₃ - dy₁₂ * rhs₂₃) / D := rfl
    have hR1 : R 1 = (dx₁₂ * rhs₂₃ - rhs₁₂ * dx₂₃) / D := rfl
    have hR₁₂ : dx₁₂ * R 0 + dy₁₂ * R 1 = rhs₁₂ := by
      rw [hR0, hR1]
      field_simp
      dsimp only [D]
      ring
    have hR₂₃ : dx₂₃ * R 0 + dy₂₃ * R 1 = rhs₂₃ := by
      rw [hR0, hR1]
      field_simp
      dsimp only [D]
      ring
    have hR₃₁ : dx₃₁ * R 0 + dy₃₁ * R 1 = rhs₃₁ := by
      have hdx : dx₃₁ = -(dx₁₂ + dx₂₃) := by dsimp only [dx₁₂, dx₂₃, dx₃₁]; ring
      have hdy : dy₃₁ = -(dy₁₂ + dy₂₃) := by dsimp only [dy₁₂, dy₂₃, dy₃₁]; ring
      have hrhs : rhs₃₁ = -(rhs₁₂ + rhs₂₃) := by dsimp only [rhs₁₂, rhs₂₃, rhs₃₁]; ring
      rw [hdx, hdy, hrhs]
      linear_combination -hR₁₂ - hR₂₃
    refine ⟨R, (hiff₁₂ R).mpr hR₁₂, (hiff₂₃ R).mpr hR₂₃, (hiff₃₁ R).mpr hR₃₁, ?_⟩
    intro R' hR'₁₂ hR'₂₃
    have heq₁₂ : dx₁₂ * R' 0 + dy₁₂ * R' 1 = rhs₁₂ := (hiff₁₂ R').mp hR'₁₂
    have heq₂₃ : dx₂₃ * R' 0 + dy₂₃ * R' 1 = rhs₂₃ := (hiff₂₃ R').mp hR'₂₃
    have hmul0 : D * (R' 0 - R 0) = 0 := by
      dsimp only [D]
      linear_combination dy₂₃ * (heq₁₂ - hR₁₂) - dy₁₂ * (heq₂₃ - hR₂₃)
    have hmul1 : D * (R' 1 - R 1) = 0 := by
      dsimp only [D]
      linear_combination dx₁₂ * (heq₂₃ - hR₂₃) - dx₂₃ * (heq₁₂ - hR₁₂)
    have hx : R' 0 = R 0 := sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hD)
    have hy : R' 1 = R 1 := sub_eq_zero.mp ((mul_eq_zero.mp hmul1).resolve_left hD)
    ext i
    fin_cases i
    · exact hx
    · exact hy
