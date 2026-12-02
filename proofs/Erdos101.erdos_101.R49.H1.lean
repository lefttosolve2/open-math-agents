import OMAReductions.R_Erdos101_erdos_101_R49

-- Step Erdos101.erdos_101.R49.H1: hypothesis H1 of reduction Erdos101.erdos_101.R49

open EuclideanGeometry

lemma oma101_lm (p q : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q r : ℝ²) i = p i + r * (q i - p i) := by
  rw [AffineMap.lineMap_apply_module']
  simp
  ring

lemma oma101_col (L : AffineSubspace ℝ ℝ²) (hL : ∃ p q : ℝ², L = line[ℝ, p, q])
    {X Y Z : ℝ²} (hX : X ∈ L) (hY : Y ∈ L) (hZ : Z ∈ L) :
    (Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0) = 0 := by
  obtain ⟨p, q, rfl⟩ := hL
  obtain ⟨a, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hX
  obtain ⟨b, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hY
  obtain ⟨c, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hZ
  simp only [oma101_lm]
  ring

lemma oma101_ncr {x0 x1 y0 y1 z0 z1 a0 a1 u0 u1 v0 v1 xa xb ya yb za zb : ℝ}
    (hx0 : x0 = a0 + xa * u0 + xb * v0) (hx1 : x1 = a1 + xa * u1 + xb * v1)
    (hy0 : y0 = a0 + ya * u0 + yb * v0) (hy1 : y1 = a1 + ya * u1 + yb * v1)
    (hz0 : z0 = a0 + za * u0 + zb * v0) (hz1 : z1 = a1 + za * u1 + zb * v1) :
    (y0 - x0) * (z1 - x1) - (y1 - x1) * (z0 - x0) =
      (u0 * v1 - u1 * v0) * ((ya - xa) * (zb - xb) - (yb - xb) * (za - xa)) := by
  subst hx0 hx1 hy0 hy1 hz0 hz1
  ring

lemma oma101_ncr0 {x0 x1 y0 y1 z0 z1 a0 a1 u0 u1 v0 v1 xa xb ya yb za zb : ℝ}
    (hx0 : x0 = a0 + xa * u0 + xb * v0) (hx1 : x1 = a1 + xa * u1 + xb * v1)
    (hy0 : y0 = a0 + ya * u0 + yb * v0) (hy1 : y1 = a1 + ya * u1 + yb * v1)
    (hz0 : z0 = a0 + za * u0 + zb * v0) (hz1 : z1 = a1 + za * u1 + zb * v1)
    (hΔ : u0 * v1 - u1 * v0 ≠ 0)
    (hc : (y0 - x0) * (z1 - x1) - (y1 - x1) * (z0 - x0) = 0) :
    (ya - xa) * (zb - xb) - (yb - xb) * (za - xa) = 0 := by
  rw [oma101_ncr hx0 hx1 hy0 hy1 hz0 hz1] at hc
  exact (mul_eq_zero.mp hc).resolve_left hΔ

lemma oma101_dec (p0 p1 a0 a1 u0 u1 v0 v1 : ℝ) (h : u0 * v1 - u1 * v0 ≠ 0) :
    ∃ a b : ℝ, p0 = a0 + a * u0 + b * v0 ∧ p1 = a1 + a * u1 + b * v1 := by
  refine ⟨((p0 - a0) * v1 - (p1 - a1) * v0) / (u0 * v1 - u1 * v0),
    (u0 * (p1 - a1) - u1 * (p0 - a0)) / (u0 * v1 - u1 * v0), ?_, ?_⟩
  · have key : ((p0 - a0) * v1 - (p1 - a1) * v0) * u0 + (u0 * (p1 - a1) - u1 * (p0 - a0)) * v0 =
        (p0 - a0) * (u0 * v1 - u1 * v0) := by ring
    calc p0 = a0 + (p0 - a0) * (u0 * v1 - u1 * v0) / (u0 * v1 - u1 * v0) := by
          rw [mul_div_assoc, div_self h]; ring
      _ = _ := by rw [← key]; ring
  · have key : ((p0 - a0) * v1 - (p1 - a1) * v0) * u1 + (u0 * (p1 - a1) - u1 * (p0 - a0)) * v1 =
        (p1 - a1) * (u0 * v1 - u1 * v0) := by ring
    calc p1 = a1 + (p1 - a1) * (u0 * v1 - u1 * v0) / (u0 * v1 - u1 * v0) := by
          rw [mul_div_assoc, div_self h]; ring
      _ = _ := by rw [← key]; ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R49.H1 := by
  intro S B hB A B₀ C P₁ P₂ P₃ hΔ L₁ h1 L₂ h2 L₃ h3 r₁ r₂ r₃ hd2 hd3 hd1
    hA1 hD1 hB2 hD2 hC3 hD3 hP12 hP13 hP23 hP21 hP31 hP32
  have hL : ∀ L ∈ B, ∃ p q : ℝ², L = line[ℝ, p, q] := by
    intro L hLB
    obtain ⟨⟨p, _, q, _, _, he⟩, _⟩ := hB L hLB
    exact ⟨p, q, he.symm⟩
  have hL1 := hL L₁ h1
  have hL2 := hL L₂ h2
  have hL3 := hL L₃ h3
  have dec : ∀ P : ℝ², ∃ a b : ℝ,
      P 0 = A 0 + a * (B₀ 0 - A 0) + b * (C 0 - A 0) ∧
      P 1 = A 1 + a * (B₀ 1 - A 1) + b * (C 1 - A 1) := fun P =>
    oma101_dec (P 0) (P 1) (A 0) (A 1) _ _ _ _ hΔ
  obtain ⟨a₁, b₁, ha₁, hb₁⟩ := dec P₁
  obtain ⟨a₂, b₂, ha₂, hb₂⟩ := dec P₂
  obtain ⟨a₃, b₃, ha₃, hb₃⟩ := dec P₃
  have e2a := oma101_ncr0 (a0 := A 0) (a1 := A 1) (xa := 0) (xb := 0) (ya := 1 - r₁)
    (yb := r₁) (za := a₂) (zb := b₂) (by ring) (by ring) (by rw [oma101_lm]; ring)
    (by rw [oma101_lm]; ring) ha₂ hb₂ hΔ (oma101_col L₁ hL1 hA1 hD1 hP21)
  have e3a := oma101_ncr0 (a0 := A 0) (a1 := A 1) (xa := 0) (xb := 0) (ya := 1 - r₁)
    (yb := r₁) (za := a₃) (zb := b₃) (by ring) (by ring) (by rw [oma101_lm]; ring)
    (by rw [oma101_lm]; ring) ha₃ hb₃ hΔ (oma101_col L₁ hL1 hA1 hD1 hP31)
  have f1 := oma101_ncr0 (a0 := A 0) (a1 := A 1) (xa := 1) (xb := 0) (ya := 0)
    (yb := 1 - r₂) (za := a₁) (zb := b₁) (by ring) (by ring) (by rw [oma101_lm]; ring)
    (by rw [oma101_lm]; ring) ha₁ hb₁ hΔ (oma101_col L₂ hL2 hB2 hD2 hP12)
  have f3 := oma101_ncr0 (a0 := A 0) (a1 := A 1) (xa := 1) (xb := 0) (ya := 0)
    (yb := 1 - r₂) (za := a₃) (zb := b₃) (by ring) (by ring) (by rw [oma101_lm]; ring)
    (by rw [oma101_lm]; ring) ha₃ hb₃ hΔ (oma101_col L₂ hL2 hB2 hD2 hP32)
  have g1 := oma101_ncr0 (a0 := A 0) (a1 := A 1) (xa := 0) (xb := 1) (ya := r₃)
    (yb := 0) (za := a₁) (zb := b₁) (by ring) (by ring) (by rw [oma101_lm]; ring)
    (by rw [oma101_lm]; ring) ha₁ hb₁ hΔ (oma101_col L₃ hL3 hC3 hD3 hP13)
  have g2 := oma101_ncr0 (a0 := A 0) (a1 := A 1) (xa := 0) (xb := 1) (ya := r₃)
    (yb := 0) (za := a₂) (zb := b₂) (by ring) (by ring) (by rw [oma101_lm]; ring)
    (by rw [oma101_lm]; ring) ha₂ hb₂ hΔ (oma101_col L₃ hL3 hC3 hD3 hP23)
  have s_a1 : a₁ * (1 - r₃ + r₂ * r₃) = r₂ * r₃ := by linear_combination r₃ * f1 + g1
  have s_b1 : b₁ * (1 - r₃ + r₂ * r₃) = (1 - r₂) * (1 - r₃) := by
    linear_combination -(1 - r₂) * g1 - f1
  have s_b2 : b₂ * (1 - r₁ + r₃ * r₁) = r₁ * r₃ := by linear_combination r₁ * g2 + e2a
  have s_a2 : a₂ * (1 - r₁ + r₃ * r₁) = r₃ * (1 - r₁) := by
    linear_combination (1 - r₁) * g2 - r₃ * e2a
  have s_a3 : a₃ * (1 - r₂ + r₁ * r₂) = (1 - r₁) * (1 - r₂) := by
    linear_combination -(1 - r₁) * f3 - e3a
  have s_b3 : b₃ * (1 - r₂ + r₁ * r₂) = r₁ * (1 - r₂) := by
    linear_combination -r₁ * f3 + (1 - r₂) * e3a
  have qa1 : a₁ = r₂ * r₃ / (1 - r₃ + r₂ * r₃) := by
    rw [eq_div_iff hd3]; linear_combination s_a1
  have qb1 : b₁ = (1 - r₂) * (1 - r₃) / (1 - r₃ + r₂ * r₃) := by
    rw [eq_div_iff hd3]; linear_combination s_b1
  have qa2 : a₂ = r₃ * (1 - r₁) / (1 - r₁ + r₃ * r₁) := by
    rw [eq_div_iff hd1]; linear_combination s_a2
  have qb2 : b₂ = r₁ * r₃ / (1 - r₁ + r₃ * r₁) := by
    rw [eq_div_iff hd1]; linear_combination s_b2
  have qa3 : a₃ = (1 - r₁) * (1 - r₂) / (1 - r₂ + r₁ * r₂) := by
    rw [eq_div_iff hd2]; linear_combination s_a3
  have qb3 : b₃ = r₁ * (1 - r₂) / (1 - r₂ + r₁ * r₂) := by
    rw [eq_div_iff hd2]; linear_combination s_b3
  have hc := oma101_ncr ha₁ hb₁ ha₂ hb₂ ha₃ hb₃
  have main : (1 - r₂ + r₁ * r₂) * (1 - r₃ + r₂ * r₃) * (1 - r₁ + r₃ * r₁) *
      ((P₂ 0 - P₁ 0) * (P₃ 1 - P₁ 1) - (P₂ 1 - P₁ 1) * (P₃ 0 - P₁ 0)) =
      (r₁ * r₂ * r₃ - (1 - r₁) * (1 - r₂) * (1 - r₃)) ^ 2 *
        ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) := by
    have hd1' : 1 - r₁ + r₁ * r₃ ≠ 0 := by rwa [mul_comm]
    have hd2' : 1 - r₂ + r₂ * r₁ ≠ 0 := by rwa [mul_comm]
    rw [hc, qa1, qb1, qa2, qb2, qa3, qb3]
    field_simp
    ring
  refine ⟨main, ?_⟩
  rintro rfl rfl rfl
  linear_combination (729 / 49) * main
