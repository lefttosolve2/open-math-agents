import OMAReductions.R_Erdos101_erdos_101_R45
import Mathlib

-- Step Erdos101.erdos_101.R45.H1: hypothesis H1 of reduction Erdos101.erdos_101.R45
-- Credit: @ryanchard

open EuclideanGeometry

lemma r45_coord (X Y : ℝ²) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap X Y t) i = X i + t * (Y i - X i) := by
  simp [AffineMap.lineMap_apply_module']
  ring

/-- An affine function vanishing at two distinct points of a determined line vanishes on it. -/
lemma r45_vanish (S : Set ℝ²) (L : AffineSubspace ℝ ℝ²) (hL : L ∈ linesWithPointsFor 4 S)
    (g : ℝ² → ℝ) (k0 k1 k2 : ℝ) (hg : ∀ X : ℝ², g X = k0 * X 0 + k1 * X 1 + k2)
    (U V : ℝ²) (hUV : U ≠ V) (hU : U ∈ L) (hV : V ∈ L) (gU : g U = 0) (gV : g V = 0) :
    ∀ X ∈ L, g X = 0 := by
  dsimp only [linesWithPointsFor] at hL
  obtain ⟨⟨p, _, q, _, _, rfl⟩, _⟩ := hL
  have hlin : ∀ r : ℝ, g (AffineMap.lineMap p q r) = g p + r * (g q - g p) := by
    intro r
    rw [hg, hg, hg, r45_coord, r45_coord]
    ring
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hU hV
  obtain ⟨u, rfl⟩ := hU
  obtain ⟨v, rfl⟩ := hV
  rw [hlin] at gU gV
  have huv : u ≠ v := by
    intro h
    apply hUV
    rw [h]
  have hd : (u - v) * (g q - g p) = 0 := by linear_combination gU - gV
  have hqp : g q - g p = 0 := by
    rcases mul_eq_zero.mp hd with h | h
    · exact absurd (sub_eq_zero.mp h) huv
    · exact h
  have hp0 : g p = 0 := by
    have := gU
    rw [hqp, mul_zero, add_zero] at this
    exact this
  intro X hX
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hX
  obtain ⟨r, rfl⟩ := hX
  rw [hlin, hqp, hp0]
  ring

/-- Conversely, a zero of a nonconstant affine function lies on a determined line on which the
function vanishes. -/
lemma r45_mem (S : Set ℝ²) (L : AffineSubspace ℝ ℝ²) (hL : L ∈ linesWithPointsFor 4 S)
    (g : ℝ² → ℝ) (k0 k1 k2 : ℝ) (hg : ∀ X : ℝ², g X = k0 * X 0 + k1 * X 1 + k2)
    (hk : k0 ^ 2 + k1 ^ 2 ≠ 0) (hvan : ∀ X ∈ L, g X = 0) (R : ℝ²) (hR : g R = 0) : R ∈ L := by
  dsimp only [linesWithPointsFor] at hL
  obtain ⟨⟨p, _, q, _, hpq, rfl⟩, _⟩ := hL
  have gp := hvan p (left_mem_affineSpan_pair _ _ _)
  have gq := hvan q (right_mem_affineSpan_pair _ _ _)
  rw [hg] at gp gq hR
  obtain ⟨d0, hd0⟩ : ∃ d0 : ℝ, d0 = q 0 - p 0 := ⟨_, rfl⟩
  obtain ⟨d1, hd1⟩ : ∃ d1 : ℝ, d1 = q 1 - p 1 := ⟨_, rfl⟩
  obtain ⟨e0, he0⟩ : ∃ e0 : ℝ, e0 = R 0 - p 0 := ⟨_, rfl⟩
  obtain ⟨e1, he1⟩ : ∃ e1 : ℝ, e1 = R 1 - p 1 := ⟨_, rfl⟩
  have hd : k0 * d0 + k1 * d1 = 0 := by rw [hd0, hd1]; linear_combination gq - gp
  have he : k0 * e0 + k1 * e1 = 0 := by rw [he0, he1]; linear_combination hR - gp
  have hcr0 : (e0 * d1 - e1 * d0) * k0 = 0 := by linear_combination d1 * he - e1 * hd
  have hcr1 : (e0 * d1 - e1 * d0) * k1 = 0 := by linear_combination e0 * hd - d0 * he
  have hcr : e0 * d1 - e1 * d0 = 0 := by
    have hsq : (e0 * d1 - e1 * d0) ^ 2 * (k0 ^ 2 + k1 ^ 2) = 0 := by
      linear_combination (e0 * d1 - e1 * d0) * k0 * hcr0 + (e0 * d1 - e1 * d0) * k1 * hcr1
    rcases mul_eq_zero.mp hsq with h | h
    · exact pow_eq_zero_iff (by norm_num) |>.mp h
    · exact absurd h hk
  have hnz : d0 ^ 2 + d1 ^ 2 ≠ 0 := by
    intro h0
    have a0 : d0 = 0 := by nlinarith [sq_nonneg d0, sq_nonneg d1]
    have a1 : d1 = 0 := by nlinarith [sq_nonneg d0, sq_nonneg d1]
    apply hpq
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]
      linarith
    · simp only [Fin.mk_one, Fin.isValue]
      linarith
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨(e0 * d0 + e1 * d1) / (d0 ^ 2 + d1 ^ 2), ?_⟩
  have key0 : (e0 * d0 + e1 * d1) / (d0 ^ 2 + d1 ^ 2) * d0 = e0 := by
    rw [div_mul_eq_mul_div, div_eq_iff hnz]
    linear_combination (-d1) * hcr
  have key1 : (e0 * d0 + e1 * d1) / (d0 ^ 2 + d1 ^ 2) * d1 = e1 := by
    rw [div_mul_eq_mul_div, div_eq_iff hnz]
    linear_combination d0 * hcr
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, r45_coord]
    rw [← hd0, key0, he0]
    ring
  · simp only [Fin.mk_one, Fin.isValue, r45_coord]
    rw [← hd1, key1, he1]
    ring

lemma r45_sq (x y : ℝ) (h : (2 * x) ^ 2 + (2 * y) ^ 2 = 0) : x = 0 ∧ y = 0 := by
  constructor
  · nlinarith [sq_nonneg x, sq_nonneg y]
  · nlinarith [sq_nonneg x, sq_nonneg y]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R45.H1 := by
  intro S B hB
  refine ⟨?_, ?_⟩
  · intro O P Q ρ t hP hQ
    simp only [r45_coord]
    linear_combination (1 - t) * hP + t * hQ
  · intro O₁ O₂ O₃ ρ₁ ρ₂ ρ₃ hdet L₁₂ hL₁₂ L₂₃ hL₂₃ L₃₁ hL₃₁ U₁₂ V₁₂ U₂₃ V₂₃ U₃₁ V₃₁
      hne₁ hU₁ hV₁ eU₁ eV₁ hne₂ hU₂ hV₂ eU₂ eV₂ hne₃ hU₃ hV₃ eU₃ eV₃
    let f : ℝ² → ℝ² → ℝ → ℝ := fun O X ρ => (X 0 - O 0) ^ 2 + (X 1 - O 1) ^ 2 - ρ
    let g₁ : ℝ² → ℝ := fun X => f O₁ X ρ₁ - f O₂ X ρ₂
    let g₂ : ℝ² → ℝ := fun X => f O₂ X ρ₂ - f O₃ X ρ₃
    let g₃ : ℝ² → ℝ := fun X => f O₃ X ρ₃ - f O₁ X ρ₁
    have hg₁ : ∀ X : ℝ², g₁ X = (2 * (O₂ 0 - O₁ 0)) * X 0 + (2 * (O₂ 1 - O₁ 1)) * X 1 +
        (O₁ 0 ^ 2 + O₁ 1 ^ 2 - ρ₁ - O₂ 0 ^ 2 - O₂ 1 ^ 2 + ρ₂) := by
      intro X; simp only [g₁, f]; ring
    have hg₂ : ∀ X : ℝ², g₂ X = (2 * (O₃ 0 - O₂ 0)) * X 0 + (2 * (O₃ 1 - O₂ 1)) * X 1 +
        (O₂ 0 ^ 2 + O₂ 1 ^ 2 - ρ₂ - O₃ 0 ^ 2 - O₃ 1 ^ 2 + ρ₃) := by
      intro X; simp only [g₂, f]; ring
    have hg₃ : ∀ X : ℝ², g₃ X = (2 * (O₁ 0 - O₃ 0)) * X 0 + (2 * (O₁ 1 - O₃ 1)) * X 1 +
        (O₃ 0 ^ 2 + O₃ 1 ^ 2 - ρ₃ - O₁ 0 ^ 2 - O₁ 1 ^ 2 + ρ₁) := by
      intro X; simp only [g₃, f]; ring
    have v₁ := r45_vanish _ L₁₂ (hB _ hL₁₂) g₁ _ _ _ hg₁ U₁₂ V₁₂ hne₁ hU₁ hV₁
      (by simp only [g₁, f]; linarith) (by simp only [g₁, f]; linarith)
    have v₂ := r45_vanish _ L₂₃ (hB _ hL₂₃) g₂ _ _ _ hg₂ U₂₃ V₂₃ hne₂ hU₂ hV₂
      (by simp only [g₂, f]; linarith) (by simp only [g₂, f]; linarith)
    have v₃ := r45_vanish _ L₃₁ (hB _ hL₃₁) g₃ _ _ _ hg₃ U₃₁ V₃₁ hne₃ hU₃ hV₃
      (by simp only [g₃, f]; linarith) (by simp only [g₃, f]; linarith)
    obtain ⟨k0, hk0⟩ : ∃ k0 : ℝ, k0 = 2 * (O₂ 0 - O₁ 0) := ⟨_, rfl⟩
    obtain ⟨k1, hk1⟩ : ∃ k1 : ℝ, k1 = 2 * (O₂ 1 - O₁ 1) := ⟨_, rfl⟩
    obtain ⟨p0, hp0⟩ : ∃ p0 : ℝ, p0 = 2 * (O₃ 0 - O₂ 0) := ⟨_, rfl⟩
    obtain ⟨p1, hp1⟩ : ∃ p1 : ℝ, p1 = 2 * (O₃ 1 - O₂ 1) := ⟨_, rfl⟩
    obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = O₁ 0 ^ 2 + O₁ 1 ^ 2 - ρ₁ - O₂ 0 ^ 2 - O₂ 1 ^ 2 + ρ₂ :=
      ⟨_, rfl⟩
    obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = O₂ 0 ^ 2 + O₂ 1 ^ 2 - ρ₂ - O₃ 0 ^ 2 - O₃ 1 ^ 2 + ρ₃ :=
      ⟨_, rfl⟩
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = k0 * p1 - k1 * p0 := ⟨_, rfl⟩
    have hdetD : D = 4 * ((O₂ 0 - O₁ 0) * (O₃ 1 - O₁ 1) - (O₂ 1 - O₁ 1) * (O₃ 0 - O₁ 0)) := by
      rw [hD, hk0, hk1, hp0, hp1]
      ring
    have hDne : D ≠ 0 := by
      intro h
      apply hdet
      linear_combination (1 / 4 : ℝ) * h - (1 / 4 : ℝ) * hdetD
    have hk₁ : (2 * (O₂ 0 - O₁ 0)) ^ 2 + (2 * (O₂ 1 - O₁ 1)) ^ 2 ≠ 0 := by
      intro h
      obtain ⟨z0, z1⟩ := r45_sq _ _ h
      apply hdet
      linear_combination (O₃ 1 - O₁ 1) * z0 - (O₃ 0 - O₁ 0) * z1
    have hk₂ : (2 * (O₃ 0 - O₂ 0)) ^ 2 + (2 * (O₃ 1 - O₂ 1)) ^ 2 ≠ 0 := by
      intro h
      obtain ⟨z0, z1⟩ := r45_sq _ _ h
      apply hdet
      linear_combination (-(O₂ 1 - O₁ 1)) * z0 + (O₂ 0 - O₁ 0) * z1
    have hk₃ : (2 * (O₁ 0 - O₃ 0)) ^ 2 + (2 * (O₁ 1 - O₃ 1)) ^ 2 ≠ 0 := by
      intro h
      obtain ⟨z0, z1⟩ := r45_sq _ _ h
      apply hdet
      linear_combination (O₂ 1 - O₁ 1) * z0 - (O₂ 0 - O₁ 0) * z1
    have lg₁ : ∀ X : ℝ², g₁ X = k0 * X 0 + k1 * X 1 + c₁ := by
      intro X; rw [hg₁, hk0, hk1, hc₁]
    have lg₂ : ∀ X : ℝ², g₂ X = p0 * X 0 + p1 * X 1 + c₂ := by
      intro X; rw [hg₂, hp0, hp1, hc₂]
    let R : ℝ² := WithLp.toLp 2 ![(-c₁ * p1 + c₂ * k1) / D, (-k0 * c₂ + p0 * c₁) / D]
    have R0 : R 0 = (-c₁ * p1 + c₂ * k1) / D := rfl
    have R1 : R 1 = (-k0 * c₂ + p0 * c₁) / D := rfl
    have gR₁ : g₁ R = 0 := by
      rw [lg₁, R0, R1]
      field_simp
      rw [hD]
      ring
    have gR₂ : g₂ R = 0 := by
      rw [lg₂, R0, R1]
      field_simp
      rw [hD]
      ring
    have gR₃ : g₃ R = 0 := by
      have : g₃ R = -(g₁ R + g₂ R) := by simp only [g₁, g₂, g₃]; ring
      rw [this, gR₁, gR₂]
      ring
    refine ⟨R, r45_mem _ L₁₂ (hB _ hL₁₂) g₁ _ _ _ hg₁ hk₁ v₁ R gR₁,
      r45_mem _ L₂₃ (hB _ hL₂₃) g₂ _ _ _ hg₂ hk₂ v₂ R gR₂,
      r45_mem _ L₃₁ (hB _ hL₃₁) g₃ _ _ _ hg₃ hk₃ v₃ R gR₃, ?_⟩
    intro R' h₁ h₂
    have q₁ := v₁ R' h₁
    have q₂ := v₂ R' h₂
    rw [lg₁] at q₁ gR₁
    rw [lg₂] at q₂ gR₂
    have s0 : D * (R' 0 - R 0) = 0 := by
      rw [hD]
      linear_combination p1 * (q₁ - gR₁) - k1 * (q₂ - gR₂)
    have s1 : D * (R' 1 - R 1) = 0 := by
      rw [hD]
      linear_combination k0 * (q₂ - gR₂) - p0 * (q₁ - gR₁)
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]
      have := (mul_eq_zero.mp s0).resolve_left hDne
      linarith
    · simp only [Fin.mk_one, Fin.isValue]
      have := (mul_eq_zero.mp s1).resolve_left hDne
      linarith
