import OMAReductions.R_Erdos101_erdos_101_R46

open EuclideanGeometry

namespace A8E101R46

lemma lm_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = a i + r * (b i - a i) := by
  simp [AffineMap.lineMap_apply_module]
  ring

lemma line_of {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²} (h : L ∈ linesWithPointsFor 4 S) :
    ∃ a b : ℝ², a ≠ b ∧ L = line[ℝ, a, b] := by
  obtain ⟨⟨p, _, q, _, hpq, he⟩, _⟩ := h
  exact ⟨p, q, hpq, he.symm⟩

lemma dist_lm (a b : ℝ²) (u v : ℝ) :
    ((AffineMap.lineMap a b u) 0 - (AffineMap.lineMap a b v) 0) ^ 2 +
        ((AffineMap.lineMap a b u) 1 - (AffineMap.lineMap a b v) 1) ^ 2 =
      (u - v) ^ 2 * ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) := by
  simp only [lm_coord]
  ring

lemma ptol (u0 u1 u2 u3 w : ℝ) :
    ((u0 - u1) ^ 2 * w * ((u2 - u3) ^ 2 * w) + (u0 - u2) ^ 2 * w * ((u1 - u3) ^ 2 * w) -
        (u0 - u3) ^ 2 * w * ((u1 - u2) ^ 2 * w)) ^ 2 =
      4 * ((u0 - u1) ^ 2 * w * ((u2 - u3) ^ 2 * w)) *
        ((u0 - u2) ^ 2 * w * ((u1 - u3) ^ 2 * w)) := by
  have e1 : (u0 - u1) ^ 2 * w * ((u2 - u3) ^ 2 * w) = ((u0 - u1) * (u2 - u3) * w) ^ 2 := by ring
  have e2 : (u0 - u2) ^ 2 * w * ((u1 - u3) ^ 2 * w) = ((u0 - u2) * (u1 - u3) * w) ^ 2 := by ring
  have e3 : (u0 - u3) ^ 2 * w * ((u1 - u2) ^ 2 * w) =
      ((u0 - u2) * (u1 - u3) * w - (u0 - u1) * (u2 - u3) * w) ^ 2 := by ring
  rw [e1, e2, e3]
  generalize (u0 - u1) * (u2 - u3) * w = x
  generalize (u0 - u2) * (u1 - u3) * w = y
  ring

lemma cross_zero (a b P Q R : ℝ²) (hP : P ∈ line[ℝ, a, b]) (hQ : Q ∈ line[ℝ, a, b])
    (hR : R ∈ line[ℝ, a, b]) : (Q 0 - P 0) * (R 1 - P 1) - (Q 1 - P 1) * (R 0 - P 0) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hP hQ hR
  obtain ⟨u, rfl⟩ := hP
  obtain ⟨v, rfl⟩ := hQ
  obtain ⟨w, rfl⟩ := hR
  simp only [lm_coord]
  ring

lemma menelaus (a b A B₀ C : ℝ²) (r s t : ℝ)
    (hD : (B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0) ≠ 0)
    (hX : AffineMap.lineMap B₀ C r ∈ line[ℝ, a, b]) (hY : AffineMap.lineMap C A s ∈ line[ℝ, a, b])
    (hZ : AffineMap.lineMap A B₀ t ∈ line[ℝ, a, b]) :
    r * s * t + (1 - r) * (1 - s) * (1 - t) = 0 := by
  have hc := cross_zero a b _ _ _ hX hY hZ
  simp only [lm_coord] at hc
  have : (r * s * t + (1 - r) * (1 - s) * (1 - t)) *
      ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) = 0 := by
    linear_combination hc
  exact (mul_eq_zero.1 this).resolve_right hD

end A8E101R46

open A8E101R46 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R46.H1 := by
  intro S B hB
  refine ⟨?_, ?_⟩
  · intro L hL p₀ p₁ p₂ p₃ h0 h1 h2 h3
    obtain ⟨a, b, _, rfl⟩ := line_of (hB L hL)
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at h0 h1 h2 h3
    obtain ⟨u0, rfl⟩ := h0
    obtain ⟨u1, rfl⟩ := h1
    obtain ⟨u2, rfl⟩ := h2
    obtain ⟨u3, rfl⟩ := h3
    simp only [dist_lm]
    exact ptol _ _ _ _ _
  · intro A B₀ C hD L₁ h1 L₂ h2 r₁ s₁ t₁ r₂ s₂ t₂ hX1 hY1 hZ1 hX2 hY2 hZ2
    obtain ⟨a1, b1, _, rfl⟩ := line_of (hB L₁ h1)
    obtain ⟨a2, b2, _, rfl⟩ := line_of (hB L₂ h2)
    have m1 := menelaus a1 b1 A B₀ C r₁ s₁ t₁ hD hX1 hY1 hZ1
    have m2 := menelaus a2 b2 A B₀ C r₂ s₂ t₂ hD hX2 hY2 hZ2
    linear_combination (r₂ * s₂ * t₂) * m1 - ((1 - r₁) * (1 - s₁) * (1 - t₁)) * m2
