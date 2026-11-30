import OMAReductions.R_Erdos101_erdos_101_R47

open EuclideanGeometry

namespace A8E101R47

lemma lm_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = a i + r * (b i - a i) := by
  simp [AffineMap.lineMap_apply_module]
  ring

lemma line_of {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²} (h : L ∈ linesWithPointsFor 4 S) :
    ∃ a b : ℝ², a ≠ b ∧ L = line[ℝ, a, b] := by
  obtain ⟨⟨p, _, q, _, hpq, he⟩, _⟩ := h
  exact ⟨p, q, hpq, he.symm⟩

lemma cross_zero (a b P Q R : ℝ²) (hP : P ∈ line[ℝ, a, b]) (hQ : Q ∈ line[ℝ, a, b])
    (hR : R ∈ line[ℝ, a, b]) : (Q 0 - P 0) * (R 1 - P 1) - (Q 1 - P 1) * (R 0 - P 0) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hP hQ hR
  obtain ⟨u, rfl⟩ := hP
  obtain ⟨v, rfl⟩ := hQ
  obtain ⟨w, rfl⟩ := hR
  simp only [lm_coord]
  ring

lemma sss (x y z : ℝ) : x - z - (y - z) = x - y := by ring

lemma sq_sum_pos (x y : ℝ) (h : x ≠ 0 ∨ y ≠ 0) : 0 < x ^ 2 + y ^ 2 := by
  rcases h with h | h
  · have := mul_self_pos.2 h
    nlinarith [sq_nonneg y]
  · have := mul_self_pos.2 h
    nlinarith [sq_nonneg x]

lemma core (xb yb xc yc xp yp g10 g11 g20 g21 g30 g31 : ℝ)
    (hD : xb * yc - yb * xc ≠ 0)
    (hc1 : (xc - xb) * (g11 - yb) - (yc - yb) * (g10 - xb) = 0)
    (hp1 : (xp - g10) * (xc - xb) + (yp - g11) * (yc - yb) = 0)
    (hc2 : xc * g21 - yc * g20 = 0)
    (hp2 : (xp - g20) * xc + (yp - g21) * yc = 0)
    (hc3 : xb * g31 - yb * g30 = 0)
    (hp3 : (xp - g30) * xb + (yp - g31) * yb = 0) :
    (xb ^ 2 + yb ^ 2) * (xc ^ 2 + yc ^ 2) * ((xc - xb) ^ 2 + (yc - yb) ^ 2) *
        ((g20 - g10) * (g31 - g11) - (g21 - g11) * (g30 - g10)) =
      -((xb * yc - yb * xc) ^ 2) *
        ((xb * yc - yb * xc) * (xp ^ 2 + yp ^ 2) + (xc * yp - yc * xp) * (xb ^ 2 + yb ^ 2) +
          (xp * yb - yp * xb) * (xc ^ 2 + yc ^ 2)) ∧
    (((g20 - g10) * (g31 - g11) - (g21 - g11) * (g30 - g10) = 0) ↔
      (xb * yc - yb * xc) * (xp ^ 2 + yp ^ 2) + (xc * yp - yc * xp) * (xb ^ 2 + yb ^ 2) +
          (xp * yb - yp * xb) * (xc ^ 2 + yc ^ 2) = 0) := by
  have h1x : ((xc - xb) ^ 2 + (yc - yb) ^ 2) * g10 = ((xc - xb) ^ 2 + (yc - yb) ^ 2) * xb +
      ((xp - xb) * (xc - xb) + (yp - yb) * (yc - yb)) * (xc - xb) := by
    linear_combination (-(xc - xb)) * hp1 - (yc - yb) * hc1
  have h1y : ((xc - xb) ^ 2 + (yc - yb) ^ 2) * g11 = ((xc - xb) ^ 2 + (yc - yb) ^ 2) * yb +
      ((xp - xb) * (xc - xb) + (yp - yb) * (yc - yb)) * (yc - yb) := by
    linear_combination (-(yc - yb)) * hp1 + (xc - xb) * hc1
  have h2x : (xc ^ 2 + yc ^ 2) * g20 = (xp * xc + yp * yc) * xc := by
    linear_combination (-xc) * hp2 - yc * hc2
  have h2y : (xc ^ 2 + yc ^ 2) * g21 = (xp * xc + yp * yc) * yc := by
    linear_combination (-yc) * hp2 + xc * hc2
  have h3x : (xb ^ 2 + yb ^ 2) * g30 = (xp * xb + yp * yb) * xb := by
    linear_combination (-xb) * hp3 - yb * hc3
  have h3y : (xb ^ 2 + yb ^ 2) * g31 = (xp * xb + yp * yb) * yb := by
    linear_combination (-yb) * hp3 + xb * hc3
  have key : ∀ s1 s2 s3 : ℝ,
      s3 * s2 * s1 * ((g20 - g10) * (g31 - g11) - (g21 - g11) * (g30 - g10)) =
        s1 * ((s2 * g20) * (s3 * g31) - (s2 * g21) * (s3 * g30)) +
          s2 * ((s3 * g30) * (s1 * g11) - (s3 * g31) * (s1 * g10)) +
          s3 * ((s1 * g10) * (s2 * g21) - (s1 * g11) * (s2 * g20)) := by
    intros
    ring
  have first : (xb ^ 2 + yb ^ 2) * (xc ^ 2 + yc ^ 2) * ((xc - xb) ^ 2 + (yc - yb) ^ 2) *
        ((g20 - g10) * (g31 - g11) - (g21 - g11) * (g30 - g10)) =
      -((xb * yc - yb * xc) ^ 2) *
        ((xb * yc - yb * xc) * (xp ^ 2 + yp ^ 2) + (xc * yp - yc * xp) * (xb ^ 2 + yb ^ 2) +
          (xp * yb - yp * xb) * (xc ^ 2 + yc ^ 2)) := by
    rw [key, h1x, h1y, h2x, h2y, h3x, h3y]
    ring
  have hs3 : 0 < xb ^ 2 + yb ^ 2 := by
    apply sq_sum_pos
    by_contra h
    push Not at h
    apply hD
    rw [h.1, h.2]
    ring
  have hs2 : 0 < xc ^ 2 + yc ^ 2 := by
    apply sq_sum_pos
    by_contra h
    push Not at h
    apply hD
    rw [h.1, h.2]
    ring
  have hs1 : 0 < (xc - xb) ^ 2 + (yc - yb) ^ 2 := by
    apply sq_sum_pos
    by_contra h
    push Not at h
    apply hD
    have e1 : xc = xb := by linarith [h.1]
    have e2 : yc = yb := by linarith [h.2]
    rw [e1, e2]
    ring
  have hS : (xb ^ 2 + yb ^ 2) * (xc ^ 2 + yc ^ 2) * ((xc - xb) ^ 2 + (yc - yb) ^ 2) ≠ 0 :=
    (mul_pos (mul_pos hs3 hs2) hs1).ne'
  have hD2 : (xb * yc - yb * xc) ^ 2 ≠ 0 := pow_ne_zero 2 hD
  refine ⟨first, ⟨fun hX => ?_, fun hQ => ?_⟩⟩
  · rw [hX, mul_zero] at first
    rcases mul_eq_zero.1 first.symm with h | h
    · exact absurd (neg_eq_zero.1 h) hD2
    · exact h
  · rw [hQ, mul_zero] at first
    exact (mul_eq_zero.1 first).resolve_left hS

end A8E101R47

open A8E101R47 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R47.H1 := by
  intro S B hB A B₀ C P F₁ F₂ F₃ hD L₁ h1 L₂ h2 L₃ h3 hB1 hC1 hF1 hp1 hC2 hA2 hF2 hp2
    hA3 hB3 hF3 hp3
  obtain ⟨a1, b1, _, rfl⟩ := line_of (hB L₁ h1)
  obtain ⟨a2, b2, _, rfl⟩ := line_of (hB L₂ h2)
  obtain ⟨a3, b3, _, rfl⟩ := line_of (hB L₃ h3)
  have c1 := cross_zero _ _ B₀ C F₁ hB1 hC1 hF1
  have c2 := cross_zero _ _ A C F₂ hA2 hC2 hF2
  have c3 := cross_zero _ _ A B₀ F₃ hA3 hB3 hF3
  have hcore := core (B₀ 0 - A 0) (B₀ 1 - A 1) (C 0 - A 0) (C 1 - A 1) (P 0 - A 0) (P 1 - A 1)
    (F₁ 0 - A 0) (F₁ 1 - A 1) (F₂ 0 - A 0) (F₂ 1 - A 1) (F₃ 0 - A 0) (F₃ 1 - A 1) hD
    (by linear_combination c1) (by linear_combination hp1) (by linear_combination c2)
    (by linear_combination hp2) (by linear_combination c3) (by linear_combination hp3)
  simp only [sss] at hcore
  exact hcore
