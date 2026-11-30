import OMAReductions.R_Erdos101_erdos_101_R49

namespace A7E101R49

open EuclideanGeometry

lemma ext2 {x y : ℝ²} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma coord (p q : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q r : ℝ²) i = p i + r * (q i - p i) := by
  rw [AffineMap.lineMap_apply]
  simp only [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul]
  ring

lemma line_mem (p q x : ℝ²) (hx : x ∈ line[ℝ, p, q]) :
    -(q 1 - p 1) * (x 0 - p 0) + (q 0 - p 0) * (x 1 - p 1) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hx
  obtain ⟨r, rfl⟩ := hx
  rw [coord, coord]
  ring

lemma det_zero (S : Set ℝ²) (L : AffineSubspace ℝ ℝ²) (hL : L ∈ linesWithPointsFor 4 S)
    (x y z : ℝ²) (hx : x ∈ L) (hy : y ∈ L) (hz : z ∈ L) :
    (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0) = 0 := by
  obtain ⟨⟨p, _, q, _, hpq, h⟩, _⟩ := hL
  subst h
  have ex := line_mem p q x hx
  have ey := line_mem p q y hy
  have ez := line_mem p q z hz
  by_cases h0 : q 0 = p 0
  · have h1 : q 1 - p 1 ≠ 0 := by
      intro h1
      exact hpq (ext2 h0.symm (by linarith))
    have : (-(q 1 - p 1)) * ((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)) = 0 := by
      linear_combination (z 1 - x 1) * (ey - ex) - (y 1 - x 1) * (ez - ex)
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (neg_eq_zero.mp h) h1
    · exact h
  · have h0' : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr h0
    have : (q 0 - p 0) * ((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)) = 0 := by
      linear_combination (y 0 - x 0) * (ez - ex) - (z 0 - x 0) * (ey - ex)
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h h0'
    · exact h

lemma solve2 (u0 u1 w0 w1 q0 q1 r0 r1 x y : ℝ)
    (E1 : u0 * (y - q1) - u1 * (x - q0) = 0) (E2 : w0 * (y - r1) - w1 * (x - r0) = 0)
    (hm : u0 * w1 - u1 * w0 ≠ 0) :
    x = (u0 * w0 * (q1 - r1) - w0 * u1 * q0 + u0 * w1 * r0) / (u0 * w1 - u1 * w0) ∧
    y = (u0 * w1 * q1 - u1 * w0 * r1 - u1 * w1 * (q0 - r0)) / (u0 * w1 - u1 * w0) := by
  constructor
  · rw [eq_div_iff hm]
    linear_combination w0 * E1 - u0 * E2
  · rw [eq_div_iff hm]
    linear_combination w1 * E1 - u1 * E2

lemma bary (r1 r2 r3 s1 t1 s2 t2 s3 t3 : ℝ)
    (h2 : 1 - r2 + r1 * r2 ≠ 0) (h3 : 1 - r3 + r2 * r3 ≠ 0) (h1 : 1 - r1 + r3 * r1 ≠ 0)
    (f1a : ((0 : ℝ) - 1) * (t1 - 0) - ((1 - r2) - 0) * (s1 - 1) = 0)
    (f1b : (r3 - 0) * (t1 - 1) - ((0 : ℝ) - 1) * (s1 - 0) = 0)
    (f2a : (r3 - 0) * (t2 - 1) - ((0 : ℝ) - 1) * (s2 - 0) = 0)
    (f2b : ((1 - r1) - 0) * (t2 - 0) - (r1 - 0) * (s2 - 0) = 0)
    (f3a : ((1 - r1) - 0) * (t3 - 0) - (r1 - 0) * (s3 - 0) = 0)
    (f3b : ((0 : ℝ) - 1) * (t3 - 0) - ((1 - r2) - 0) * (s3 - 1) = 0) :
    (1 - r2 + r1 * r2) * (1 - r3 + r2 * r3) * (1 - r1 + r3 * r1) *
      ((s2 - s1) * (t3 - t1) - (t2 - t1) * (s3 - s1)) =
      (r1 * r2 * r3 - (1 - r1) * (1 - r2) * (1 - r3)) ^ 2 := by
  have hm1 : ((0 : ℝ) - 1) * ((0 : ℝ) - 1) - ((1 - r2) - 0) * (r3 - 0) = 1 - r3 + r2 * r3 := by
    ring
  have hm2 : (r3 - 0) * (r1 - 0) - ((0 : ℝ) - 1) * ((1 - r1) - 0) = (1 - r1 + r3 * r1) := by ring
  have hm3 : ((1 - r1) - 0) * ((1 - r2) - 0) - (r1 - 0) * ((0 : ℝ) - 1) = (1 - r2 + r1 * r2) := by
    ring
  obtain ⟨s10, s11⟩ := solve2 _ _ _ _ _ _ _ _ _ _ f1a f1b
    (by rw [hm1]; exact h3)
  obtain ⟨s20, s21⟩ := solve2 _ _ _ _ _ _ _ _ _ _ f2a f2b (by rw [hm2]; exact h1)
  obtain ⟨s30, s31⟩ := solve2 _ _ _ _ _ _ _ _ _ _ f3a f3b (by rw [hm3]; exact h2)
  rw [hm1] at s10 s11
  rw [hm2] at s20 s21
  rw [hm3] at s30 s31
  rw [s10, s11, s20, s21, s30, s31]
  generalize hD1 : 1 - r1 + r3 * r1 = D1 at h1 ⊢
  generalize hD2 : 1 - r2 + r1 * r2 = D2 at h2 ⊢
  generalize hD3 : 1 - r3 + r2 * r3 = D3 at h3 ⊢
  field_simp
  subst hD1 hD2 hD3
  ring

lemma decomp (u0 u1 v0 v1 z0 z1 : ℝ) (hD : u0 * v1 - u1 * v0 ≠ 0) :
    z0 = (z0 * v1 - z1 * v0) / (u0 * v1 - u1 * v0) * u0 +
      (u0 * z1 - u1 * z0) / (u0 * v1 - u1 * v0) * v0 ∧
    z1 = (z0 * v1 - z1 * v0) / (u0 * v1 - u1 * v0) * u1 +
      (u0 * z1 - u1 * z0) / (u0 * v1 - u1 * v0) * v1 := by
  constructor
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD]
    ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD]
    ring

lemma routh (a0 a1 b0 b1 c0 c1 r1 r2 r3 p10 p11 p20 p21 p30 p31 : ℝ)
    (hΔ : (b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0) ≠ 0)
    (h2 : 1 - r2 + r1 * r2 ≠ 0) (h3 : 1 - r3 + r2 * r3 ≠ 0) (h1 : 1 - r1 + r3 * r1 ≠ 0)
    (e1a : ((c0 + r2 * (a0 - c0)) - b0) * (p11 - b1) - ((c1 + r2 * (a1 - c1)) - b1) * (p10 - b0) = 0)
    (e1b : ((a0 + r3 * (b0 - a0)) - c0) * (p11 - c1) - ((a1 + r3 * (b1 - a1)) - c1) * (p10 - c0) = 0)
    (e2a : ((a0 + r3 * (b0 - a0)) - c0) * (p21 - c1) - ((a1 + r3 * (b1 - a1)) - c1) * (p20 - c0) = 0)
    (e2b : ((b0 + r1 * (c0 - b0)) - a0) * (p21 - a1) - ((b1 + r1 * (c1 - b1)) - a1) * (p20 - a0) = 0)
    (e3a : ((b0 + r1 * (c0 - b0)) - a0) * (p31 - a1) - ((b1 + r1 * (c1 - b1)) - a1) * (p30 - a0) = 0)
    (e3b : ((c0 + r2 * (a0 - c0)) - b0) * (p31 - b1) - ((c1 + r2 * (a1 - c1)) - b1) * (p30 - b0) = 0) :
    (1 - r2 + r1 * r2) * (1 - r3 + r2 * r3) * (1 - r1 + r3 * r1) *
      ((p20 - p10) * (p31 - p11) - (p21 - p11) * (p30 - p10)) =
      (r1 * r2 * r3 - (1 - r1) * (1 - r2) * (1 - r3)) ^ 2 *
        ((b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0)) := by
  have hco : ∀ x y : ℝ, ∃ s t : ℝ, x = a0 + s * (b0 - a0) + t * (c0 - a0) ∧
      y = a1 + s * (b1 - a1) + t * (c1 - a1) := by
    intro x y
    obtain ⟨h0, h1⟩ := decomp (b0 - a0) (b1 - a1) (c0 - a0) (c1 - a1) (x - a0) (y - a1) hΔ
    exact ⟨((x - a0) * (c1 - a1) - (y - a1) * (c0 - a0)) /
        ((b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0)),
      ((b0 - a0) * (y - a1) - (b1 - a1) * (x - a0)) /
        ((b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0)), by linarith, by linarith⟩
  obtain ⟨s1, t1, rfl, rfl⟩ := hco p10 p11
  obtain ⟨s2, t2, rfl, rfl⟩ := hco p20 p21
  obtain ⟨s3, t3, rfl, rfl⟩ := hco p30 p31
  set Δ := (b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0) with hΔdef
  have cancel : ∀ F : ℝ, Δ * F = 0 → F = 0 := fun F h =>
    (mul_eq_zero.mp h).resolve_left hΔ
  have f1a := cancel (((0 : ℝ) - 1) * (t1 - 0) - ((1 - r2) - 0) * (s1 - 1))
    (by rw [hΔdef]; linear_combination e1a)
  have f1b := cancel ((r3 - 0) * (t1 - 1) - ((0 : ℝ) - 1) * (s1 - 0))
    (by rw [hΔdef]; linear_combination e1b)
  have f2a := cancel ((r3 - 0) * (t2 - 1) - ((0 : ℝ) - 1) * (s2 - 0))
    (by rw [hΔdef]; linear_combination e2a)
  have f2b := cancel (((1 - r1) - 0) * (t2 - 0) - (r1 - 0) * (s2 - 0))
    (by rw [hΔdef]; linear_combination e2b)
  have f3a := cancel (((1 - r1) - 0) * (t3 - 0) - (r1 - 0) * (s3 - 0))
    (by rw [hΔdef]; linear_combination e3a)
  have f3b := cancel (((0 : ℝ) - 1) * (t3 - 0) - ((1 - r2) - 0) * (s3 - 1))
    (by rw [hΔdef]; linear_combination e3b)
  have key := bary r1 r2 r3 s1 t1 s2 t2 s3 t3 h2 h3 h1 f1a f1b f2a f2b f3a f3b
  rw [hΔdef]
  linear_combination ((b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0)) * key

end A7E101R49

open A7E101R49 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R49.H1 := by
  intro S B hB A B₀ C P₁ P₂ P₃ hΔ L₁ hL₁ L₂ hL₂ L₃ hL₃ r₁ r₂ r₃ h2 h3 h1
    hA hX1 hB₀ hX2 hC hX3 hP1a hP1b hP2a hP2b hP3a hP3b
  have l1 := hB L₁ hL₁
  have l2 := hB L₂ hL₂
  have l3 := hB L₃ hL₃
  have e1a := det_zero _ _ l2 _ _ _ hB₀ hX2 hP1a
  have e1b := det_zero _ _ l3 _ _ _ hC hX3 hP1b
  have e2a := det_zero _ _ l3 _ _ _ hC hX3 hP2a
  have e2b := det_zero _ _ l1 _ _ _ hA hX1 hP2b
  have e3a := det_zero _ _ l1 _ _ _ hA hX1 hP3a
  have e3b := det_zero _ _ l2 _ _ _ hB₀ hX2 hP3b
  simp only [coord] at e1a e1b e2a e2b e3a e3b
  have key := routh (A 0) (A 1) (B₀ 0) (B₀ 1) (C 0) (C 1) r₁ r₂ r₃ (P₁ 0) (P₁ 1) (P₂ 0) (P₂ 1)
    (P₃ 0) (P₃ 1) hΔ h2 h3 h1 e1a e1b e2a e2b e3a e3b
  refine ⟨key, fun hr1 hr2 hr3 => ?_⟩
  subst hr1 hr2 hr3
  norm_num at key
  linarith
