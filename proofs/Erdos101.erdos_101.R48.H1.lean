import OMAReductions.R_Erdos101_erdos_101_R48

-- Step Erdos101.erdos_101.R48.H1: hypothesis H1 of reduction Erdos101.erdos_101.R48
-- Credit: @ryanchard
-- The helper lemma lineMap_coord follows the same-named lemma used in other proofs/Erdos101.erdos_101.R5x.H1.lean files.

namespace OMA.P_Erdos101_R48_H1

lemma lineMap_coord (a b : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

lemma ocoord (A B C : EuclideanSpace ℝ (Fin 2)) (α β : ℝ) (i : Fin 2) :
    (A + α • (B - A) + β • (C - A)) i = A i + α * (B i - A i) + β * (C i - A i) := by
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

lemma hcoord (A B C O : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (A + B + C - (2 : ℝ) • O) i = A i + B i + C i - 2 * O i := by
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

lemma ext2 (P Q : EuclideanSpace ℝ (Fin 2)) (h0 : P 0 = Q 0) (h1 : P 1 = Q 1) : P = Q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma param {p q A X U : EuclideanSpace ℝ (Fin 2)} (hA : A ∈ line[ℝ, p, q])
    (hX : X ∈ line[ℝ, p, q]) (hU : U ∈ line[ℝ, p, q]) (hAX : A ≠ X) :
    ∃ t : ℝ, U = AffineMap.lineMap A X t := by
  obtain ⟨α, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hA
  obtain ⟨β, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hX
  obtain ⟨γ, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hU
  have hαβ : β - α ≠ 0 := by
    intro h
    apply hAX
    rw [show β = α by linarith]
  refine ⟨(γ - α) / (β - α), ?_⟩
  apply ext2
  · simp only [lineMap_coord]; field_simp; ring
  · simp only [lineMap_coord]; field_simp; ring

lemma pos_of_ne (A C : EuclideanSpace ℝ (Fin 2)) (h : A ≠ C) :
    0 < (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 := by
  by_contra hle
  push_neg at hle
  have e0 : C 0 = A 0 := by nlinarith [sq_nonneg (C 0 - A 0), sq_nonneg (C 1 - A 1)]
  have e1 : C 1 = A 1 := by nlinarith [sq_nonneg (C 0 - A 0), sq_nonneg (C 1 - A 1)]
  exact h (ext2 _ _ e0.symm e1.symm)

lemma on_line (A X H : EuclideanSpace ℝ (Fin 2)) (w0 w1 : ℝ) (hXA : X ≠ A)
    (hx : (X 0 - A 0) * w0 + (X 1 - A 1) * w1 = 0)
    (hy : (H 0 - A 0) * w0 + (H 1 - A 1) * w1 = 0) (hw : w0 ^ 2 + w1 ^ 2 ≠ 0) :
    ∃ τ : ℝ, H = AffineMap.lineMap A X τ := by
  have hxx := pos_of_ne A X hXA.symm
  have hcr : (X 0 - A 0) * (H 1 - A 1) - (X 1 - A 1) * (H 0 - A 0) = 0 := by
    have h : (w0 ^ 2 + w1 ^ 2) *
        ((X 0 - A 0) * (H 1 - A 1) - (X 1 - A 1) * (H 0 - A 0)) = 0 := by
      linear_combination (w0 * (H 1 - A 1) - w1 * (H 0 - A 0)) * hx -
        (w0 * (X 1 - A 1) - w1 * (X 0 - A 0)) * hy
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hw
    · exact h
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ * ((X 0 - A 0) ^ 2 + (X 1 - A 1) ^ 2) =
      (X 0 - A 0) * (H 0 - A 0) + (X 1 - A 1) * (H 1 - A 1) :=
    ⟨_, div_mul_cancel₀ _ hxx.ne'⟩
  refine ⟨τ, ext2 _ _ ?_ ?_⟩
  · simp only [lineMap_coord]
    apply mul_left_cancel₀ hxx.ne'
    linear_combination -(X 0 - A 0) * hτ - (X 1 - A 1) * hcr
  · simp only [lineMap_coord]
    apply mul_left_cancel₀ hxx.ne'
    linear_combination -(X 1 - A 1) * hτ + (X 0 - A 0) * hcr

lemma uniq (A X B Y P Q : EuclideanSpace ℝ (Fin 2)) (w0 w1 v0 v1 τ1 τ2 t1 t2 : ℝ)
    (hx : (X 0 - A 0) * w0 + (X 1 - A 1) * w1 = 0)
    (hy : (Y 0 - B 0) * v0 + (Y 1 - B 1) * v1 = 0) (hcr : w0 * v1 - w1 * v0 ≠ 0)
    (hP1 : P = AffineMap.lineMap A X τ1) (hP2 : P = AffineMap.lineMap B Y τ2)
    (hQ1 : Q = AffineMap.lineMap A X t1) (hQ2 : Q = AffineMap.lineMap B Y t2) : Q = P := by
  have d1 : (Q 0 - P 0) * w0 + (Q 1 - P 1) * w1 = 0 := by
    rw [hQ1, hP1]; simp only [lineMap_coord]; linear_combination (t1 - τ1) * hx
  have d2 : (Q 0 - P 0) * v0 + (Q 1 - P 1) * v1 = 0 := by
    rw [hQ2, hP2]; simp only [lineMap_coord]; linear_combination (t2 - τ2) * hy
  apply ext2
  · apply mul_left_cancel₀ hcr; linear_combination v1 * d1 - w1 * d2
  · apply mul_left_cancel₀ hcr; linear_combination w0 * d2 - v0 * d1

lemma sq2_zero {x y : ℝ} (h : x ^ 2 + y ^ 2 = 0) : x = 0 ∧ y = 0 :=
  ⟨by nlinarith [sq_nonneg x, sq_nonneg y], by nlinarith [sq_nonneg x, sq_nonneg y]⟩

end OMA.P_Erdos101_R48_H1

open OMA.P_Erdos101_R48_H1 in
set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R48.H1 := by
  intro S B hB A B₀ C hK
  have hK2 : 2 * ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) ^ 2 ≠ 0 := by
    positivity
  obtain ⟨α, hα⟩ : ∃ α : ℝ,
      α * (2 * ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) ^ 2) =
        ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) *
          (((B₀ 0 - A 0) ^ 2 + (B₀ 1 - A 1) ^ 2) -
            ((B₀ 0 - A 0) * (C 0 - A 0) + (B₀ 1 - A 1) * (C 1 - A 1))) :=
    ⟨_, div_mul_cancel₀ _ hK2⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ,
      β * (2 * ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) ^ 2) =
        ((B₀ 0 - A 0) ^ 2 + (B₀ 1 - A 1) ^ 2) *
          (((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) -
            ((B₀ 0 - A 0) * (C 0 - A 0) + (B₀ 1 - A 1) * (C 1 - A 1))) :=
    ⟨_, div_mul_cancel₀ _ hK2⟩
  have E1 : 2 * α * ((B₀ 0 - A 0) ^ 2 + (B₀ 1 - A 1) ^ 2) +
      2 * β * ((B₀ 0 - A 0) * (C 0 - A 0) + (B₀ 1 - A 1) * (C 1 - A 1)) =
        (B₀ 0 - A 0) ^ 2 + (B₀ 1 - A 1) ^ 2 := by
    apply mul_left_cancel₀ hK2
    linear_combination 2 * ((B₀ 0 - A 0) ^ 2 + (B₀ 1 - A 1) ^ 2) * hα +
      2 * ((B₀ 0 - A 0) * (C 0 - A 0) + (B₀ 1 - A 1) * (C 1 - A 1)) * hβ
  have E2 : 2 * α * ((B₀ 0 - A 0) * (C 0 - A 0) + (B₀ 1 - A 1) * (C 1 - A 1)) +
      2 * β * ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) =
        (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 := by
    apply mul_left_cancel₀ hK2
    linear_combination 2 * ((B₀ 0 - A 0) * (C 0 - A 0) + (B₀ 1 - A 1) * (C 1 - A 1)) * hα +
      2 * ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) * hβ
  obtain ⟨O, hOB, hOC⟩ : ∃ O : EuclideanSpace ℝ (Fin 2),
      (B₀ 0 - O 0) ^ 2 + (B₀ 1 - O 1) ^ 2 = (A 0 - O 0) ^ 2 + (A 1 - O 1) ^ 2 ∧
      (C 0 - O 0) ^ 2 + (C 1 - O 1) ^ 2 = (A 0 - O 0) ^ 2 + (A 1 - O 1) ^ 2 := by
    refine ⟨A + α • (B₀ - A) + β • (C - A), ?_, ?_⟩
    · simp only [ocoord]; linear_combination (-1 : ℝ) * E1
    · simp only [ocoord]; linear_combination (-1 : ℝ) * E2
  obtain ⟨H, hH⟩ : ∃ H : EuclideanSpace ℝ (Fin 2), ∀ i, H i = A i + B₀ i + C i - 2 * O i :=
    ⟨_, hcoord A B₀ C O⟩
  have pH1 : (H 0 - A 0) * (C 0 - B₀ 0) + (H 1 - A 1) * (C 1 - B₀ 1) = 0 := by
    rw [hH, hH]; linear_combination hOC - hOB
  have pH2 : (H 0 - B₀ 0) * (A 0 - C 0) + (H 1 - B₀ 1) * (A 1 - C 1) = 0 := by
    rw [hH, hH]; linear_combination (-1 : ℝ) * hOC
  have pH3 : (H 0 - C 0) * (B₀ 0 - A 0) + (H 1 - C 1) * (B₀ 1 - A 1) = 0 := by
    rw [hH, hH]; linear_combination hOB
  have hw1 : (C 0 - B₀ 0) ^ 2 + (C 1 - B₀ 1) ^ 2 ≠ 0 := by
    intro h; apply hK
    obtain ⟨e0, e1⟩ := sq2_zero h
    rw [sub_eq_zero.mp e0, sub_eq_zero.mp e1]; ring
  have hw2 : (A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2 ≠ 0 := by
    intro h; apply hK
    obtain ⟨e0, e1⟩ := sq2_zero h
    rw [(sub_eq_zero.mp e0).symm, (sub_eq_zero.mp e1).symm]; ring
  have hw3 : (B₀ 0 - A 0) ^ 2 + (B₀ 1 - A 1) ^ 2 ≠ 0 := by
    intro h; apply hK
    obtain ⟨e0, e1⟩ := sq2_zero h
    rw [sub_eq_zero.mp e0, sub_eq_zero.mp e1]; ring
  have hcr12 : (C 0 - B₀ 0) * (A 1 - C 1) - (C 1 - B₀ 1) * (A 0 - C 0) ≠ 0 := by
    intro h; apply hK; linear_combination h
  refine ⟨O, H, hOB, hOC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [lineMap_coord, hH]; ring
  · simp only [lineMap_coord, hH]; ring
  · simp only [lineMap_coord, hH]; ring
  · simp only [lineMap_coord, hH]; linear_combination hOB
  · simp only [lineMap_coord, hH]; linear_combination hOC
  · intro L₁ hL1 L₂ hL2 L₃ hL3 X₁ X₂ X₃ hA1 hX1 hX1A hp1 hB2 hX2 hX2B hp2 hC3 hX3 hX3C hp3
    obtain ⟨⟨p, _, q, _, _, rfl⟩, _⟩ := hB _ hL1
    obtain ⟨⟨p', _, q', _, _, rfl⟩, _⟩ := hB _ hL2
    obtain ⟨τ1, hτ1⟩ := on_line A X₁ H _ _ hX1A hp1 pH1 hw1
    obtain ⟨τ2, hτ2⟩ := on_line B₀ X₂ H _ _ hX2B hp2 pH2 hw2
    obtain ⟨τ3, hτ3⟩ := on_line C X₃ H _ _ hX3C hp3 pH3 hw3
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hτ1]; exact AffineMap.lineMap_mem _ hA1 hX1
    · rw [hτ2]; exact AffineMap.lineMap_mem _ hB2 hX2
    · rw [hτ3]; exact AffineMap.lineMap_mem _ hC3 hX3
    · intro H' h1 h2
      obtain ⟨t1, ht1⟩ := param hA1 hX1 h1 hX1A.symm
      obtain ⟨t2, ht2⟩ := param hB2 hX2 h2 hX2B.symm
      exact uniq A X₁ B₀ X₂ H H' _ _ _ _ τ1 τ2 t1 t2 hp1 hp2 hcr12 hτ1 hτ2 ht1 ht2
