import OMAReductions.R_Erdos101_erdos_101_R56

-- Step Erdos101.erdos_101.R56.H1: hypothesis H1 of reduction Erdos101.erdos_101.R56
-- Credit: @ryanchard
-- The helper lemma lineMap_coord follows the same-named lemma used in other proofs/Erdos101.erdos_101.R5x.H1.lean files.

namespace OMA.P_Erdos101_R56_H1

lemma lineMap_coord (a b : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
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

end OMA.P_Erdos101_R56_H1

open OMA.P_Erdos101_R56_H1 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R56.H1 := by
  intro S B hB L₁ hL1 L₂ hL2 A B₀ C D hA hC hAC hB0 hD hBD
  obtain ⟨⟨p, _, q, _, _, rfl⟩, _⟩ := hB _ hL1
  obtain ⟨⟨p', _, q', _, _, rfl⟩, _⟩ := hB _ hL2
  have hid : 2 * ((C 0 - A 0) * (D 0 - B₀ 0) + (C 1 - A 1) * (D 1 - B₀ 1)) =
      (((B₀ 0 - C 0) ^ 2 + (B₀ 1 - C 1) ^ 2) + ((D 0 - A 0) ^ 2 + (D 1 - A 1) ^ 2)) -
        (((A 0 - B₀ 0) ^ 2 + (A 1 - B₀ 1) ^ 2) + ((C 0 - D 0) ^ 2 + (C 1 - D 1) ^ 2)) := by
    ring
  refine ⟨hid, by ring, ?_, ?_⟩
  · constructor
    · intro h U hU V hV W hW Z hZ
      have hdot : (C 0 - A 0) * (D 0 - B₀ 0) + (C 1 - A 1) * (D 1 - B₀ 1) = 0 := by
        linarith
      obtain ⟨s1, rfl⟩ := param hA hC hU hAC
      obtain ⟨s2, rfl⟩ := param hA hC hV hAC
      obtain ⟨s3, rfl⟩ := param hB0 hD hW hBD
      obtain ⟨s4, rfl⟩ := param hB0 hD hZ hBD
      simp only [lineMap_coord]
      linear_combination (s2 - s1) * (s4 - s3) * hdot
    · intro h
      have := h A hA C hC B₀ hB0 D hD
      linarith
  · intro h
    have hdot : (C 0 - A 0) * (D 0 - B₀ 0) + (C 1 - A 1) * (D 1 - B₀ 1) = 0 := by
      linarith
    have hu := pos_of_ne A C hAC
    have hv := pos_of_ne B₀ D hBD
    have hL : ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) * ((D 0 - B₀ 0) ^ 2 + (D 1 - B₀ 1) ^ 2) =
        ((C 0 - A 0) * (D 0 - B₀ 0) + (C 1 - A 1) * (D 1 - B₀ 1)) ^ 2 +
          ((C 0 - A 0) * (D 1 - B₀ 1) - (C 1 - A 1) * (D 0 - B₀ 0)) ^ 2 := by ring
    have hlag : ((C 0 - A 0) * (D 1 - B₀ 1) - (C 1 - A 1) * (D 0 - B₀ 0)) ^ 2 =
        ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) * ((D 0 - B₀ 0) ^ 2 + (D 1 - B₀ 1) ^ 2) := by
      rw [hL, hdot]; ring
    have hcr : (C 0 - A 0) * (D 1 - B₀ 1) - (C 1 - A 1) * (D 0 - B₀ 0) ≠ 0 := by
      intro h0
      have h1 := mul_pos hu hv
      rw [← hlag, h0] at h1
      norm_num at h1
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s * ((C 0 - A 0) * (D 1 - B₀ 1) - (C 1 - A 1) * (D 0 - B₀ 0)) = ((B₀ 0 - A 0) * (D 1 - B₀ 1) - (B₀ 1 - A 1) * (D 0 - B₀ 0)) := ⟨_, div_mul_cancel₀ _ hcr⟩
    obtain ⟨s', hs'⟩ : ∃ s : ℝ, s * ((C 0 - A 0) * (D 1 - B₀ 1) - (C 1 - A 1) * (D 0 - B₀ 0)) = ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) := ⟨_, div_mul_cancel₀ _ hcr⟩
    refine ⟨hlag, AffineMap.lineMap A C s, AffineMap.lineMap_mem _ hA hC, ?_, ?_⟩
    · rw [show AffineMap.lineMap A C s = AffineMap.lineMap B₀ D s' by
          apply ext2
          · simp only [lineMap_coord]
            apply mul_left_cancel₀ hcr
            linear_combination (C 0 - A 0) * hs - (D 0 - B₀ 0) * hs'
          · simp only [lineMap_coord]
            apply mul_left_cancel₀ hcr
            linear_combination (C 1 - A 1) * hs - (D 1 - B₀ 1) * hs']
      exact AffineMap.lineMap_mem _ hB0 hD
    · intro Q hQ1 hQ2
      obtain ⟨t1, rfl⟩ := param hA hC hQ1 hAC
      obtain ⟨t2, ht2⟩ := param hB0 hD hQ2 hBD
      have e0 : (AffineMap.lineMap A C t1) 0 = (AffineMap.lineMap B₀ D t2) 0 := by rw [ht2]
      have e1 : (AffineMap.lineMap A C t1) 1 = (AffineMap.lineMap B₀ D t2) 1 := by rw [ht2]
      simp only [lineMap_coord] at e0 e1
      have ht : t1 = s := by
        apply mul_right_cancel₀ hcr
        linear_combination (D 1 - B₀ 1) * e0 - (D 0 - B₀ 0) * e1 - hs
      rw [ht]
