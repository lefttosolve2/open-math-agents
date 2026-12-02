import OMAReductions.R_Erdos101_erdos_101_R33

-- Step Erdos101.erdos_101.R33.H1: hypothesis H1 of reduction Erdos101.erdos_101.R33
-- Credit: @ryanchard
-- The helper lemma lineMap_coord follows the same-named lemma used in other proofs/Erdos101.erdos_101.R5x.H1.lean files.

namespace OMA.P_Erdos101_R33_H1

lemma lineMap_coord (a b : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

lemma ext2 (P Q : EuclideanSpace ℝ (Fin 2)) (h0 : P 0 = Q 0) (h1 : P 1 = Q 1) : P = Q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma pos_of_ne (A C : EuclideanSpace ℝ (Fin 2)) (h : A ≠ C) :
    0 < (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 := by
  by_contra hle
  push_neg at hle
  have e0 : C 0 = A 0 := by nlinarith [sq_nonneg (C 0 - A 0), sq_nonneg (C 1 - A 1)]
  have e1 : C 1 = A 1 := by nlinarith [sq_nonneg (C 0 - A 0), sq_nonneg (C 1 - A 1)]
  exact h (ext2 _ _ e0.symm e1.symm)

/-- Oriented cross product of `Q - P` and `X - P`. -/
def cr (P Q X : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Q 0 - P 0) * (X 1 - P 1) - (Q 1 - P 1) * (X 0 - P 0)

lemma line_cross {P Q X : EuclideanSpace ℝ (Fin 2)} (hX : X ∈ line[ℝ, P, Q]) : cr P Q X = 0 := by
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hX
  simp only [cr, lineMap_coord]
  ring

lemma memline {P Q X : EuclideanSpace ℝ (Fin 2)} (hPQ : P ≠ Q) (h : cr P Q X = 0) :
    X ∈ line[ℝ, P, Q] := by
  simp only [cr] at h
  have hpos := pos_of_ne P Q hPQ
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ * ((Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2) =
      (Q 0 - P 0) * (X 0 - P 0) + (Q 1 - P 1) * (X 1 - P 1) :=
    ⟨_, div_mul_cancel₀ _ hpos.ne'⟩
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨τ, ext2 _ _ ?_ ?_⟩
  · simp only [lineMap_coord]
    apply mul_left_cancel₀ hpos.ne'
    linear_combination (Q 0 - P 0) * hτ + (Q 1 - P 1) * h
  · simp only [lineMap_coord]
    apply mul_left_cancel₀ hpos.ne'
    linear_combination (Q 1 - P 1) * hτ - (Q 0 - P 0) * h

lemma line_iff {P Q X : EuclideanSpace ℝ (Fin 2)} (hPQ : P ≠ Q) :
    X ∈ line[ℝ, P, Q] ↔ cr P Q X = 0 :=
  ⟨line_cross, memline hPQ⟩

end OMA.P_Erdos101_R33_H1

open OMA.P_Erdos101_R33_H1 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R33.H1 := by
  intro S B h5 hNC hB
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq h5
  have hnc : ¬ Collinear ℝ (t : Set (EuclideanSpace ℝ (Fin 2))) :=
    hNC _ (by exact_mod_cast hts) t.finite_toSet (by rw [Set.ncard_coe_finset, htc])
  obtain ⟨v₀, hv0, v₁, hv1, h01⟩ := Finset.one_lt_card.mp (by omega : 1 < t.card)
  have hex : ∃ v₂ ∈ t, v₂ ∉ line[ℝ, v₀, v₁] := by
    by_contra hcon
    push_neg at hcon
    apply hnc
    rw [collinear_iff_of_mem (p₀ := v₀) (Finset.mem_coe.mpr hv0)]
    refine ⟨v₁ -ᵥ v₀, fun p hp => ?_⟩
    obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hcon p (Finset.mem_coe.mp hp))
    exact ⟨r, AffineMap.lineMap_apply _ _ _⟩
  obtain ⟨v₂, hv2, hv2L⟩ := hex
  have hK : cr v₀ v₁ v₂ ≠ 0 := fun h => hv2L (memline h01 h)
  have h02 : v₀ ≠ v₂ := by
    rintro rfl; exact hv2L (left_mem_affineSpan_pair ℝ _ _)
  have h12 : v₁ ≠ v₂ := by
    rintro rfl; exact hv2L (right_mem_affineSpan_pair ℝ _ _)
  obtain ⟨kinv, hk⟩ : ∃ kinv : ℝ, cr v₀ v₁ v₂ * kinv = 1 := ⟨_, mul_inv_cancel₀ hK⟩
  have key : ∀ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)), ∃ β γ : ℝ,
      (L ∈ B ∧ v₀ ∉ L ∧ v₁ ∉ L ∧ v₂ ∉ L) →
        β ≠ 0 ∧ γ ≠ 0 ∧ ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ L ↔
          (1 - cr v₀ p v₂ * kinv - cr v₀ v₁ p * kinv) + β * (cr v₀ p v₂ * kinv) +
            γ * (cr v₀ v₁ p * kinv) = 0 := by
    intro L
    by_cases hL : L ∈ B ∧ v₀ ∉ L ∧ v₁ ∉ L ∧ v₂ ∉ L
    · obtain ⟨hLB, hn0, hn1, hn2⟩ := hL
      obtain ⟨⟨p, _, q, _, hpq, rfl⟩, _⟩ := hB _ hLB
      have ha : cr p q v₀ ≠ 0 := fun h => hn0 (memline hpq h)
      have hb : cr p q v₁ ≠ 0 := fun h => hn1 (memline hpq h)
      have hc : cr p q v₂ ≠ 0 := fun h => hn2 (memline hpq h)
      refine ⟨cr p q v₁ / cr p q v₀, cr p q v₂ / cr p q v₀, fun _ => ⟨div_ne_zero hb ha,
        div_ne_zero hc ha, fun x => ?_⟩⟩
      have haff : cr p q x = cr p q v₀ * (1 - cr v₀ x v₂ * kinv - cr v₀ v₁ x * kinv) +
          cr p q v₁ * (cr v₀ x v₂ * kinv) + cr p q v₂ * (cr v₀ v₁ x * kinv) := by
        simp only [cr] at hk ⊢
        linear_combination (((q 0 - p 0) * (v₀ 1 - p 1) - (q 1 - p 1) * (v₀ 0 - p 0)) -
          ((q 0 - p 0) * (x 1 - p 1) - (q 1 - p 1) * (x 0 - p 0))) * hk
      have hrel : cr p q v₀ * ((1 - cr v₀ x v₂ * kinv - cr v₀ v₁ x * kinv) +
          cr p q v₁ / cr p q v₀ * (cr v₀ x v₂ * kinv) +
          cr p q v₂ / cr p q v₀ * (cr v₀ v₁ x * kinv)) = cr p q x := by
        rw [haff]; field_simp
      rw [line_iff hpq, ← hrel, mul_eq_zero]
      constructor
      · rintro (h | h)
        · exact absurd h ha
        · exact h
      · intro h; exact Or.inr h
    · exact ⟨1, 1, fun h => absurd h hL⟩
  choose β γ hβγ using key
  refine ⟨v₀, v₁, v₂, fun x => 1 - cr v₀ x v₂ * kinv - cr v₀ v₁ x * kinv,
    fun x => cr v₀ x v₂ * kinv, fun x => cr v₀ v₁ x * kinv,
    _, β, γ,
    hts hv0, hts hv1, hts hv2, h01, h02, h12, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · intro x
    refine ⟨by ring, ?_, ?_⟩
    · simp only [cr] at hk ⊢
      linear_combination (x 0 - v₀ 0) * hk
    · simp only [cr] at hk ⊢
      linear_combination (x 1 - v₀ 1) * hk
  · simp only [cr]; ring
  · simp only [cr]; ring
  · simp only [cr]; ring
  · simp only [cr] at hk ⊢; linear_combination (-1 : ℝ) * hk
  · simp only [cr] at hk ⊢; linear_combination hk
  · simp only [cr]; ring
  · simp only [cr] at hk ⊢; linear_combination (-1 : ℝ) * hk
  · simp only [cr]; ring
  · simp only [cr] at hk ⊢; linear_combination hk
  · intro L hL
    simp only [Finset.mem_filter] at hL
    exact hβγ L hL
