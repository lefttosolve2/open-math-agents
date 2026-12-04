import OMAStatements.S_arxiv_2003_06676
import Mathlib

/-- For a positive element `a` of a C*-algebra, `‖a - ‖a‖/2‖ ≤ ‖a‖/2`. -/
lemma OMA.norm_sub_half_norm_le {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (a : A) (ha : 0 ≤ a) : ‖a - algebraMap ℝ A (‖a‖ / 2)‖ ≤ ‖a‖ / 2 := by
  obtain (h | _) := subsingleton_or_nontrivial A
  · have h0 : ∀ x : A, x = 0 := fun x => Subsingleton.elim x 0
    rw [h0 (a - algebraMap ℝ A (‖a‖ / 2)), h0 a]
    simp
  · have hsa : IsSelfAdjoint a := .of_nonneg ha
    have hT : IsSelfAdjoint (a - algebraMap ℝ A (‖a‖ / 2)) :=
      hsa.sub (IsSelfAdjoint.algebraMap A (.all _))
    have h1 : a - algebraMap ℝ A (‖a‖ / 2) ≤ algebraMap ℝ A (‖a‖ / 2) := by
      have := hsa.le_algebraMap_norm_self
      rw [sub_le_iff_le_add, ← map_add, add_halves]
      exact this
    have h2 : algebraMap ℝ A (-(‖a‖ / 2)) ≤ a - algebraMap ℝ A (‖a‖ / 2) := by
      have h := sub_le_sub_right ha (algebraMap ℝ A (‖a‖ / 2))
      rw [zero_sub] at h
      rw [map_neg]
      exact h
    rw [le_algebraMap_iff_spectrum_le (ha := hT)] at h1
    rw [algebraMap_le_iff_le_spectrum (ha := hT)] at h2
    rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum hT with h | h
    · exact h1 _ h
    · have := h2 _ h
      linarith

/-- Shifting both entries of a commutator by central elements does not change it. -/
lemma OMA.comm_shift {R : Type*} [Ring R] (B C b c : R) (hb : ∀ X, b * X = X * b)
    (hc : ∀ X, c * X = X * c) :
    B * C - C * B = (B - b) * (C - c) - (C - c) * (B - b) := by
  simp only [sub_mul, mul_sub]
  rw [hb C, hc B, hb c]
  abel

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_06676.main := by
  intro H _ _ _ B C hB
  have kB := OMA.norm_sub_half_norm_le B hB
  have e1 : B * C - C * B
      = (B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2)) * C
        - C * (B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2)) := by
    rw [sub_mul, mul_sub, Algebra.commutes (‖B‖ / 2) C]
    abel
  refine ⟨?_, fun hC => ?_⟩
  · rw [e1]
    calc ‖(B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2)) * C
          - C * (B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2))‖
        ≤ ‖(B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2)) * C‖
          + ‖C * (B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2))‖ := norm_sub_le _ _
      _ ≤ ‖B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2)‖ * ‖C‖
          + ‖C‖ * ‖B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2)‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ (‖B‖ / 2) * ‖C‖ + ‖C‖ * (‖B‖ / 2) := by gcongr
      _ = ‖B‖ * ‖C‖ := by ring
  · have kC := OMA.norm_sub_half_norm_le C hC
    have e2 : B * C - C * B
        = (B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2)) * (C - algebraMap ℝ (H →L[ℂ] H) (‖C‖ / 2))
          - (C - algebraMap ℝ (H →L[ℂ] H) (‖C‖ / 2))
            * (B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2)) := by
      exact OMA.comm_shift B C _ _ (fun X => Algebra.commutes (‖B‖ / 2) X)
        (fun X => Algebra.commutes (‖C‖ / 2) X)
    rw [e2]
    calc ‖(B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2)) * (C - algebraMap ℝ (H →L[ℂ] H) (‖C‖ / 2))
          - (C - algebraMap ℝ (H →L[ℂ] H) (‖C‖ / 2))
            * (B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2))‖
        ≤ ‖(B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2))
            * (C - algebraMap ℝ (H →L[ℂ] H) (‖C‖ / 2))‖
          + ‖(C - algebraMap ℝ (H →L[ℂ] H) (‖C‖ / 2))
            * (B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2))‖ := norm_sub_le _ _
      _ ≤ ‖B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2)‖ * ‖C - algebraMap ℝ (H →L[ℂ] H) (‖C‖ / 2)‖
          + ‖C - algebraMap ℝ (H →L[ℂ] H) (‖C‖ / 2)‖ * ‖B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2)‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ (‖B‖ / 2) * (‖C‖ / 2) + (‖C‖ / 2) * (‖B‖ / 2) := by gcongr
      _ = ‖B‖ * ‖C‖ / 2 := by ring
