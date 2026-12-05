import OMAStatements.S_arxiv_2003_06676

namespace OMA.Aux

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma shift_norm (B : H →L[ℂ] H) (hB : 0 ≤ B) :
    ‖B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2)‖ ≤ ‖B‖ / 2 := by
  set c : ℝ := ‖B‖ / 2 with hc
  have hc0 : 0 ≤ c := by positivity
  set T := B - algebraMap ℝ (H →L[ℂ] H) c with hT
  have hBsa : IsSelfAdjoint B := hB.isSelfAdjoint
  have hTsa : IsSelfAdjoint T :=
    hBsa.sub (IsSelfAdjoint.algebraMap _ (IsSelfAdjoint.all c))
  have h1 : 0 ≤ algebraMap ℝ (H →L[ℂ] H) ‖B‖ - B :=
    sub_nonneg.mpr (hBsa.le_algebraMap_norm_self)
  have hcomm : Commute B (algebraMap ℝ (H →L[ℂ] H) ‖B‖ - B) := by
    have hc1 : Commute B (algebraMap ℝ (H →L[ℂ] H) ‖B‖) := (Algebra.commutes ‖B‖ B).symm
    exact hc1.sub_right (Commute.refl B)
  have h2 : 0 ≤ B * (algebraMap ℝ (H →L[ℂ] H) ‖B‖ - B) := hcomm.mul_nonneg hB h1
  have hTT : T * T = algebraMap ℝ (H →L[ℂ] H) (c ^ 2)
      - B * (algebraMap ℝ (H →L[ℂ] H) ‖B‖ - B) := by
    have e : ‖B‖ = c + c := by rw [hc]; ring
    rw [hT, e, map_add, pow_two, map_mul]
    have := Algebra.commutes c B
    rw [sub_mul, mul_sub, mul_sub, this]
    noncomm_ring
  have hTT0 : 0 ≤ T * T := by
    have := star_mul_self_nonneg T
    rwa [hTsa.star_eq] at this
  have hle : ‖T * T‖ ≤ c ^ 2 := by
    rw [CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity) hTT0, hTT]
    exact sub_le_self _ h2
  rw [hTsa.norm_mul_self] at hle
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hc0 two_ne_zero).mp hle

lemma comm_shift (B C : H →L[ℂ] H) (r s : ℝ) :
    B * C - C * B = (B - algebraMap ℝ (H →L[ℂ] H) r) * (C - algebraMap ℝ (H →L[ℂ] H) s)
      - (C - algebraMap ℝ (H →L[ℂ] H) s) * (B - algebraMap ℝ (H →L[ℂ] H) r) := by
  have h1 := Algebra.commutes r C
  have h2 := Algebra.commutes s B
  have h3 := Algebra.commutes r (algebraMap ℝ (H →L[ℂ] H) s)
  simp only [sub_mul, mul_sub]
  rw [h1, h2, h3]
  noncomm_ring

lemma comm_bound (X Y : H →L[ℂ] H) : ‖X * Y - Y * X‖ ≤ 2 * (‖X‖ * ‖Y‖) := by
  calc ‖X * Y - Y * X‖ ≤ ‖X * Y‖ + ‖Y * X‖ := norm_sub_le _ _
    _ ≤ ‖X‖ * ‖Y‖ + ‖Y‖ * ‖X‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * (‖X‖ * ‖Y‖) := by ring

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_06676.main := by
  intro H _ _ _ B C hB
  have hT := OMA.Aux.shift_norm B hB
  refine ⟨?_, fun hC => ?_⟩
  · rw [OMA.Aux.comm_shift B C (‖B‖ / 2) 0, map_zero, sub_zero]
    calc _ ≤ 2 * (‖B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2)‖ * ‖C‖) := OMA.Aux.comm_bound _ _
      _ ≤ 2 * (‖B‖ / 2 * ‖C‖) := by gcongr
      _ = ‖B‖ * ‖C‖ := by ring
  · have hS := OMA.Aux.shift_norm C hC
    rw [OMA.Aux.comm_shift B C (‖B‖ / 2) (‖C‖ / 2)]
    calc _ ≤ 2 * (‖B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2)‖ *
          ‖C - algebraMap ℝ (H →L[ℂ] H) (‖C‖ / 2)‖) := OMA.Aux.comm_bound _ _
      _ ≤ 2 * (‖B‖ / 2 * (‖C‖ / 2)) := by gcongr
      _ = ‖B‖ * ‖C‖ / 2 := by ring
