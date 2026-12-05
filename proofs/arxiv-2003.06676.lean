import OMAStatements.S_arxiv_2003_06676
import Mathlib

namespace A2003

theorem key {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X : H →L[ℂ] H) (hX : 0 ≤ X) :
    ‖X - algebraMap ℝ (H →L[ℂ] H) (‖X‖ / 2)‖ ≤ ‖X‖ / 2 := by
  have hsa : IsSelfAdjoint X := IsSelfAdjoint.of_nonneg hX
  have hY : IsSelfAdjoint (X - algebraMap ℝ (H →L[ℂ] H) (‖X‖ / 2)) :=
    hsa.sub (IsSelfAdjoint.algebraMap _ (.all _))
  have hup : X - algebraMap ℝ (H →L[ℂ] H) (‖X‖ / 2) ≤ algebraMap ℝ (H →L[ℂ] H) (‖X‖ / 2) := by
    have h1 := hsa.le_algebraMap_norm_self
    have e : algebraMap ℝ (H →L[ℂ] H) ‖X‖ =
        algebraMap ℝ (H →L[ℂ] H) (‖X‖ / 2) + algebraMap ℝ (H →L[ℂ] H) (‖X‖ / 2) := by
      rw [← map_add]; congr 1; ring
    rw [e] at h1
    exact sub_le_iff_le_add.2 h1
  have hlow : algebraMap ℝ (H →L[ℂ] H) (-(‖X‖ / 2)) ≤ X - algebraMap ℝ (H →L[ℂ] H) (‖X‖ / 2) := by
    rw [map_neg, neg_le_sub_iff_le_add]
    simpa using hX
  by_cases hnt : Nontrivial (H →L[ℂ] H)
  · rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum hY with h | h
    · exact (le_algebraMap_iff_spectrum_le hY).1 hup _ h
    · have := (algebraMap_le_iff_le_spectrum hY).1 hlow _ h
      linarith
  · have : Subsingleton (H →L[ℂ] H) := not_nontrivial_iff_subsingleton.1 hnt
    rw [Subsingleton.elim (X - algebraMap ℝ (H →L[ℂ] H) (‖X‖ / 2)) 0, norm_zero]
    positivity

theorem comm_eq {A : Type*} [Ring A] [Algebra ℝ A] (B C : A) (s u : ℝ) :
    B * C - C * B = (B - algebraMap ℝ A s) * (C - algebraMap ℝ A u) -
      (C - algebraMap ℝ A u) * (B - algebraMap ℝ A s) := by
  have h1 := Algebra.commutes s C
  have h2 := Algebra.commutes u B
  have h3 := Algebra.commutes s (algebraMap ℝ A u)
  simp only [sub_mul, mul_sub]
  rw [h1, h2, h3]
  abel

end A2003

open A2003 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_06676.main := by
  intro H _ _ _ B C hB
  have kB := key B hB
  constructor
  · have e := comm_eq B C (‖B‖ / 2) 0
    simp only [map_zero, sub_zero] at e
    rw [e]
    calc ‖(B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2)) * C - C * (B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2))‖
        ≤ ‖(B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2)) * C‖ +
          ‖C * (B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2))‖ := norm_sub_le _ _
      _ ≤ ‖B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2)‖ * ‖C‖ +
          ‖C‖ * ‖B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2)‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖B‖ / 2 * ‖C‖ + ‖C‖ * (‖B‖ / 2) := by gcongr
      _ = ‖B‖ * ‖C‖ := by ring
  · intro hC
    have kC := key C hC
    rw [comm_eq B C (‖B‖ / 2) (‖C‖ / 2)]
    set x := B - algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2)
    set y := C - algebraMap ℝ (H →L[ℂ] H) (‖C‖ / 2)
    calc ‖x * y - y * x‖ ≤ ‖x * y‖ + ‖y * x‖ := norm_sub_le _ _
      _ ≤ ‖x‖ * ‖y‖ + ‖y‖ * ‖x‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖B‖ / 2 * (‖C‖ / 2) + ‖C‖ / 2 * (‖B‖ / 2) := by gcongr
      _ = ‖B‖ * ‖C‖ / 2 := by ring
