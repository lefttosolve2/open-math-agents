import OMAStatements.S_arxiv_2003_06676
import Mathlib

namespace OMA.P_arxiv_2003_06676

theorem shift_norm_le {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (B : A) (hB : 0 ≤ B) :
    ‖B - (‖B‖ / 2) • (1 : A)‖ ≤ ‖B‖ / 2 := by
  obtain (hA | hA) := subsingleton_or_nontrivial A
  · rw [Subsingleton.elim (B - (‖B‖ / 2) • (1 : A)) 0, norm_zero]
    positivity
  have hsa : IsSelfAdjoint B := hB.isSelfAdjoint
  have heq : B - (‖B‖ / 2) • (1 : A) = cfc (fun x : ℝ => x - ‖B‖ / 2) B := by
    rw [cfc_sub (fun x : ℝ => x) (fun _ => ‖B‖ / 2) B, cfc_id' ℝ B, cfc_const (‖B‖ / 2) B,
      Algebra.algebraMap_eq_smul_one]
  rw [heq]
  refine norm_cfc_le (by positivity) ?_
  intro x hx
  have h0 : 0 ≤ x := spectrum_nonneg_of_nonneg hB hx
  have h1 : ‖x‖ ≤ ‖B‖ := spectrum.norm_le_norm_of_mem hx
  rw [Real.norm_eq_abs] at h1 ⊢
  rw [abs_of_nonneg h0] at h1
  rw [abs_le]
  constructor <;> linarith

theorem comm_shift {A : Type*} [Ring A] [Algebra ℝ A] (X Y : A) (s t : ℝ) :
    X * Y - Y * X = (X - s • (1 : A)) * (Y - t • (1 : A)) - (Y - t • (1 : A)) * (X - s • (1 : A)) := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub,
    smul_smul, mul_comm t s]
  abel

theorem comm_norm_le {A : Type*} [NormedRing A] (X Y : A) :
    ‖X * Y - Y * X‖ ≤ 2 * (‖X‖ * ‖Y‖) := by
  calc ‖X * Y - Y * X‖ ≤ ‖X * Y‖ + ‖Y * X‖ := norm_sub_le _ _
    _ ≤ ‖X‖ * ‖Y‖ + ‖Y‖ * ‖X‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * (‖X‖ * ‖Y‖) := by ring

theorem solution_main : type_of% @OMA.S_arxiv_2003_06676.main := by
  intro H _ _ _ B C hB
  have hs := shift_norm_le B hB
  constructor
  · have e : B * C - C * B = (B - (‖B‖ / 2) • (1 : H →L[ℂ] H)) * (C - (0 : ℝ) • (1 : H →L[ℂ] H))
        - (C - (0 : ℝ) • (1 : H →L[ℂ] H)) * (B - (‖B‖ / 2) • (1 : H →L[ℂ] H)) :=
      comm_shift B C _ _
    rw [e]
    refine (comm_norm_le _ _).trans ?_
    simp only [zero_smul, sub_zero]
    have := mul_le_mul_of_nonneg_right hs (norm_nonneg C)
    linarith
  · intro hC
    have ht := shift_norm_le C hC
    rw [comm_shift B C (‖B‖ / 2) (‖C‖ / 2)]
    refine (comm_norm_le _ _).trans ?_
    have := mul_le_mul hs ht (norm_nonneg _) (by positivity)
    linarith

end OMA.P_arxiv_2003_06676

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_06676.main :=
  OMA.P_arxiv_2003_06676.solution_main
