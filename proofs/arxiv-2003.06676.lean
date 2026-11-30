import OMAStatements.S_arxiv_2003_06676
import Mathlib

-- Lemma lem:pos-comm-bd of arXiv:2003.06676. For 0 ≤ b the spectrum of b lies in [0, ‖b‖], so
-- b - (‖b‖/2)·1 = cfc (t ↦ t - ‖b‖/2) b has norm ≤ ‖b‖/2 (norm_cfc_le). Scalars commute with
-- everything, so [b, c] = [b̃, c] (and = [b̃, c̃] when c ≥ 0 too), and ‖[x, y]‖ ≤ 2 ‖x‖ ‖y‖.

namespace OMA.Proof_arxiv_2003_06676

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

lemma shift_norm (b : A) (hb : 0 ≤ b) :
    ‖b - algebraMap ℝ A (‖b‖ / 2)‖ ≤ ‖b‖ / 2 := by
  obtain (hA | hA) := subsingleton_or_nontrivial A
  · rw [Subsingleton.elim (b - algebraMap ℝ A (‖b‖ / 2)) 0, norm_zero]; positivity
  have hsa : IsSelfAdjoint b := hb.isSelfAdjoint
  have e : cfc (fun t : ℝ => t - ‖b‖ / 2) b = b - algebraMap ℝ A (‖b‖ / 2) := by
    rw [cfc_sub (fun t : ℝ => t) (fun _ => ‖b‖ / 2) b, cfc_id' ℝ b, cfc_const (‖b‖ / 2) b]
  rw [← e]
  refine norm_cfc_le (by positivity) fun t ht => ?_
  have h0 : 0 ≤ t := spectrum_nonneg_of_nonneg hb ht
  have h1 : ‖t‖ ≤ ‖b‖ := spectrum.norm_le_norm_of_mem ht
  rw [Real.norm_eq_abs] at h1 ⊢
  rw [abs_le]
  constructor <;> linarith [le_abs_self t]

omit [PartialOrder A] [StarOrderedRing A] in
lemma comm_le (x y : A) : ‖x * y - y * x‖ ≤ 2 * ‖x‖ * ‖y‖ := by
  calc ‖x * y - y * x‖ ≤ ‖x * y‖ + ‖y * x‖ := norm_sub_le _ _
    _ ≤ ‖x‖ * ‖y‖ + ‖y‖ * ‖x‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖x‖ * ‖y‖ := by ring

lemma gen (b c : A) (hb : 0 ≤ b) :
    ‖b * c - c * b‖ ≤ ‖b‖ * ‖c‖ ∧ (0 ≤ c → ‖b * c - c * b‖ ≤ ‖b‖ * ‖c‖ / 2) := by
  set x := b - algebraMap ℝ A (‖b‖ / 2)
  have hx := shift_norm b hb
  have e1 : b * c - c * b = x * c - c * x := by
    simp only [x, sub_mul, mul_sub, Algebra.commutes]; abel
  refine ⟨?_, fun hc => ?_⟩
  · rw [e1]
    calc ‖x * c - c * x‖ ≤ 2 * ‖x‖ * ‖c‖ := comm_le x c
      _ ≤ 2 * (‖b‖ / 2) * ‖c‖ := by gcongr
      _ = ‖b‖ * ‖c‖ := by ring
  · set y := c - algebraMap ℝ A (‖c‖ / 2)
    have hy := shift_norm c hc
    have e2 : b * c - c * b = x * y - y * x := by
      simp only [x, y, sub_mul, mul_sub, Algebra.commutes, ← map_mul, mul_comm (‖b‖ / 2)]; abel
    rw [e2]
    calc ‖x * y - y * x‖ ≤ 2 * ‖x‖ * ‖y‖ := comm_le x y
      _ ≤ 2 * (‖b‖ / 2) * (‖c‖ / 2) := by gcongr
      _ = ‖b‖ * ‖c‖ / 2 := by ring

theorem main_proof : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B C : H →L[ℂ] H), 0 ≤ B →
    ‖B * C - C * B‖ ≤ ‖B‖ * ‖C‖ ∧ (0 ≤ C → ‖B * C - C * B‖ ≤ ‖B‖ * ‖C‖ / 2) :=
  fun _ _ _ _ B C hB => gen B C hB

end OMA.Proof_arxiv_2003_06676

open OMA.Proof_arxiv_2003_06676 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_06676.main := main_proof
