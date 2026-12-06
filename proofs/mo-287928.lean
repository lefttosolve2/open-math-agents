import OMAStatements.S_mo_287928
import Mathlib

namespace OMA.Aux_mo287928

lemma key2 (x0 x1 x2 s w0 w1 w2 D : ℝ) (hw : w0^2 + w1^2 + w2^2 = 1)
    (q01 : D/2 ≤ x0^2 + x1^2) (q02 : D/2 ≤ x0^2 + x2^2) (q12 : D/2 ≤ x1^2 + x2^2) :
    D/2 ≤ (x0^2 + x1^2 + x2^2) - 2*s*(x0*w0^2+x1*w1^2+x2*w2^2) + s^2 := by
  have p0 := sq_nonneg w0
  have p1 := sq_nonneg w1
  have p2 := sq_nonneg w2
  have jen : (x0*w0^2+x1*w1^2+x2*w2^2)^2 ≤ x0^2*w0^2+x1^2*w1^2+x2^2*w2^2 := by
    have h : x0^2*w0^2+x1^2*w1^2+x2^2*w2^2 - (x0*w0^2+x1*w1^2+x2*w2^2)^2
        = w0^2*w1^2*(x0-x1)^2 + w0^2*w2^2*(x0-x2)^2 + w1^2*w2^2*(x1-x2)^2 := by
      have : w2^2 = 1 - w0^2 - w1^2 := by linarith
      rw [this]; ring
    have a1 := mul_nonneg (mul_nonneg p0 p1) (sq_nonneg (x0-x1))
    have a2 := mul_nonneg (mul_nonneg p0 p2) (sq_nonneg (x0-x2))
    have a3 := mul_nonneg (mul_nonneg p1 p2) (sq_nonneg (x1-x2))
    linarith
  have hs : 0 ≤ (s - (x0*w0^2+x1*w1^2+x2*w2^2))^2 := sq_nonneg _
  have lo : D/2 ≤ x0^2*(w1^2+w2^2) + x1^2*(w0^2+w2^2) + x2^2*(w0^2+w1^2) := by
    have b0 := mul_le_mul_of_nonneg_left q01 p2
    have b1 := mul_le_mul_of_nonneg_left q02 p1
    have b2 := mul_le_mul_of_nonneg_left q12 p0
    have : D/2 = D/2 * (w0^2+w1^2+w2^2) := by rw [hw]; ring
    linarith
  have e0 : x0^2 + x1^2 + x2^2 = (x0^2 + x1^2 + x2^2) * (w0^2+w1^2+w2^2) := by rw [hw]; ring
  have e1 : (x0^2 + x1^2 + x2^2) - 2*s*(x0*w0^2+x1*w1^2+x2*w2^2) + s^2
      = (s - (x0*w0^2+x1*w1^2+x2*w2^2))^2 + ((x0^2 + x1^2 + x2^2) - (x0*w0^2+x1*w1^2+x2*w2^2)^2) := by ring
  have e2 : (x0^2 + x1^2 + x2^2) - (x0^2*w0^2+x1^2*w1^2+x2^2*w2^2)
      = x0^2*(w1^2+w2^2) + x1^2*(w0^2+w2^2) + x2^2*(w0^2+w1^2) := by
    have : x0^2 + x1^2 + x2^2 = (x0^2 + x1^2 + x2^2) * (w0^2+w1^2+w2^2) := e0
    nlinarith [this]
  linarith

lemma key (a b c μ ν w0 w1 w2 : ℝ) (hw : w0^2 + w1^2 + w2^2 = 1)
    (h1 : (a-b)^2 ≤ (a-c)^2) (h2 : (a-b)^2 ≤ (b-c)^2) :
    (a-b)^2/2 ≤ ((a-μ)^2 + (b-μ)^2 + (c-μ)^2) - 2*(ν-μ)*((a-μ)*w0^2+(b-μ)*w1^2+(c-μ)*w2^2) + (ν-μ)^2 := by
  apply key2 (a-μ) (b-μ) (c-μ) (ν-μ) w0 w1 w2 ((a-b)^2) hw
  · nlinarith [sq_nonneg ((a-μ)+(b-μ))]
  · nlinarith [sq_nonneg ((a-μ)+(c-μ))]
  · nlinarith [sq_nonneg ((b-μ)+(c-μ))]

end OMA.Aux_mo287928

theorem OMA.solution : type_of% @OMA.S_mo_287928.main := by
  intro A hA σ a b c h1 h2
  have hE : ∀ (a b c μ ν : ℝ) (w : Fin 3 → ℝ), OMA.S_mo_287928.errorSq ![a,b,c] μ ν w =
      ((a-μ)^2 + (b-μ)^2 + (c-μ)^2) - 2*(ν-μ)*((a-μ)*w 0^2+(b-μ)*w 1^2+(c-μ)*w 2^2)
        + (ν-μ)^2 * (w 0^2 + w 1^2 + w 2^2)^2 := by
    intro a b c μ ν w
    simp [OMA.S_mo_287928.errorSq, Fin.sum_univ_three, Matrix.diagonal, Matrix.vecMulVec]
    ring
  refine ⟨?_, ?_⟩
  · rw [hE]; simp; ring
  · intro μ ν w hw
    rw [hE]
    have hw' : w 0^2 + w 1^2 + w 2^2 = 1 := by simpa [Fin.sum_univ_three] using hw
    rw [hw']
    have := OMA.Aux_mo287928.key a b c μ ν (w 0) (w 1) (w 2) hw' h1 h2
    simpa using this
