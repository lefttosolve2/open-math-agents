import OMAReductions.R_Erdos101_erdos_101_R54
import Mathlib

/-!
# Erdos101.erdos_101.R54.H1: line centroid, Leibniz identity and the variance floor

All points are explicit affine combinations of `p₀` and `p₃`; the identities are polynomial and the
strict bound reduces to `0 < ‖p₃ - p₀‖² * (r₁ - r₂)²`.
-/

namespace OMA.R54H1Proof

lemma lm (P Q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap P Q t) i = P i + t * (Q i - P i) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

end OMA.R54H1Proof

open OMA.R54H1Proof in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R54.H1 := by
  intro S B hB L hL p₀ p₁ p₂ p₃ r₁ r₂ hne hr h0 h3 e1 e2
  subst e1 e2
  dsimp only
  have hd : 0 < (p₃ 0 - p₀ 0) ^ 2 + (p₃ 1 - p₀ 1) ^ 2 := by
    by_contra h
    push_neg at h
    have a0 : p₃ 0 - p₀ 0 = 0 := by nlinarith [sq_nonneg (p₃ 0 - p₀ 0), sq_nonneg (p₃ 1 - p₀ 1)]
    have a1 : p₃ 1 - p₀ 1 = 0 := by nlinarith [sq_nonneg (p₃ 0 - p₀ 0), sq_nonneg (p₃ 1 - p₀ 1)]
    apply hne
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]; linarith
    · simp only [Fin.mk_one, Fin.isValue]; linarith
  have hr2 : 0 < (r₁ - r₂) ^ 2 := by
    have : r₁ - r₂ ≠ 0 := by linarith
    positivity
  refine ⟨AffineMap.lineMap_mem _ h0 h3, ?_⟩
  simp only [lm]
  refine ⟨by ring, by ring, by ring, fun Q => ⟨by ring, ?_⟩⟩
  nlinarith [mul_pos hd hr2, mul_nonneg hd.le (sq_nonneg (r₁ + r₂ - 1))]
