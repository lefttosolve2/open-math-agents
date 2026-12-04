import OMAStatements.S_arxiv_1911_12041
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-1911.12041`: The Landweber step of a cutter is a cutter

Let `L x := x - γ • A.adjoint (A x - T (A x))`, where `T` is a cutter on `K`, `0 < γ < 1 / ‖A‖ ^ 2`,
and `w₀` satisfies `T (A w₀) = A w₀`.

1. Clearly `L w₀ = w₀`.
2. For any fixed point `w` of `L`, `A.adjoint (A w - T (A w)) = 0`, so `A w - T (A w)` is
   orthogonal to `A w - A w₀`. Combining this with the cutter inequality for `T` at `A w` and `A w₀`
   gives `‖T (A w) - A w‖ ^ 2 ≤ 0`, hence `T (A w) = A w`.
3. For any `x` and fixed point `w` of `L`, setting `d := A x - T (A x)` gives
   `inner ℝ (L x - x) (L x - w) = -γ * inner ℝ d (A (x - w)) + γ ^ 2 * ‖A.adjoint d‖ ^ 2`.
   The cutter inequality yields `‖d‖ ^ 2 ≤ inner ℝ d (A (x - w))`, while
   `‖A.adjoint d‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖d‖ ^ 2` and `γ * ‖A‖ ^ 2 ≤ 1`, proving
   `inner ℝ (L x - x) (L x - w) ≤ 0`.
-/

namespace OMA.S_arxiv_1911_12041.ProofAux

open OMA.S_arxiv_1911_12041 (Cutter)

private lemma fixed_of_landweber_fixed {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (A : H →L[ℝ] K) (T : K → K) (γ : ℝ) (hγ : 0 < γ)
    (hT : Cutter T) {w₀ w : H} (hw₀ : T (A w₀) = A w₀)
    (hw : w - γ • A.adjoint (A w - T (A w)) = w) :
    T (A w) = A w := by
  have hsmul : γ • A.adjoint (A w - T (A w)) = 0 := by
    calc γ • A.adjoint (A w - T (A w))
        = w - (w - γ • A.adjoint (A w - T (A w))) := by abel
      _ = w - w := by rw [hw]
      _ = 0 := sub_self w
  have hadj : A.adjoint (A w - T (A w)) = 0 :=
    (smul_eq_zero.1 hsmul).resolve_left hγ.ne'
  have horth : inner ℝ (A w - T (A w)) (A w - A w₀) = 0 := by
    rw [← map_sub A, ← ContinuousLinearMap.adjoint_inner_left, hadj, inner_zero_left]
  have hnorm_sq : ‖T (A w) - A w‖ ^ 2 ≤ 0 := by
    have hdecomp : T (A w) - A w₀ = (T (A w) - A w) + (A w - A w₀) := by abel
    have h1 := hT.2 (A w) (A w₀) hw₀
    rw [hdecomp, inner_add_right, real_inner_self_eq_norm_sq] at h1
    have hneg : inner ℝ (T (A w) - A w) (A w - A w₀) = 0 := by
      have hsub : T (A w) - A w = -(A w - T (A w)) := by abel
      rw [hsub, inner_neg_left, horth, neg_zero]
    linarith
  have hzero : ‖T (A w) - A w‖ ^ 2 = 0 := le_antisymm hnorm_sq (sq_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 (eq_zero_of_pow_eq_zero hzero))

private lemma cutter_step {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (A : H →L[ℝ] K) (T : K → K) (γ : ℝ) (hγ : 0 < γ) (hγA : γ < 1 / ‖A‖ ^ 2)
    (hT : Cutter T) {w : H} (hTw : T (A w) = A w) (x : H) :
    inner ℝ ((x - γ • A.adjoint (A x - T (A x))) - x)
      ((x - γ • A.adjoint (A x - T (A x))) - w) ≤ 0 := by
  set d := A x - T (A x)
  have hL1 : (x - γ • A.adjoint d) - x = -(γ • A.adjoint d) := by abel
  have hL2 : (x - γ • A.adjoint d) - w = (x - w) - γ • A.adjoint d := by abel
  have hexpand : inner ℝ ((x - γ • A.adjoint d) - x) ((x - γ • A.adjoint d) - w) =
      -(γ * inner ℝ d (A (x - w))) + γ * (γ * ‖A.adjoint d‖ ^ 2) := by
    rw [hL1, hL2, inner_sub_right, inner_neg_left, inner_neg_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_left A (x - w) d, real_inner_self_eq_norm_sq]
    ring
  have hd_inner : ‖d‖ ^ 2 ≤ inner ℝ d (A (x - w)) := by
    have hsplit : A (x - w) = d + (T (A x) - A w) := by
      rw [map_sub]
      dsimp only [d]
      abel
    rw [hsplit, inner_add_right, real_inner_self_eq_norm_sq]
    have hcut := hT.2 (A x) (A w) hTw
    have hneg : inner ℝ d (T (A x) - A w) = -inner ℝ (T (A x) - A x) (T (A x) - A w) := by
      have hd' : d = -(T (A x) - A x) := by
        dsimp only [d]
        abel
      rw [hd', inner_neg_left]
    linarith
  have hadj_norm : ‖A.adjoint d‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖d‖ ^ 2 := by
    have h1 : ‖A.adjoint d‖ ≤ ‖A.adjoint‖ * ‖d‖ := ContinuousLinearMap.le_opNorm A.adjoint d
    have h2 : ‖A.adjoint‖ = ‖A‖ := LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint A
    rw [h2] at h1
    calc ‖A.adjoint d‖ ^ 2
        ≤ (‖A‖ * ‖d‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = ‖A‖ ^ 2 * ‖d‖ ^ 2 := mul_pow ‖A‖ ‖d‖ 2
  have hγA_le : γ * ‖A‖ ^ 2 ≤ 1 := by
    by_cases hA0 : ‖A‖ = 0
    · rw [hA0]
      norm_num
    · have hApos : 0 < ‖A‖ ^ 2 := sq_pos_of_ne_zero hA0
      have hmul := mul_lt_mul_of_pos_right hγA hApos
      rw [one_div_mul_cancel hApos.ne'] at hmul
      exact hmul.le
  have hstep1 : γ * ‖d‖ ^ 2 ≤ γ * inner ℝ d (A (x - w)) :=
    mul_le_mul_of_nonneg_left hd_inner hγ.le
  have hstep2 : γ * (γ * ‖A.adjoint d‖ ^ 2) ≤ γ * (γ * (‖A‖ ^ 2 * ‖d‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hadj_norm hγ.le) hγ.le
  have hstep3 : γ * (γ * (‖A‖ ^ 2 * ‖d‖ ^ 2)) ≤ γ * ‖d‖ ^ 2 := by
    calc γ * (γ * (‖A‖ ^ 2 * ‖d‖ ^ 2))
        = (γ * ‖A‖ ^ 2) * (γ * ‖d‖ ^ 2) := by ring
      _ ≤ 1 * (γ * ‖d‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hγA_le (mul_nonneg hγ.le (sq_nonneg ‖d‖))
      _ = γ * ‖d‖ ^ 2 := one_mul _
  linarith

end OMA.S_arxiv_1911_12041.ProofAux

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12041.main := by
  intro H K _ _ _ _ _ _ A T γ hγ hγA hT ⟨w₀, hw₀⟩
  refine ⟨⟨w₀, ?_⟩, ?_⟩
  · simp only [hw₀, sub_self, map_zero, smul_zero, sub_zero]
  · intro x w hw
    have hTw := OMA.S_arxiv_1911_12041.ProofAux.fixed_of_landweber_fixed A T γ hγ hT hw₀ hw
    exact OMA.S_arxiv_1911_12041.ProofAux.cutter_step A T γ hγ hγA hT hTw x
