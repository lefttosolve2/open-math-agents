import OMAStatements.S_mo_448003
import Mathlib

/-!
Disproof of MO 448003:
We take `n = 3`, `r = 4`, `𝕜 = ℝ`, the regular tetrahedral vectors
`u₀ = (1, 1, 1)`, `u₁ = (1, -1, -1)`, `u₂ = (-1, 1, -1)`, `u₃ = (-1, -1, 1)`,
weights `w = (100, 101, 102, 103)`, and real symmetric matrices
`Aⱼ = wⱼ (3 uⱼ uⱼᵀ - I₃)`.
At each projective basis point `[eⱼ] ∈ ℝP³`, `f([eⱼ]) = 8 wⱼ ∈ {800, 808, 816, 824}`
is a strict local maximum, yielding 4 > 3 distinct local maximum values.
-/

namespace OMA.P_mo_448003

open OMA.S_mo_448003

private lemma symm_opNorm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (hT : ∀ u v : E, inner ℝ (T u) v = inner ℝ u (T v))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ v : E, |inner ℝ v (T v)| ≤ C * ‖v‖ ^ 2) :
    ‖T‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound T hC fun w => ?_
  by_cases hw : T w = 0
  · simp [hw, mul_nonneg hC (norm_nonneg w)]
  have hTw_pos : 0 < ‖T w‖ := norm_pos_iff.mpr hw
  by_cases hw0 : w = 0
  · simp [hw0]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  set u : E := (‖w‖ / ‖T w‖) • T w
  have hu_norm : ‖u‖ = ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hw_pos.le hTw_pos.le),
      div_mul_cancel₀ _ hTw_pos.ne']
  have huTw : inner ℝ u (T w) = ‖w‖ * ‖T w‖ := by
    dsimp [u]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq]
    field_simp [hTw_pos.ne']
  have hpol : 4 * inner ℝ u (T w) =
      inner ℝ (u + w) (T (u + w)) - inner ℝ (u - w) (T (u - w)) := by
    have h1 : inner ℝ (u + w) (T (u + w)) =
        inner ℝ u (T u) + inner ℝ u (T w) + inner ℝ w (T u) + inner ℝ w (T w) := by
      simp only [map_add, inner_add_left, inner_add_right]
      ring
    have h2 : inner ℝ (u - w) (T (u - w)) =
        inner ℝ u (T u) - inner ℝ u (T w) - inner ℝ w (T u) + inner ℝ w (T w) := by
      simp only [map_sub, inner_sub_left, inner_sub_right]
      ring
    have hsym : inner ℝ w (T u) = inner ℝ u (T w) := by rw [real_inner_comm, hT u w]
    linarith
  have hpara : ‖u + w‖ ^ 2 + ‖u - w‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
    have ha : ‖u + w‖ ^ 2 = inner ℝ u u + 2 * inner ℝ u w + inner ℝ w w := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_comm w u]
      ring
    have hs : ‖u - w‖ ^ 2 = inner ℝ u u - 2 * inner ℝ u w + inner ℝ w w := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm w u]
      ring
    rw [ha, hs, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    ring
  have hup := (abs_le.mp (hb (u + w))).2
  have hum := (abs_le.mp (hb (u - w))).1
  have hle : 4 * ‖w‖ * ‖T w‖ ≤ 4 * ‖w‖ * (C * ‖w‖) := by
    have : 4 * (‖w‖ * ‖T w‖) ≤ 2 * C * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
      calc
        4 * (‖w‖ * ‖T w‖) = 4 * inner ℝ u (T w) := by rw [huTw]
        _ = inner ℝ (u + w) (T (u + w)) - inner ℝ (u - w) (T (u - w)) := hpol
        _ ≤ C * ‖u + w‖ ^ 2 - (-(C * ‖u - w‖ ^ 2)) := sub_le_sub hup hum
        _ = C * (‖u + w‖ ^ 2 + ‖u - w‖ ^ 2) := by ring
        _ = 2 * C * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by rw [hpara]; ring
    rw [hu_norm] at this
    linarith
  exact le_of_mul_le_mul_left hle (by positivity)

private def uVec : Fin 4 → Fin 3 → ℝ
  | 0 => ![1, 1, 1]
  | 1 => ![1, -1, -1]
  | 2 => ![-1, 1, -1]
  | 3 => ![-1, -1, 1]

private def wVal : Fin 4 → ℝ
  | 0 => 100
  | 1 => 101
  | 2 => 102
  | 3 => 103

private lemma wVal_bounds (j : Fin 4) : 100 ≤ wVal j ∧ wVal j ≤ 103 := by
  fin_cases j <;> simp [wVal] <;> norm_num

private def Amat (j : Fin 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => wVal j * (3 * uVec j a * uVec j b - if a = b then 1 else 0)

private lemma Amat_hermitian (j : Fin 4) : (Amat j).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, star_trivial, Amat, Matrix.of_apply]
  by_cases hab : a = b
  · subst hab
    rfl
  · congr 1
    simp [hab, Ne.symm hab]
    ring

private lemma uVec_dot (i j : Fin 4) :
    (∑ p : Fin 3, uVec i p * uVec j p) = if i = j then 3 else -1 := by
  fin_cases i <;> fin_cases j <;> simp [uVec, Fin.sum_univ_three] <;> norm_num

private lemma uVec_parseval (y : Fin 3 → ℝ) :
    (∑ i : Fin 4, (∑ p : Fin 3, uVec i p * y p) ^ 2) = 4 * ∑ p : Fin 3, y p ^ 2 := by
  simp [Fin.sum_univ_four, Fin.sum_univ_three, uVec]
  ring

private lemma euclidean_norm_sq (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = ∑ p : Fin 3, (v p) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma euclidean4_norm_sq (x : EuclideanSpace ℝ (Fin 4)) :
    ‖x‖ ^ 2 = ∑ i : Fin 4, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma inner_toEuclideanCLM_eq (M : Matrix (Fin 3) (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ v ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)) M v) =
      ∑ a : Fin 3, ∑ b : Fin 3, M a b * (v a * v b) := by
  change inner ℝ v ((↑(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3) M) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) v) = _
  rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, EuclideanSpace.inner_eq_star_dotProduct]
  change (Matrix.toEuclideanLin M v).ofLp ⬝ᵥ star v.ofLp = _
  rw [Matrix.toEuclideanLin_apply]
  simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change M a b * v.ofLp b * v.ofLp a = M a b * (v.ofLp a * v.ofLp b)
  ring

private lemma inner_Amat_eq (j : Fin 4) (v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ v ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)) (Amat j) v) =
      wVal j * (3 * (∑ p : Fin 3, uVec j p * v p) ^ 2 - ‖v‖ ^ 2) := by
  rw [inner_toEuclideanCLM_eq, euclidean_norm_sq]
  simp only [Amat, Matrix.of_apply]
  have h1 : (∑ a : Fin 3, ∑ b : Fin 3,
      wVal j * (3 * uVec j a * uVec j b - (if a = b then (1 : ℝ) else 0)) * (v a * v b)) =
      wVal j * (3 * ∑ a : Fin 3, ∑ b : Fin 3, (uVec j a * v a) * (uVec j b * v b) -
        ∑ a : Fin 3, ∑ b : Fin 3, (if a = b then (1 : ℝ) else 0) * (v a * v b)) := by
    have hpull : (∑ a : Fin 3, ∑ b : Fin 3,
        wVal j * (3 * uVec j a * uVec j b - (if a = b then (1 : ℝ) else 0)) * (v a * v b)) =
        wVal j * ∑ a : Fin 3, ∑ b : Fin 3,
          (3 * uVec j a * uVec j b - (if a = b then (1 : ℝ) else 0)) * (v a * v b) := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hpull]
    congr 1
    simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h1]
  congr 1
  congr 1
  · rw [sq, Finset.sum_mul_sum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp [sq]

private lemma amat_norm_eq (j : Fin 4) :
    ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)) (Amat j)‖ = 8 * wVal j := by
  have hw := (wVal_bounds j).1
  apply le_antisymm
  · refine symm_opNorm_le _ ?_ (by linarith) ?_
    · intro u w
      change inner ℝ ((↑(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3) (Amat j)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) u) w =
        inner ℝ u ((↑(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3) (Amat j)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) w)
      rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
      exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (Amat_hermitian j) u w
    · intro v
      rw [inner_Amat_eq]
      have hcs : (∑ p : Fin 3, uVec j p * v p) ^ 2 ≤ 3 * ‖v‖ ^ 2 := by
        rw [euclidean_norm_sq]
        fin_cases j <;> simp [Fin.sum_univ_three, uVec] <;>
          nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2), sq_nonneg (v 2 - v 0),
            sq_nonneg (v 0 + v 1), sq_nonneg (v 1 + v 2), sq_nonneg (v 2 + v 0)]
      have hnorm : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
      rw [abs_le]
      constructor <;> nlinarith
  · set vj : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (uVec j)
    have hvj_sq : ‖vj‖ ^ 2 = 3 := by
      rw [euclidean_norm_sq]
      fin_cases j <;> simp [vj, uVec, Fin.sum_univ_three] <;> norm_num
    have hvj_pos : 0 < ‖vj‖ := by nlinarith [norm_nonneg vj]
    have heig : (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)) (Amat j) vj = (8 * wVal j) • vj := by
      change (↑(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3) (Amat j)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) vj = (8 * wVal j) • vj
      rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
      ext p
      change (Matrix.toEuclideanLin (Amat j) (WithLp.toLp 2 (uVec j))).ofLp p = (8 * wVal j) * uVec j p
      rw [Matrix.toEuclideanLin_apply]
      simp only [Matrix.mulVec, dotProduct, Amat, Matrix.of_apply]
      fin_cases j <;> fin_cases p <;> simp [uVec, Fin.sum_univ_three] <;> ring
    have hle := ContinuousLinearMap.le_opNorm
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)) (Amat j)) vj
    rw [heig, norm_smul, Real.norm_of_nonneg (by linarith)] at hle
    exact le_of_mul_le_mul_right hle hvj_pos

private def eBasis (j : Fin 4) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (Pi.single j 1)

private lemma eBasis_norm (j : Fin 4) : ‖eBasis j‖ = 1 := by
  have hsq : ‖eBasis j‖ ^ 2 = 1 := by
    rw [euclidean4_norm_sq]
    fin_cases j <;> simp [eBasis]
  nlinarith [norm_nonneg (eBasis j)]

private lemma eBasis_ne_zero (j : Fin 4) : eBasis j ≠ 0 := by
  intro h
  have := eBasis_norm j
  rw [h, norm_zero] at this
  norm_num at this

private lemma evalNorm_eBasis (j : Fin 4) :
    evalNorm ℝ Amat (eBasis j) = 8 * wVal j := by
  dsimp [evalNorm]
  have hsum : (∑ i : Fin 4, (eBasis j i) • Amat i) = Amat j := by
    have hpi : ∀ i : Fin 4, eBasis j i = if i = j then 1 else 0 := by
      intro i
      dsimp [eBasis]
      simp [Pi.single_apply, eq_comm]
    simp_rw [hpi]
    simp
  change ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)) (∑ i : Fin 4, (eBasis j i) • Amat i)‖ /
    ‖eBasis j‖ = 8 * wVal j
  rw [hsum, amat_norm_eq, eBasis_norm, div_one]

private lemma quad_lower (j : Fin 4) (x dy : Fin 4 → ℝ) (W S2 t Y2 : ℝ)
    (hW_lo : 100 ≤ W) (hS2_nonneg : 0 ≤ S2) (hS2_lt : S2 < 1 / 400)
    (hY2_nonneg : 0 ≤ Y2)
    (hS2_def : S2 = ∑ i : Fin 4, if i = j then 0 else (x i) ^ 2)
    (hx_abs : ∀ i : Fin 4, i ≠ j → |x i| ≤ 1 / 20)
    (hdy_sq_le : ∀ i : Fin 4, i ≠ j → (dy i) ^ 2 ≤ 4 * Y2) :
    -(8 * W * (1 + S2 / 3) * (3 * t ^ 2 + Y2)) ≤
      W * (24 * t ^ 2 - Y2) +
        ∑ i : Fin 4, if i = j then 0 else
          x i * wVal i * (-6 * t * dy i + 3 * (dy i) ^ 2 - Y2) := by
  have hterm_lo : ∀ i : Fin 4,
      (if i = j then 0 else -11 * W * (x i) ^ 2 * t ^ 2 - (103 / 20 : ℝ) * 11 * Y2 -
        (31 : ℝ) * (t ^ 2 + Y2)) ≤
        (if i = j then 0 else x i * wVal i * (-6 * t * dy i + 3 * (dy i) ^ 2 - Y2)) := by
    intro i
    by_cases hij : i = j
    · simp [hij]
    simp only [if_neg hij]
    have hxi := hx_abs i hij
    have hwi := wVal_bounds i
    have hdy2 := hdy_sq_le i hij
    have hxw : |x i * wVal i| ≤ 103 / 20 := by
      calc
        |x i * wVal i| = |x i| * |wVal i| := abs_mul _ _
        _ = |x i| * wVal i := by rw [abs_of_nonneg (a := wVal i) (by linarith [hwi.1])]
        _ ≤ (1 / 20) * 103 := mul_le_mul hxi hwi.2 (by linarith [hwi.1]) (by norm_num)
        _ = 103 / 20 := by norm_num
    have hcross : -((31 : ℝ) * (t ^ 2 + Y2)) ≤ x i * wVal i * (-6 * t * dy i) := by
      have hb1 : |6 * t * dy i| ≤ 6 * (t ^ 2 + Y2) := by
        have htd : |t * dy i| ≤ t ^ 2 + Y2 := by
          have := sq_nonneg (2 * |t| - |dy i|)
          have : 4 * |t| * |dy i| ≤ 4 * t ^ 2 + (dy i) ^ 2 := by
            nlinarith [sq_abs t, sq_abs (dy i)]
          rw [abs_mul]
          nlinarith
        rw [show 6 * t * dy i = 6 * (t * dy i) by ring, abs_mul,
          abs_of_nonneg (by norm_num)]
        linarith
      have hneg_abs : |-6 * t * dy i| = |6 * t * dy i| := by
        rw [show -6 * t * dy i = -(6 * t * dy i) by ring, abs_neg]
      have hprod : |x i * wVal i * (-6 * t * dy i)| ≤ (103 / 20 : ℝ) * (6 * (t ^ 2 + Y2)) := by
        rw [abs_mul, hneg_abs]
        exact mul_le_mul hxw hb1 (abs_nonneg _) (by norm_num)
      have hle31 : (103 / 20 : ℝ) * (6 * (t ^ 2 + Y2)) ≤ 31 * (t ^ 2 + Y2) := by
        nlinarith [sq_nonneg t, hY2_nonneg]
      linarith [(abs_le.mp hprod).1]
    have hquad : -(103 / 20 : ℝ) * 11 * Y2 ≤ x i * wVal i * (3 * (dy i) ^ 2 - Y2) := by
      have h1 : |3 * (dy i) ^ 2 - Y2| ≤ 11 * Y2 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (dy i)]
      have hprod : |x i * wVal i * (3 * (dy i) ^ 2 - Y2)| ≤ (103 / 20 : ℝ) * (11 * Y2) := by
        rw [abs_mul]
        exact mul_le_mul hxw h1 (abs_nonneg _) (by norm_num)
      linarith [(abs_le.mp hprod).1]
    have hneg : -11 * W * (x i) ^ 2 * t ^ 2 ≤ 0 := by
      have : 0 ≤ 11 * W * (x i) ^ 2 * t ^ 2 := by positivity
      linarith
    nlinarith
  have hsum_lo := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm_lo i
  have hs3 : (∑ i : Fin 4, if i = j then (0 : ℝ) else (1 : ℝ)) = 3 := by
    fin_cases j <;> simp [Fin.sum_univ_four] <;> norm_num
  have hsx : (∑ i : Fin 4, if i = j then (0 : ℝ) else -11 * W * (x i) ^ 2 * t ^ 2) =
      -11 * W * S2 * t ^ 2 := by
    rw [hS2_def, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  have hsplit : (∑ i : Fin 4, if i = j then (0 : ℝ) else
      -11 * W * (x i) ^ 2 * t ^ 2 - (103 / 20 : ℝ) * 11 * Y2 - 31 * (t ^ 2 + Y2)) =
      -11 * W * S2 * t ^ 2 - 3 * ((103 / 20 : ℝ) * 11 * Y2 + 31 * (t ^ 2 + Y2)) := by
    have hadd : (∑ i : Fin 4, if i = j then (0 : ℝ) else
        -11 * W * (x i) ^ 2 * t ^ 2 - (103 / 20 : ℝ) * 11 * Y2 - 31 * (t ^ 2 + Y2)) =
        (∑ i : Fin 4, if i = j then 0 else -11 * W * (x i) ^ 2 * t ^ 2) -
        ((103 / 20 : ℝ) * 11 * Y2 + 31 * (t ^ 2 + Y2)) *
          (∑ i : Fin 4, if i = j then (0 : ℝ) else 1) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [hadd, hsx, hs3]
    ring
  have hbudget : -(8 * W * (1 + S2 / 3) * (3 * t ^ 2 + Y2)) ≤
      W * (24 * t ^ 2 - Y2) +
        (-11 * W * S2 * t ^ 2 - 3 * ((103 / 20 : ℝ) * 11 * Y2 + 31 * (t ^ 2 + Y2))) := by
    have h1 : 0 ≤ (47 * W - 93) * t ^ 2 := by nlinarith [sq_nonneg t]
    have h2 : 0 ≤ (W - 3 * W * S2) * t ^ 2 := by
      refine mul_nonneg ?_ (sq_nonneg t)
      have h3w : 3 * W * S2 ≤ 3 * W * (1 / 400) := by
        refine mul_le_mul_of_nonneg_left hS2_lt.le (by linarith)
      linarith
    have h3 : 0 ≤ 7 * W * Y2 - 3 * ((103 / 20 : ℝ) * 11 + 31) * Y2 := by nlinarith
    have h4 : 0 ≤ 8 / 3 * W * S2 * Y2 := by positivity
    have hexp : 8 * W * (1 + S2 / 3) * (3 * t ^ 2 + Y2) +
        (W * (24 * t ^ 2 - Y2) +
          (-11 * W * S2 * t ^ 2 - 3 * ((103 / 20 : ℝ) * 11 * Y2 + 31 * (t ^ 2 + Y2)))) =
        (47 * W - 93) * t ^ 2 + (W - 3 * W * S2) * t ^ 2 +
          (7 * W * Y2 - 3 * ((103 / 20 : ℝ) * 11 + 31) * Y2) + 8 / 3 * W * S2 * Y2 := by ring
    linarith
  linarith

private lemma quad_upper (j : Fin 4) (x dy : Fin 4 → ℝ) (W S2 t Y2 : ℝ)
    (hW_lo : 100 ≤ W) (hS2_nonneg : 0 ≤ S2) (hY2_nonneg : 0 ≤ Y2)
    (hS2_def : S2 = ∑ i : Fin 4, if i = j then 0 else (x i) ^ 2)
    (hdy_sum : (∑ i : Fin 4, if i = j then 0 else (dy i) ^ 2) = 4 * Y2)
    (hx_abs : ∀ i : Fin 4, i ≠ j → |x i| ≤ 1 / 20)
    (hdy_sq_le : ∀ i : Fin 4, i ≠ j → (dy i) ^ 2 ≤ 4 * Y2) :
    W * (24 * t ^ 2 - Y2) +
        (∑ i : Fin 4, if i = j then 0 else
          x i * wVal i * (-6 * t * dy i + 3 * (dy i) ^ 2 - Y2)) ≤
      8 * W * (1 + S2 / 3) * (3 * t ^ 2 + Y2) := by
  have hterm_up : ∀ i : Fin 4,
      (if i = j then 0 else x i * wVal i * (-6 * t * dy i + 3 * (dy i) ^ 2 - Y2)) ≤
        (if i = j then 0 else
          8 * W * (x i) ^ 2 * t ^ 2 + (9 * 103 ^ 2 / (8 * W)) * (dy i) ^ 2 +
            (103 / 20 : ℝ) * 11 * Y2) := by
    intro i
    by_cases hij : i = j
    · simp [hij]
    simp only [if_neg hij]
    have hxi := hx_abs i hij
    have hwi := wVal_bounds i
    have hdy2 := hdy_sq_le i hij
    have hxw : |x i * wVal i| ≤ 103 / 20 := by
      calc
        |x i * wVal i| = |x i| * |wVal i| := abs_mul _ _
        _ = |x i| * wVal i := by rw [abs_of_nonneg (a := wVal i) (by linarith [hwi.1])]
        _ ≤ (1 / 20) * 103 := mul_le_mul hxi hwi.2 (by linarith [hwi.1]) (by norm_num)
        _ = 103 / 20 := by norm_num
    have hcross : x i * wVal i * (-6 * t * dy i) ≤
        8 * W * (x i) ^ 2 * t ^ 2 + (9 * 103 ^ 2 / (8 * W)) * (dy i) ^ 2 := by
      have hwsq : (wVal i) ^ 2 ≤ 103 ^ 2 := by nlinarith [hwi.1, hwi.2]
      have hdiv : 0 < 8 * W := by linarith
      have hmain : -(6 * (x i) * wVal i * t * dy i) ≤
          8 * W * (x i) ^ 2 * t ^ 2 + (9 * (wVal i) ^ 2 / (8 * W)) * (dy i) ^ 2 := by
        have h1 : 0 ≤ (8 * W * (x i) * t + 3 * wVal i * dy i) ^ 2 / (8 * W) :=
          div_nonneg (sq_nonneg _) hdiv.le
        have h2 : (8 * W * (x i) * t + 3 * wVal i * dy i) ^ 2 / (8 * W) =
            8 * W * (x i) ^ 2 * t ^ 2 + 6 * (x i) * wVal i * t * dy i +
              (9 * (wVal i) ^ 2 / (8 * W)) * (dy i) ^ 2 := by
          field_simp [hdiv.ne']
          ring
        linarith
      have hle_w : (9 * (wVal i) ^ 2 / (8 * W)) * (dy i) ^ 2 ≤
          (9 * 103 ^ 2 / (8 * W)) * (dy i) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact div_le_div_of_nonneg_right (by linarith) hdiv.le
      nlinarith
    have hquad : x i * wVal i * (3 * (dy i) ^ 2 - Y2) ≤ (103 / 20 : ℝ) * 11 * Y2 := by
      have h1 : |3 * (dy i) ^ 2 - Y2| ≤ 11 * Y2 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (dy i)]
      have hprod : |x i * wVal i * (3 * (dy i) ^ 2 - Y2)| ≤ (103 / 20 : ℝ) * (11 * Y2) := by
        rw [abs_mul]
        exact mul_le_mul hxw h1 (abs_nonneg _) (by norm_num)
      linarith [(abs_le.mp hprod).2]
    nlinarith
  have hsum_up := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm_up i
  have hs3 : (∑ i : Fin 4, if i = j then (0 : ℝ) else (1 : ℝ)) = 3 := by
    fin_cases j <;> simp [Fin.sum_univ_four] <;> norm_num
  have hsx : (∑ i : Fin 4, if i = j then (0 : ℝ) else 8 * W * (x i) ^ 2 * t ^ 2) =
      8 * W * S2 * t ^ 2 := by
    rw [hS2_def, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  have hsdy : (∑ i : Fin 4, if i = j then (0 : ℝ) else (9 * 103 ^ 2 / (8 * W)) * (dy i) ^ 2) =
      (9 * 103 ^ 2 / (8 * W)) * (4 * Y2) := by
    rw [← hdy_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  have hconst : (∑ i : Fin 4, if i = j then (0 : ℝ) else (103 / 20 : ℝ) * 11 * Y2) =
      3 * ((103 / 20 : ℝ) * 11 * Y2) := by
    rw [← hs3, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  have hrhs : (∑ i : Fin 4, if i = j then (0 : ℝ) else
      8 * W * (x i) ^ 2 * t ^ 2 + (9 * 103 ^ 2 / (8 * W)) * (dy i) ^ 2 +
        (103 / 20 : ℝ) * 11 * Y2) =
      8 * W * S2 * t ^ 2 + (9 * 103 ^ 2 / (8 * W)) * (4 * Y2) +
        3 * ((103 / 20 : ℝ) * 11 * Y2) := by
    calc
      (∑ i : Fin 4, if i = j then (0 : ℝ) else
          8 * W * (x i) ^ 2 * t ^ 2 + (9 * 103 ^ 2 / (8 * W)) * (dy i) ^ 2 +
            (103 / 20 : ℝ) * 11 * Y2) =
          (∑ i : Fin 4, if i = j then 0 else 8 * W * (x i) ^ 2 * t ^ 2) +
          (∑ i : Fin 4, if i = j then 0 else (9 * 103 ^ 2 / (8 * W)) * (dy i) ^ 2) +
          (∑ i : Fin 4, if i = j then 0 else (103 / 20 : ℝ) * 11 * Y2) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      _ = _ := by rw [hsx, hsdy, hconst]
  have hW_gap : (9 * 103 ^ 2 / (8 * W)) * 4 + 3 * (103 / 20 * 11) ≤ 9 * W := by
    have hdiv : 0 < 8 * W := by linarith
    rw [div_mul_eq_mul_div, ← le_sub_iff_add_le, div_le_iff₀ hdiv]
    nlinarith
  have hY_term : (9 * 103 ^ 2 / (8 * W)) * (4 * Y2) + 3 * ((103 / 20 : ℝ) * 11 * Y2) ≤ 9 * W * Y2 := by
    have hmul := mul_le_mul_of_nonneg_right hW_gap hY2_nonneg
    linarith
  have hSW : 0 ≤ 8 / 3 * W * S2 * Y2 := by positivity
  have hexp : 8 * W * (1 + S2 / 3) * (3 * t ^ 2 + Y2) =
      24 * W * t ^ 2 + 8 * W * Y2 + 8 * W * S2 * t ^ 2 + 8 / 3 * W * S2 * Y2 := by ring
  linarith [hsum_up, hrhs, hY_term, hSW, hexp]

private lemma local_bound (j : Fin 4) (x : EuclideanSpace ℝ (Fin 4))
    (hxj : x j = 1)
    (hS2 : (∑ i : Fin 4, if i = j then 0 else (x i) ^ 2) < (1 / 400 : ℝ)) :
    evalNorm ℝ Amat x ≤ 8 * wVal j := by
  set S2 : ℝ := ∑ i : Fin 4, if i = j then 0 else (x i) ^ 2
  have hS2_nonneg : 0 ≤ S2 := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have hxn : ‖x‖ ^ 2 = 1 + S2 := by
    rw [euclidean4_norm_sq, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hxj, one_pow]
    congr 1
    dsimp [S2]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), if_pos rfl, zero_add]
    exact Finset.sum_congr rfl fun i hi => (if_neg (Finset.mem_erase.mp hi).1).symm
  have hx_pos : 0 < ‖x‖ := by nlinarith [norm_nonneg x]
  have hsqrt : 1 + S2 / 3 ≤ ‖x‖ := by
    have h1 : (1 + S2 / 3) ^ 2 ≤ 1 + S2 := by nlinarith
    have h2 : (1 + S2 / 3) ^ 2 ≤ ‖x‖ ^ 2 := by linarith
    nlinarith [norm_nonneg x]
  set M : Matrix (Fin 3) (Fin 3) ℝ := ∑ i : Fin 4, algebraMap ℝ ℝ (x i) • Amat i
  have hM_herm : M.IsHermitian := by
    dsimp [M]
    ext a b
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := Amat_hermitian i
    have hij : (Amat i) b a = (Amat i) a b := by
      have := congr_fun (congr_fun hi a) b
      simpa [Matrix.conjTranspose_apply, star_trivial] using this
    rw [hij]
  set W : ℝ := wVal j
  have hW_lo : 100 ≤ W := (wVal_bounds j).1
  set C : ℝ := 8 * W * (1 + S2 / 3)
  have hC_nonneg : 0 ≤ C := by positivity
  have hM_op : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)) M‖ ≤ C := by
    refine symm_opNorm_le _ ?_ hC_nonneg ?_
    · intro u w
      change inner ℝ ((↑(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3) M) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) u) w =
        inner ℝ u ((↑(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3) M) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) w)
      rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
      exact Matrix.isSymmetric_toEuclideanLin_iff.mpr hM_herm u w
    · intro v
      set t : ℝ := (∑ p : Fin 3, uVec j p * v p) / 3
      set y : Fin 3 → ℝ := fun p => v p - t * uVec j p
      set Y2 : ℝ := ∑ p : Fin 3, (y p) ^ 2
      have hY2_nonneg : 0 ≤ Y2 := Finset.sum_nonneg fun p _ => sq_nonneg _
      have huj_sq : (∑ p : Fin 3, uVec j p * uVec j p) = 3 := by
        rw [uVec_dot, if_pos rfl]
      have hy_orth : (∑ p : Fin 3, uVec j p * y p) = 0 := by
        dsimp [y]
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have hmul : (∑ p : Fin 3, uVec j p * (t * uVec j p)) =
            t * ∑ p : Fin 3, uVec j p * uVec j p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
        rw [hmul, huj_sq]
        dsimp [t]
        ring
      have hv_sq : ‖v‖ ^ 2 = 3 * t ^ 2 + Y2 := by
        rw [euclidean_norm_sq]
        have hv_eq : ∀ p, v p = y p + t * uVec j p := fun p => by dsimp [y]; ring
        have hexp : (∑ p : Fin 3, (v p) ^ 2) =
            Y2 + 2 * t * (∑ p : Fin 3, uVec j p * y p) +
              t ^ 2 * (∑ p : Fin 3, uVec j p * uVec j p) := by
          dsimp [Y2]
          simp_rw [hv_eq, add_sq, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          · congr 1
            refine Finset.sum_congr rfl fun p _ => by ring
          · refine Finset.sum_congr rfl fun p _ => by ring
        rw [hexp, hy_orth, huj_sq]
        ring
      set dy : Fin 4 → ℝ := fun i => ∑ p : Fin 3, uVec i p * y p
      have hdy_j : dy j = 0 := hy_orth
      have hdy_sum : (∑ i : Fin 4, if i = j then 0 else (dy i) ^ 2) = 4 * Y2 := by
        have htot : (∑ i : Fin 4, (dy i) ^ 2) = 4 * Y2 := uVec_parseval y
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hdy_j, zero_pow two_ne_zero, zero_add] at htot
        have h1 : (∑ i : Fin 4, if i = j then 0 else (dy i) ^ 2) =
            ∑ i ∈ Finset.univ.erase j, (dy i) ^ 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), if_pos rfl, zero_add]
          refine Finset.sum_congr rfl fun i hi => if_neg (Finset.mem_erase.mp hi).1
        rw [h1, htot]
      have hQ : inner ℝ v ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)) M v) =
          W * (24 * t ^ 2 - Y2) +
            ∑ i : Fin 4, if i = j then 0 else
              x i * wVal i * (-6 * t * dy i + 3 * (dy i) ^ 2 - Y2) := by
        have hlin : (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)) M =
            ∑ i : Fin 4, x i • (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)) (Amat i) := by
          have hM_eq : M = ∑ i : Fin 4, x i • Amat i := rfl
          rw [hM_eq, map_sum]
          refine Finset.sum_congr rfl fun i _ => map_smul _ _ _
        rw [hlin]
        simp only [sum_apply, smul_apply, inner_sum, real_inner_smul_right, inner_Amat_eq]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have hsplit : (∑ i : Fin 4, if i = j then 0 else
            x i * wVal i * (-6 * t * dy i + 3 * (dy i) ^ 2 - Y2)) =
            ∑ i ∈ Finset.univ.erase j,
              x i * wVal i * (-6 * t * dy i + 3 * (dy i) ^ 2 - Y2) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), if_pos rfl, zero_add]
          refine Finset.sum_congr rfl fun i hi => if_neg (Finset.mem_erase.mp hi).1
        rw [hsplit]
        congr 1
        · rw [hxj, one_mul]
          have hdot : (∑ p : Fin 3, uVec j p * v p) = 3 * t := by dsimp [t]; ring
          rw [hdot, hv_sq]
          dsimp [W]
          ring
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          have hdot_i : (∑ p : Fin 3, uVec i p * v p) = -t + dy i := by
            have hv_eq : ∀ p, v p = y p + t * uVec j p := fun p => by dsimp [y]; ring
            simp_rw [hv_eq, mul_add, Finset.sum_add_distrib]
            have h1 : (∑ p : Fin 3, uVec i p * (t * uVec j p)) =
                t * ∑ p : Fin 3, uVec i p * uVec j p := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => by ring
            rw [h1, uVec_dot, if_neg hij]
            dsimp [dy]
            ring
          rw [hdot_i, hv_sq]
          ring
      have hx_abs : ∀ i : Fin 4, i ≠ j → |x i| ≤ 1 / 20 := by
        intro i hij
        have hterm : (x i) ^ 2 ≤ S2 := by
          have := Finset.single_le_sum (f := fun k : Fin 4 => if k = j then (0 : ℝ) else (x k) ^ 2)
            (fun k _ => by split_ifs <;> positivity) (Finset.mem_univ i)
          simpa [if_neg hij] using this
        have hsq : (x i) ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by linarith
        nlinarith [abs_nonneg (x i), sq_abs (x i)]
      have hdy_sq_le : ∀ i : Fin 4, i ≠ j → (dy i) ^ 2 ≤ 4 * Y2 := by
        intro i hij
        have := Finset.single_le_sum (f := fun k : Fin 4 => if k = j then (0 : ℝ) else (dy k) ^ 2)
          (fun k _ => by split_ifs <;> positivity) (Finset.mem_univ i)
        rw [hdy_sum] at this
        simpa [if_neg hij] using this
      rw [hQ, hv_sq, abs_le]
      exact ⟨quad_lower j x dy W S2 t Y2 hW_lo hS2_nonneg hS2 hY2_nonneg rfl hx_abs hdy_sq_le,
        quad_upper j x dy W S2 t Y2 hW_lo hS2_nonneg hY2_nonneg rfl hdy_sum hx_abs hdy_sq_le⟩
  dsimp [evalNorm]
  change ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)) M‖ / ‖x‖ ≤ 8 * W
  calc
    ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)) M‖ / ‖x‖ ≤ C / ‖x‖ :=
      div_le_div_of_nonneg_right hM_op hx_pos.le
    _ ≤ (8 * W * ‖x‖) / ‖x‖ := by
      refine div_le_div_of_nonneg_right ?_ hx_pos.le
      dsimp [C]
      nlinarith
    _ = 8 * W := mul_div_cancel_right₀ _ hx_pos.ne'

private lemma isLocalMax_eBasis (j : Fin 4) :
    IsLocalMax (fObj ℝ Amat) (Quotient.mk (rpSetoid 4) ⟨eBasis j, eBasis_ne_zero j⟩) := by
  let pred : {x : EuclideanSpace ℝ (Fin 4) // x ≠ 0} → Prop :=
    fun x => x.1 j ≠ 0 ∧ (∑ i : Fin 4, if i = j then 0 else (x.1 i) ^ 2) < (1 / 400 : ℝ) * (x.1 j) ^ 2
  have hpred_resp : ∀ x y : {x : EuclideanSpace ℝ (Fin 4) // x ≠ 0},
      rpSetoid 4 x y → pred x = pred y := by
    rintro x y ⟨c, hc, hxy⟩
    apply propext
    have hcoord : ∀ i : Fin 4, y.1 i = c * x.1 i := fun i => by rw [← hxy]; rfl
    dsimp [pred]
    simp_rw [hcoord]
    have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    have hsum : (∑ i : Fin 4, if i = j then 0 else (c * x.1 i) ^ 2) =
        c ^ 2 * ∑ i : Fin 4, if i = j then 0 else (x.1 i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [hsum, show (1 / 400 : ℝ) * (c * x.1 j) ^ 2 = c ^ 2 * ((1 / 400 : ℝ) * (x.1 j) ^ 2) by ring]
    have hne : (¬c * x.1 j = 0) ↔ (¬x.1 j = 0) := by simp [hc]
    rw [hne]
    exact and_congr_right fun _ =>
      ⟨fun h => mul_lt_mul_of_pos_left h hc2, fun h => lt_of_mul_lt_mul_left h hc2.le⟩
  let V : Set (Quotient (rpSetoid 4)) := {p | Quotient.lift pred hpred_resp p}
  have hV_open : IsOpen V := by
    rw [isOpen_coinduced]
    change IsOpen (Subtype.val ⁻¹' ({x : EuclideanSpace ℝ (Fin 4) | x j ≠ 0} ∩
      {x : EuclideanSpace ℝ (Fin 4) |
        (∑ i : Fin 4, if i = j then 0 else (x i) ^ 2) < (1 / 400 : ℝ) * (x j) ^ 2}))
    refine IsOpen.preimage continuous_subtype_val ?_
    have hcoord : ∀ i : Fin 4, Continuous (fun x : EuclideanSpace ℝ (Fin 4) => x i) := fun i =>
      (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 4 => ℝ))
    refine IsOpen.inter (isOpen_ne.preimage (hcoord j)) ?_
    refine isOpen_lt (continuous_finsetSum _ fun i _ => ?_) ?_
    · by_cases hij : i = j
      · simp [hij, continuous_const]
      · simp only [if_neg hij]
        exact (hcoord i).pow 2
    · exact continuous_const.mul ((hcoord j).pow 2)
  have hV_mem : Quotient.mk (rpSetoid 4) ⟨eBasis j, eBasis_ne_zero j⟩ ∈ V := by
    change pred ⟨eBasis j, eBasis_ne_zero j⟩
    dsimp [pred]
    fin_cases j <;> simp [eBasis, Fin.sum_univ_four]
  refine Filter.eventually_of_mem (hV_open.mem_nhds hV_mem) ?_
  intro p hp
  rcases Quotient.exists_rep p with ⟨x, rfl⟩
  change pred x at hp
  have hx0 : x.1 j ≠ 0 := hp.1
  let y : EuclideanSpace ℝ (Fin 4) := (x.1 j)⁻¹ • x.1
  have hyj : y j = 1 := by
    change (x.1 j)⁻¹ * x.1 j = 1
    exact inv_mul_cancel₀ hx0
  have hy_ne : y ≠ 0 := fun h => by
    have := congr_arg (fun z : EuclideanSpace ℝ (Fin 4) => z j) h
    rw [hyj] at this
    exact one_ne_zero this
  have hS2 : (∑ i : Fin 4, if i = j then 0 else (y i) ^ 2) < (1 / 400 : ℝ) := by
    have hsum : (∑ i : Fin 4, if i = j then 0 else (y i) ^ 2) =
        ((x.1 j) ^ 2)⁻¹ * ∑ i : Fin 4, if i = j then 0 else (x.1 i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · simp
      · change ((x.1 j)⁻¹ * x.1 i) ^ 2 = ((x.1 j) ^ 2)⁻¹ * (x.1 i) ^ 2
        ring
    rw [hsum]
    have hpos : 0 < (x.1 j) ^ 2 := sq_pos_of_ne_zero hx0
    rw [inv_mul_lt_iff₀ hpos]
    linarith [hp.2]
  have heq : Quotient.mk (rpSetoid 4) x = Quotient.mk (rpSetoid 4) ⟨y, hy_ne⟩ :=
    Quotient.sound ⟨(x.1 j)⁻¹, inv_ne_zero hx0, rfl⟩
  rw [heq]
  change evalNorm ℝ Amat y ≤ evalNorm ℝ Amat (eBasis j)
  rw [evalNorm_eBasis]
  exact local_bound j y hyj hS2

private lemma disproof_aux : ¬ (type_of% @OMA.S_mo_448003.main) := by
  intro ⟨hR, _⟩
  obtain ⟨S, hScard, hSmem⟩ := hR 3 4 (by norm_num) (by norm_num) Amat Amat_hermitian
  have hmem : ∀ j : Fin 4, 8 * wVal j ∈ S := fun j => by
    have h1 := hSmem _ (isLocalMax_eBasis j)
    have h2 : fObj ℝ Amat (Quotient.mk (rpSetoid 4) ⟨eBasis j, eBasis_ne_zero j⟩) = 8 * wVal j :=
      evalNorm_eBasis j
    rwa [h2] at h1
  have hsub : ({800, 808, 816, 824} : Finset ℝ) ⊆ S := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · have h := hmem 0; norm_num [wVal] at h; exact h
    · have h := hmem 1; norm_num [wVal] at h; exact h
    · have h := hmem 2; norm_num [wVal] at h; exact h
    · have h := hmem 3; norm_num [wVal] at h; exact h
  have h4 : 4 ≤ S.card := by
    have := Finset.card_le_card hsub
    norm_num at this
    exact this
  omega

end OMA.P_mo_448003

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448003.main) :=
  OMA.P_mo_448003.disproof_aux
