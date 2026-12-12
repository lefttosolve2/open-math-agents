import OMAStatements.S_mo_335021
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_mo_335021 Matrix

namespace OMA.P_mo_335021

lemma row_eq {m r : ℕ} (C : Matrix (Fin m) (Fin r) ℝ) :
    rightBlock C = fromCols 0 C := by
  ext i (j | j) <;> rfl

lemma half_cancel {n : Type*} (F : Matrix n n ℝ) :
    (-(1 / 2 : ℝ)) • F + (F + (-(1 / 2 : ℝ)) • F) = 0 := by
  ext i j
  change -(1 / 2 : ℝ) * F i j + (F i j + -(1 / 2 : ℝ) * F i j) = 0
  ring

lemma half_double {n : Type*} (F : Matrix n n ℝ) :
    (1 / 2 : ℝ) • (2 • F) = F := by
  ext i j
  simp [smul_add, two_nsmul, Matrix.smul_apply, smul_eq_mul]
  <;> ring

lemma skew (n : ℕ) (u v : Fin n → ℝ × ℝ) :
    stdSympForm n u v = -stdSympForm n v u := by
  unfold stdSympForm
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma right_add (n : ℕ) (u v w : Fin n → ℝ × ℝ) :
    stdSympForm n u (v + w) = stdSympForm n u v + stdSympForm n u w := by
  unfold stdSympForm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change _ * (_ + _) - _ * (_ + _) = _
  ring

lemma right_neg (n : ℕ) (u v : Fin n → ℝ × ℝ) :
    stdSympForm n u (-v) = -stdSympForm n u v := by
  unfold stdSympForm
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change _ * (-_) - _ * (-_) = _
  ring

lemma left_add (n : ℕ) (u v w : Fin n → ℝ × ℝ) :
    stdSympForm n (u + v) w = stdSympForm n u w + stdSympForm n v w := by
  rw [skew n (u + v) w, right_add, skew n u w, skew n v w]
  ring

lemma left_neg (n : ℕ) (u v : Fin n → ℝ × ℝ) :
    stdSympForm n (-u) v = -stdSympForm n u v := by
  rw [skew n (-u) v, right_neg, ← skew n u v]

end OMA.P_mo_335021

open OMA.P_mo_335021

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_335021.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m r A C D J E _ hE hDJ hJD
    let X := C * J
    let F := J.transpose * E * J
    let T := (-(1 / 2 : ℝ)) • F
    let U : Matrix (Fin r ⊕ Fin r) (Fin m) ℝ := fromRows (-X.transpose) 0
    let V : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ := fromBlocks 1 T 0 J
    let W : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ := fromBlocks 1 (-(T * D)) 0 D
    let P := fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 U V
    let I := fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 (-(W * U)) W
    have hvw : V * W = 1 := by simp [V, W, fromBlocks_multiply, hJD, fromBlocks_one]
    have hwv : W * V = 1 := by
      simp [V, W, fromBlocks_multiply, Matrix.mul_assoc, hDJ, fromBlocks_one]
    have hpi : P * I = 1 := by
      simp [P, I, Matrix.fromBlocks_multiply, ← Matrix.mul_assoc, hvw, fromBlocks_one]
    have hip : I * P = 1 := by
      simp [P, I, Matrix.fromBlocks_multiply, hwv, fromBlocks_one]
    have ht : T.transpose = T := by
      simp [T, F, hE, Matrix.mul_assoc]
    have hd : J.transpose * D.transpose = 1 := by
      simpa using congrArg Matrix.transpose hDJ
    have hd' : D.transpose * J.transpose = 1 := by
      simpa using congrArg Matrix.transpose hJD
    have hf : T + (F + T) = 0 := half_cancel F
    have hc : fromRows (0 : Matrix (Fin r) (Fin m) ℝ) C.transpose +
        fromRows 0 (-C.transpose) = 0 := by
      ext (i | i) j <;> simp
    have he : J.transpose * (D.transpose * T + E * J) = T + F := by
      rw [Matrix.mul_add, ← Matrix.mul_assoc, hd, Matrix.one_mul, ← Matrix.mul_assoc]
    have hb : fromCols (0 : Matrix (Fin m) (Fin r) ℝ) X +
        fromCols 0 (-X) = 0 := by
      ext i (j | j) <;> simp
    have hp : P.transpose * coisotropicBlockMatrix A C D E * P =
        hyperbolicSplitMatrix A := by
      rw [Matrix.mul_assoc]
      simp [P, U, V, coisotropicBlockMatrix, hyperbolicSplitMatrix, row_eq,
        fromBlocks_transpose, fromBlocks_multiply, transpose_fromCols, transpose_fromRows,
        fromCols_mul_fromRows, fromCols_mul_fromBlocks, fromBlocks_mul_fromRows,
        hDJ, hd, hd', ht, ← Matrix.mul_assoc, X, hb, hc, he, add_comm T F, hf]
    refine ⟨⟨P, I, hpi, hip, hp⟩, ?_⟩
    let L : Matrix (Fin r) (Fin r) ℝ := 1
    let K := fromBlocks L L L (-L)
    let S := fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0 K
    let N := fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0 ((1 / 2 : ℝ) • K)
    have hk : K * K = 2 • (1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ) := by
      rw [← fromBlocks_one, fromBlocks_smul]
      simp [K, L, fromBlocks_multiply, two_nsmul]
      exact one_add_one_eq_two
    have hsn : S * N = 1 := by
      simp only [S, N, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
        zero_add, add_zero, smul_zero, Matrix.mul_smul, hk, half_double, fromBlocks_one]
    have hns : N * S = 1 := by
      simp only [S, N, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
        zero_add, add_zero, smul_zero, Matrix.smul_mul, hk, half_double, fromBlocks_one]
    have hneg : -L + -L = -(L + L) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.neg_apply]
      ring
    have hs : S.transpose * hyperbolicSplitMatrix A * S = signedDiagSplitMatrix A := by
      simp only [S, K, L, hyperbolicSplitMatrix, signedDiagSplitMatrix, fromBlocks_transpose,
        transpose_one, transpose_zero, transpose_neg, fromBlocks_multiply, Matrix.mul_zero,
        Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg,
        zero_add, add_zero, add_neg_cancel, neg_add_cancel, two_nsmul, hneg]
    refine ⟨P * S, N * I, ?_, ?_, ?_⟩
    · rw [← mul_assoc, mul_assoc P, hsn, mul_one, hpi]
    · rw [← mul_assoc, mul_assoc N, hip, mul_one, hns]
    · calc
        _ = S.transpose * (P.transpose * coisotropicBlockMatrix A C D E * P) * S := by
          simp only [transpose_mul, mul_assoc]
        _ = _ := by rw [hp, hs]
  · intro r v hv
    let H : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ := fromBlocks 0 1 1 0
    have h : H * H = 1 := by simp [H, fromBlocks_multiply, fromBlocks_one]
    change H.mulVec v = 0 at hv
    simpa only [mulVec_mulVec, h, one_mulVec, mulVec_zero] using
      congrArg (fun w => H.mulVec w) hv
  · rintro n A B C hA hB hC ⟨a, b, c⟩ ⟨ha, hb, hc, h⟩ ⟨x, y, z⟩ ⟨hx, hy, hz, h'⟩
    dsimp only at h h' ⊢
    have ec : c = -(a + b) := by
      funext i
      apply Prod.ext
      · change (c i).1 = -((a i).1 + (b i).1)
        linarith [(h i).1]
      · change (c i).2 = -((a i).2 + (b i).2)
        linarith [(h i).2]
    have ez : z = -(x + y) := by
      funext i
      apply Prod.ext
      · change (z i).1 = -((x i).1 + (y i).1)
        linarith [(h' i).1]
      · change (z i).2 = -((x i).2 + (y i).2)
        linarith [(h' i).2]
    have hax := hA a ha x hx
    have hby := hB b hb y hy
    have hcz := hC c hc z hz
    rw [ec, ez, left_neg, right_neg, neg_neg, left_add, right_add, right_add, hax, hby] at hcz
    have hs := skew n b x
    simp only [wallForm]
    refine ⟨by linarith, ?_, ?_, by linarith⟩
    · rw [ez, right_neg, right_add, hby]
      linarith
    · rw [ez, ec, right_neg, right_add, left_neg, left_add, hax, hby]
      ring
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu v hv
      change (u 0).2 = 0 at hu
      change (v 0).2 = 0 at hv
      simp [stdSympForm, hu, hv]
    · intro u hu v hv
      change (u 0).1 = 0 at hu
      change (v 0).1 = 0 at hv
      simp [stdSympForm, hu, hv]
    · intro u hu v hv
      change (u 0).1 = (u 0).2 at hu
      change (v 0).1 = (v 0).2 at hv
      simp [stdSympForm, hu, hv]
    · refine ⟨(fun _ => (1, 0), fun _ => (0, 1), fun _ => (-1, -1)), ?_, ?_⟩
      · refine ⟨rfl, rfl, rfl, ?_⟩
        intro i
        norm_num
      · norm_num [wallForm, stdSympForm]
    · rintro ⟨a, b, c⟩ ⟨ha, hb, hc, h⟩ hn
      dsimp only at h hn ⊢
      change (a 0).2 = 0 at ha
      change (b 0).1 = 0 at hb
      change (c 0).1 = (c 0).2 at hc
      have h₁ : (a 0).1 = -(c 0).1 := by linarith [(h 0).1]
      have h₂ : (b 0).2 = -(c 0).1 := by linarith [(h 0).2]
      simp [wallForm, stdSympForm, ha, hb, h₁, h₂]
      exact hn
    · rintro ⟨a, b, c⟩ ⟨ha, hb, hc, h⟩ hn
      dsimp only at h hn ⊢
      change (a 0).1 = 0 at ha
      change (b 0).2 = 0 at hb
      change (c 0).1 = (c 0).2 at hc
      have h₁ : (a 0).2 = -(c 0).1 := by linarith [(h 0).2]
      have h₂ : (b 0).1 = -(c 0).1 := by linarith [(h 0).1]
      simp [wallForm, stdSympForm, ha, hb, h₁, h₂]
      exact hn
