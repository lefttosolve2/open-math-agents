import OMAStatements.S_mo_459060
import Mathlib

open OMA.S_mo_459060 Matrix

namespace OMA.P_mo_459060

def w4 : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 1, 1; 1, 0, 0, 0; 1, 0, 0, 0; 1, 0, 0, 0]

lemma w4_graph : IsWeightedGraph w4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [w4]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [w4]
  · intro i; fin_cases i <;> simp [w4]

lemma quad4 (x : Fin 4 → ℝ) : x ⬝ᵥ (laplacian w4 *ᵥ x) =
    (x 0 - x 1)^2 + (x 0 - x 2)^2 + (x 0 - x 3)^2 := by
  simp [laplacian, w4, dotProduct, mulVec, Fin.sum_univ_four, Matrix.sub_apply,
    Matrix.diagonal_apply]
  ring

lemma norm4 (x : Fin 4 → ℝ) : x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  simp [dotProduct, Fin.sum_univ_four]; ring

lemma eig4 : 16 ≤ eigenvalueBound w4 := by
  unfold eigenvalueBound
  have hb : BddAbove ((fun x : Fin 4 → ℝ => (x ⬝ᵥ (laplacian w4 *ᵥ x)) / (x ⬝ᵥ x)) ''
      {x | x ≠ 0}) := by
    refine ⟨6, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    simp only
    rw [quad4, norm4]
    rcases (le_or_gt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) 0) with h | h
    · rw [div_eq_mul_inv]
      have : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 0 := le_antisymm h (by positivity)
      rw [this]; simp
    · rw [div_le_iff₀ h]
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 + x 2), sq_nonneg (x 0 + x 3)]
  have hmem : (4 : ℝ) ∈ ((fun x : Fin 4 → ℝ => (x ⬝ᵥ (laplacian w4 *ᵥ x)) / (x ⬝ᵥ x)) ''
      {x | x ≠ 0}) := by
    refine ⟨![3, -1, -1, -1], ?_, ?_⟩
    · intro h
      have := congrFun h 0
      simp at this
    · simp only
      rw [quad4, norm4]
      simp [Matrix.vecHead, Matrix.vecTail]
      norm_num
  have := le_csSup hb hmem
  push_cast
  linarith

lemma sdp4 : sdpBound w4 ≤ 12 := by
  unfold sdpBound
  have hsum : (∑ i, ∑ j, w4 i j) = 6 := by
    simp [w4, Fin.sum_univ_four]; norm_num
  have hne : ((fun X : Matrix (Fin 4) (Fin 4) ℝ => ∑ i, ∑ j, w4 i j * X i j) ''
      {X | (∀ i, X i i = 1) ∧ X.PosSemidef}).Nonempty :=
    ⟨_, ⟨1, ⟨fun i => by simp, Matrix.PosSemidef.one⟩, rfl⟩⟩
  have hlow : -6 ≤ sInf ((fun X : Matrix (Fin 4) (Fin 4) ℝ => ∑ i, ∑ j, w4 i j * X i j) ''
      {X | (∀ i, X i i = 1) ∧ X.PosSemidef}) := by
    refine le_csInf hne ?_
    rintro _ ⟨X, ⟨hd, hX⟩, rfl⟩
    have h1 := hX.dotProduct_mulVec_nonneg ![1, 1, 0, 0]
    have h2 := hX.dotProduct_mulVec_nonneg ![1, 0, 1, 0]
    have h3 := hX.dotProduct_mulVec_nonneg ![1, 0, 0, 1]
    simp [dotProduct, mulVec, Fin.sum_univ_four] at h1 h2 h3
    simp [w4, Fin.sum_univ_four]
    have d0 := hd 0
    have d1 := hd 1
    have d2 := hd 2
    have d3 := hd 3
    linarith
  linarith

theorem q1 : Question1 := by
  refine ⟨4, w4, w4_graph, ?_⟩
  have := eig4
  have := sdp4
  intro h
  linarith

/-- The complete graph `K_n`. -/
def wK (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j => 1 - (1 : Matrix (Fin n) (Fin n) ℝ) i j

lemma wK_graph (n : ℕ) : IsWeightedGraph (wK n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j; simp only [wK, Matrix.one_apply, eq_comm]
  · intro i j; simp only [wK, Matrix.one_apply]; split_ifs <;> norm_num
  · intro i; simp [wK]

lemma wK_lap (n : ℕ) (u : Fin n → ℝ) :
    laplacian (wK n) *ᵥ u = fun i => (n : ℝ) * u i - ∑ j, u j := by
  funext i
  rw [laplacian, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]
  simp [wK, mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply]

lemma wK_cut (n : ℕ) (y : Fin n → ℝ) (hy : IsSignVector y) :
    cutValue (wK n) y = (n : ℝ) ^ 2 - (∑ i, y i) ^ 2 := by
  have hsq : ∀ i, y i * y i = 1 := by
    intro i; rcases hy i with h | h <;> rw [h] <;> norm_num
  simp only [cutValue, wK, sub_mul, one_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, hsq, sub_self, Finset.sum_const_zero,
    sub_zero, mul_sub, mul_one]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [sq, sq, Finset.sum_mul_sum]
  ring

theorem q2 : ¬ Question2 := by
  rintro ⟨α, hα, h⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / α)
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < m := lt_trans (by positivity) hm
    exact_mod_cast this
  set n := m + m with hn
  have hnR : (n : ℝ) = 2 * m := by rw [hn]; push_cast; ring
  have hn2 : 2 ≤ n := by omega
  let i0 : Fin n := ⟨0, by omega⟩
  let v : Fin n → ℝ := fun i => (n : ℝ) * (if i = i0 then 1 else 0) - 1
  have hvsum : ∑ i, v i = 0 := by
    simp [v, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hv0 : v i0 = (n : ℝ) - 1 := by simp [v]
  have hvi : ∀ i, i ≠ i0 → v i = -1 := by intro i hi; simp [v, hi]
  have hnR2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hvne : ∀ i, v i ≠ 0 := by
    intro i
    by_cases hi : i = i0
    · rw [hi, hv0]; linarith
    · rw [hvi i hi]; norm_num
  have hdom : IsDominantEigenvector (wK n) v := by
    refine ⟨fun h => hvne i0 (by rw [h]; rfl), n, ?_, ?_⟩
    · rw [wK_lap, hvsum]; funext i; simp
    · intro ν u hu hL
      rw [wK_lap] at hL
      have hc : ∀ i, (n : ℝ) * u i - ∑ j, u j = ν * u i := by
        intro i; have := congrFun hL i; simpa using this
      have hsum : ν * ∑ j, u j = 0 := by
        have := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hc i)
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
        linarith
      rcases mul_eq_zero.mp hsum with h0 | h0
      · rw [h0]; positivity
      · obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
          by_contra hcon
          push Not at hcon
          exact hu (funext hcon)
        have := hc i
        rw [h0, sub_zero] at this
        have := mul_right_cancel₀ hi this
        linarith
  -- the sign-rounded cut
  have hs : signRound v = fun i => if i = i0 then 1 else -1 := by
    funext i
    by_cases hi : i = i0
    · simp only [signRound, hi, if_true, hv0]; rw [if_pos (by linarith)]
    · simp only [signRound, hi, if_false, hvi i hi]; norm_num
  have hssign : IsSignVector (signRound v) := by
    intro i; rw [hs]; by_cases hi : i = i0 <;> simp [hi]
  have hssum : ∑ i, signRound v i = 2 - n := by
    rw [hs]
    have : (fun i : Fin n => if i = i0 then (1 : ℝ) else -1) =
        fun i => 2 * (if i = i0 then 1 else 0) - 1 := by
      funext i; split_ifs <;> norm_num
    rw [this]
    simp [Finset.sum_sub_distrib, ← Finset.mul_sum]
  -- a balanced cut
  let y : Fin n → ℝ := fun i => if i.val < m then 1 else -1
  have hysign : IsSignVector y := by
    intro i; simp only [y]; split_ifs <;> simp
  have hysum : ∑ i, y i = 0 := by
    simp only [y, n]
    rw [Fin.sum_univ_add]
    simp
  have key := h n (wK n) (wK_graph n) v hdom hvne y hysign
  rw [wK_cut n y hysign, wK_cut n _ hssign, hysum, hssum, hnR] at key
  have : α * m < 2 := by nlinarith
  have := (div_lt_iff₀ hα).mp hm
  linarith

end OMA.P_mo_459060

theorem OMA.solution : type_of% @OMA.S_mo_459060.main := ⟨OMA.P_mo_459060.q1, OMA.P_mo_459060.q2⟩
