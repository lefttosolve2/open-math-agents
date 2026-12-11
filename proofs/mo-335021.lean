-- Upstream: statements/mo-335021.lean (declaration OMA.S_mo_335021.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_335021
import Mathlib

namespace OMA.S_mo_335021

theorem sb_rb {m r : ℕ} (C : Matrix (Fin m) (Fin r) ℝ) : rightBlock C = Matrix.fromCols 0 C := by
  ext i j; rcases j with j | j <;> rfl

theorem sb_lin {n : ℕ} (a b c u : Fin n → ℝ × ℝ)
    (h : ∀ i, (a i).1 + (b i).1 + (c i).1 = 0 ∧ (a i).2 + (b i).2 + (c i).2 = 0) :
    stdSympForm n u c = -stdSympForm n u a - stdSympForm n u b ∧
    stdSympForm n c u = -stdSympForm n a u - stdSympForm n b u := by
  unfold stdSympForm
  constructor
  · rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨h1, h2⟩ := h i
    have e1 : (c i).1 = -(a i).1 - (b i).1 := by linarith
    have e2 : (c i).2 = -(a i).2 - (b i).2 := by linarith
    rw [e1, e2]; ring
  · rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨h1, h2⟩ := h i
    have e1 : (c i).1 = -(a i).1 - (b i).1 := by linarith
    have e2 : (c i).2 = -(a i).2 - (b i).2 := by linarith
    rw [e1, e2]; ring

theorem sb_anti {n : ℕ} (u v : Fin n → ℝ × ℝ) : stdSympForm n u v = -stdSympForm n v u := by
  unfold stdSympForm; rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sb_p1 (m r : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin m) (Fin r) ℝ)
    (D Di E : Matrix (Fin r) (Fin r) ℝ) (hE : E.transpose = E) (h1 : D * Di = 1) (h2 : Di * D = 1) :
    ∃ P P_inv : Matrix (Fin m ⊕ (Fin r ⊕ Fin r)) (Fin m ⊕ (Fin r ⊕ Fin r)) ℝ,
        P * P_inv = 1 ∧ P_inv * P = 1 ∧
        P.transpose * coisotropicBlockMatrix A C D E * P = hyperbolicSplitMatrix A := by
  have t1 : Di.transpose * D.transpose = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  have t2 : D.transpose * Di.transpose = 1 := by rw [← Matrix.transpose_mul, h2, Matrix.transpose_one]
  have a1 : ∀ {k : Type} [Fintype k] (Y : Matrix (Fin r) k ℝ), D * (Di * Y) = Y := fun Y => by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have a2 : ∀ {k : Type} [Fintype k] (Y : Matrix (Fin r) k ℝ), Di * (D * Y) = Y := fun Y => by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have a3 : ∀ {k : Type} [Fintype k] (Y : Matrix (Fin r) k ℝ), Di.transpose * (D.transpose * Y) = Y := fun Y => by rw [← Matrix.mul_assoc, t1, Matrix.one_mul]
  have a4 : ∀ {k : Type} [Fintype k] (Y : Matrix (Fin r) k ℝ), D.transpose * (Di.transpose * Y) = Y := fun Y => by rw [← Matrix.mul_assoc, t2, Matrix.one_mul]
  let K : Matrix (Fin r) (Fin m) ℝ := -(Di.transpose * C.transpose)
  let N : Matrix (Fin r) (Fin r) ℝ := -((1/2 : ℝ) • (Di.transpose * E))
  refine ⟨Matrix.fromBlocks 1 0 (Matrix.fromRows K 0) (Matrix.fromBlocks Di.transpose N 0 1),
    Matrix.fromBlocks 1 0 (Matrix.fromRows (-(D.transpose * K)) 0) (Matrix.fromBlocks D.transpose (-(D.transpose * N)) 0 1), ?_, ?_, ?_⟩
  · simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_mul_fromRows, K, N]
    simp [Matrix.mul_neg, Matrix.mul_smul, ← Matrix.mul_assoc, t1, t2, ← Matrix.fromBlocks_one, Matrix.fromRows_zero]
    ext i j; rcases i with i | i <;> simp
  · simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_mul_fromRows, K, N]
    simp [Matrix.mul_neg, Matrix.mul_smul, ← Matrix.mul_assoc, t1, t2, ← Matrix.fromBlocks_one, Matrix.fromRows_zero]
    ext i j; rcases i with i | i <;> simp
  · simp only [coisotropicBlockMatrix, hyperbolicSplitMatrix, sb_rb, Matrix.fromBlocks_transpose, Matrix.transpose_fromCols,
      Matrix.transpose_fromRows, Matrix.fromBlocks_multiply, Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_mul_fromBlocks,
      Matrix.fromCols_mul_fromRows, K, N]
    simp [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_mul, Matrix.mul_assoc, hE, a1, a2, a3, a4, t1, t2, h1, h2, Matrix.fromRows_zero, Matrix.fromCols_zero]
    have hc : Matrix.fromCols (0 : Matrix (Fin m) (Fin r) ℝ) C + Matrix.fromCols 0 (-C) = 0 := by
      ext i j; rcases j with j | j <;> simp
    rw [hc]
    refine ⟨by simp, by simp, ?_, ?_⟩
    · simp [Matrix.fromBlocks_mul_fromRows, Matrix.mul_neg, ← Matrix.mul_assoc, t2]
      ext i j; rcases i with i | i <;> simp
    · simp [Matrix.fromBlocks_multiply, Matrix.mul_neg, Matrix.mul_smul, ← Matrix.mul_assoc, t2]
      ext i j; simp; ring

theorem sb_main : type_of% @main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m r A C D Di E hA hE h1 h2
    obtain ⟨P, Pi, hP1, hP2, hP⟩ := sb_p1 m r A C D Di E hE h1 h2
    refine ⟨⟨P, Pi, hP1, hP2, hP⟩, ?_⟩
    let B : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ := Matrix.fromBlocks 1 1 1 (-1)
    let R : Matrix (Fin m ⊕ (Fin r ⊕ Fin r)) (Fin m ⊕ (Fin r ⊕ Fin r)) ℝ := Matrix.fromBlocks 1 0 0 B
    let Ri : Matrix (Fin m ⊕ (Fin r ⊕ Fin r)) (Fin m ⊕ (Fin r ⊕ Fin r)) ℝ := Matrix.fromBlocks 1 0 0 ((1/2 : ℝ) • B)
    have hB : B * B = (2 : ℝ) • 1 := by
      simp only [B, Matrix.fromBlocks_multiply]
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply] <;> split_ifs <;> norm_num
    have hR : R * Ri = 1 := by
      simp only [R, Ri, Matrix.fromBlocks_multiply, Matrix.mul_smul, hB, smul_smul]
      norm_num
    have hR' : Ri * R = 1 := by
      simp only [R, Ri, Matrix.fromBlocks_multiply, Matrix.smul_mul, hB, smul_smul]
      norm_num
    refine ⟨P * R, Ri * Pi, ?_, ?_, ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, hR, Matrix.one_mul, hP1]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Pi, hP2, Matrix.one_mul, hR']
    · rw [Matrix.transpose_mul]
      have e : R.transpose * P.transpose * coisotropicBlockMatrix A C D E * (P * R) =
          R.transpose * (P.transpose * coisotropicBlockMatrix A C D E * P) * R := by
        simp only [Matrix.mul_assoc]
      rw [e, hP]
      simp only [R, B, hyperbolicSplitMatrix, signedDiagSplitMatrix, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
      simp
      simp only [Matrix.fromBlocks_multiply]
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply, Matrix.ofNat_apply] <;> (try split_ifs) <;> norm_num
  · intro r v h
    funext i
    rcases i with i | i
    · have := congrFun h (Sum.inr i)
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply] using this
    · have := congrFun h (Sum.inl i)
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply] using this
  · intro n A B C hA hB hC t₁ ht₁ t₂ ht₂
    obtain ⟨a1, b1, c1⟩ := t₁
    obtain ⟨a2, b2, c2⟩ := t₂
    obtain ⟨ha1, hb1, hc1, s1⟩ := ht₁
    obtain ⟨ha2, hb2, hc2, s2⟩ := ht₂
    simp only [wallForm] at *
    have l1 := sb_lin a2 b2 c2 b1 s2
    have l2 := sb_lin a1 b1 c1 a2 s1
    have l3 := sb_lin a1 b1 c1 (c2) s1
    have l4 := sb_lin a2 b2 c2 a1 s2
    have ic := hC c1 hc1 c2 hc2
    have ib := hB b1 hb1 b2 hb2
    have ia := hA a1 ha1 a2 ha2
    have x1 := sb_anti a2 b1
    have x2 := sb_anti b1 a2
    have x3 := sb_anti a1 c2
    have l5 := sb_lin a2 b2 c2 a1 s2
    have l6 := sb_lin a2 b2 c2 c1 s2
    have l7 := sb_lin a1 b1 c1 b2 s1
    have x4 := sb_anti a1 b2
    have x5 := sb_anti b2 a1
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [l1.1, l1.2, l2.1, l2.2, l3.1, l3.2, l4.1, l4.2, l5.1, l5.2, l6.1, l6.2, l7.1, l7.2]
  · simp only [IsSympIsotropic, stdSympForm, wallTripleSpace, wallForm, Fin.sum_univ_one, Set.mem_setOf_eq, Fin.forall_fin_one]
    refine ⟨?_, ?_, ?_, ⟨(fun _ => (1, 0), fun _ => (0, 1), fun _ => (-1, -1)), ?_⟩, ?_, ?_⟩
    · intro u hu v hv; rw [hu, hv]; ring
    · intro u hu v hv; rw [hu, hv]; ring
    · intro u hu v hv; rw [hu, hv]; ring
    · norm_num
    · rintro ⟨a, b, c⟩ ⟨ha, hb, hc, s1, s2⟩ h0
      simp only at *
      rw [ha, hb]
      have e1 : (a 0).1 = -(c 0).1 := by linarith
      have e2 : (b 0).2 = -(c 0).1 := by linarith
      rw [e1, e2]; nlinarith [sq_pos_of_ne_zero h0]
    · rintro ⟨a, b, c⟩ ⟨ha, hb, hc, s1, s2⟩ h0
      simp only at *
      rw [ha, hb]
      have e1 : (b 0).1 = -(c 0).1 := by linarith
      have e2 : (a 0).2 = -(c 0).1 := by linarith
      rw [e1, e2]; nlinarith [sq_pos_of_ne_zero h0]

end OMA.S_mo_335021

theorem OMA.solution : type_of% @OMA.S_mo_335021.main := OMA.S_mo_335021.sb_main
