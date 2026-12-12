import OMAStatements.S_mo_139026
import Mathlib
open OMA.S_mo_139026 Finset

theorem OMA.S_mo_139026.phi_inj (z w : ℚ × ℚ) (h : ((z).1 : ℂ) + ((z).2 : ℂ) * Complex.I = ((w).1 : ℂ) + ((w).2 : ℂ) * Complex.I) : z = w := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

theorem OMA.S_mo_139026.phi_add (z w : ℚ × ℚ) : ((cAdd z w).1 : ℂ) + ((cAdd z w).2 : ℂ) * Complex.I = (((z).1 : ℂ) + ((z).2 : ℂ) * Complex.I) + (((w).1 : ℂ) + ((w).2 : ℂ) * Complex.I) := by
  simp only [cAdd]; push_cast; ring
theorem OMA.S_mo_139026.phi_sub (z w : ℚ × ℚ) : ((cSub z w).1 : ℂ) + ((cSub z w).2 : ℂ) * Complex.I = (((z).1 : ℂ) + ((z).2 : ℂ) * Complex.I) - (((w).1 : ℂ) + ((w).2 : ℂ) * Complex.I) := by
  simp only [cSub]; push_cast; ring
theorem OMA.S_mo_139026.phi_mul (z w : ℚ × ℚ) : ((cMul z w).1 : ℂ) + ((cMul z w).2 : ℂ) * Complex.I = (((z).1 : ℂ) + ((z).2 : ℂ) * Complex.I) * (((w).1 : ℂ) + ((w).2 : ℂ) * Complex.I) := by
  simp only [cMul]; push_cast
  linear_combination (-((z.2 : ℂ) * (w.2 : ℂ))) * Complex.I_sq
theorem OMA.S_mo_139026.phi_conj (z : ℚ × ℚ) : ((cConj z).1 : ℂ) + ((cConj z).2 : ℂ) * Complex.I = (starRingEnd ℂ) (((z).1 : ℂ) + ((z).2 : ℂ) * Complex.I) := by
  simp only [cConj, map_add, map_mul, map_ratCast, Complex.conj_I]; push_cast; ring
theorem OMA.S_mo_139026.phi_pair (x y : ℚ) : ((((x, y) : ℚ × ℚ)).1 : ℂ) + ((((x, y) : ℚ × ℚ)).2 : ℂ) * Complex.I = (x : ℂ) + (y : ℂ) * Complex.I := rfl
theorem OMA.S_mo_139026.phi_zero : ((((0, 0) : ℚ × ℚ)).1 : ℂ) + ((((0, 0) : ℚ × ℚ)).2 : ℂ) * Complex.I = 0 := by simp
theorem OMA.S_mo_139026.normSq_eq (z : ℚ × ℚ) :
    ((cNormSq z : ℚ) : ℂ) = (((z).1 : ℂ) + ((z).2 : ℂ) * Complex.I) * (starRingEnd ℂ) (((z).1 : ℂ) + ((z).2 : ℂ) * Complex.I) := by
  simp only [cNormSq, map_add, map_mul, map_ratCast, Complex.conj_I]; push_cast
  linear_combination ((z.2 : ℂ) * (z.2 : ℂ)) * Complex.I_sq

theorem OMA.S_mo_139026.finSumC_eq : ∀ (n : ℕ) (f : Fin n → ℚ × ℚ),
    ((finSumC n f).1 : ℂ) + ((finSumC n f).2 : ℂ) * Complex.I = ∑ i, (((f i).1 : ℂ) + ((f i).2 : ℂ) * Complex.I)
  | 0, f => by simp [finSumC]
  | n + 1, f => by
    rw [finSumC, OMA.S_mo_139026.phi_add, OMA.S_mo_139026.finSumC_eq n, Fin.sum_univ_castSucc]

theorem OMA.S_mo_139026.finSumQ_eq : ∀ (n : ℕ) (f : Fin n → ℚ), finSumQ n f = ∑ i, f i
  | 0, f => by simp [finSumQ]
  | n + 1, f => by rw [finSumQ, OMA.S_mo_139026.finSumQ_eq n, Fin.sum_univ_castSucc]

theorem OMA.S_mo_139026.M_tr (r : ℕ) (A : Fin r → Fin r → ℚ × ℚ) :
    ((matTr r A).1 : ℂ) + ((matTr r A).2 : ℂ) * Complex.I = Matrix.trace (Matrix.of fun i j => ((A i j).1 : ℂ) + ((A i j).2 : ℂ) * Complex.I) := by
  rw [matTr, OMA.S_mo_139026.finSumC_eq]; rfl
theorem OMA.S_mo_139026.M_mul (r : ℕ) (A B : Fin r → Fin r → ℚ × ℚ) :
    (Matrix.of fun i j => ((matMul r A B i j).1 : ℂ) + ((matMul r A B i j).2 : ℂ) * Complex.I) = (Matrix.of fun i j => ((A i j).1 : ℂ) + ((A i j).2 : ℂ) * Complex.I) * (Matrix.of fun i j => ((B i j).1 : ℂ) + ((B i j).2 : ℂ) * Complex.I) := by
  ext i j
  simp only [Matrix.of_apply, matMul, OMA.S_mo_139026.finSumC_eq, OMA.S_mo_139026.phi_mul, Matrix.mul_apply]
theorem OMA.S_mo_139026.M_adj (r : ℕ) (A : Fin r → Fin r → ℚ × ℚ) :
    (Matrix.of fun i j => ((matAdj r A i j).1 : ℂ) + ((matAdj r A i j).2 : ℂ) * Complex.I) = Matrix.conjTranspose (Matrix.of fun i j => ((A i j).1 : ℂ) + ((A i j).2 : ℂ) * Complex.I) := by
  ext i j
  simp only [Matrix.of_apply, matAdj, OMA.S_mo_139026.phi_conj, Matrix.conjTranspose_apply, Complex.star_def]
theorem OMA.S_mo_139026.M_id (r : ℕ) : (Matrix.of fun i j => ((matId r i j).1 : ℂ) + ((matId r i j).2 : ℂ) * Complex.I) = 1 := by
  ext i j
  simp only [Matrix.of_apply, matId, Matrix.one_apply]
  split_ifs <;> simp
theorem OMA.S_mo_139026.M_add (r : ℕ) (A B : Fin r → Fin r → ℚ × ℚ) :
    (Matrix.of fun i j => ((matAdd r A B i j).1 : ℂ) + ((matAdd r A B i j).2 : ℂ) * Complex.I) = (Matrix.of fun i j => ((A i j).1 : ℂ) + ((A i j).2 : ℂ) * Complex.I) + (Matrix.of fun i j => ((B i j).1 : ℂ) + ((B i j).2 : ℂ) * Complex.I) := by
  ext i j; simp only [Matrix.of_apply, matAdd, OMA.S_mo_139026.phi_add, Matrix.add_apply]
theorem OMA.S_mo_139026.M_sub (r : ℕ) (A B : Fin r → Fin r → ℚ × ℚ) :
    (Matrix.of fun i j => ((matSub r A B i j).1 : ℂ) + ((matSub r A B i j).2 : ℂ) * Complex.I) = (Matrix.of fun i j => ((A i j).1 : ℂ) + ((A i j).2 : ℂ) * Complex.I) - (Matrix.of fun i j => ((B i j).1 : ℂ) + ((B i j).2 : ℂ) * Complex.I) := by
  ext i j; simp only [Matrix.of_apply, matSub, OMA.S_mo_139026.phi_sub, Matrix.sub_apply]
theorem OMA.S_mo_139026.M_scale (r : ℕ) (c : ℚ × ℚ) (A : Fin r → Fin r → ℚ × ℚ) :
    (Matrix.of fun i j => ((matScale r c A i j).1 : ℂ) + ((matScale r c A i j).2 : ℂ) * Complex.I) = (((c).1 : ℂ) + ((c).2 : ℂ) * Complex.I) • (Matrix.of fun i j => ((A i j).1 : ℂ) + ((A i j).2 : ℂ) * Complex.I) := by
  ext i j; simp only [Matrix.of_apply, matScale, OMA.S_mo_139026.phi_mul, Matrix.smul_apply, smul_eq_mul]
theorem OMA.S_mo_139026.M_tf (r : ℕ) (A : Fin r → Fin r → ℚ × ℚ) :
    (Matrix.of fun i j => ((matTraceFree r A i j).1 : ℂ) + ((matTraceFree r A i j).2 : ℂ) * Complex.I) = (Matrix.of fun i j => ((A i j).1 : ℂ) + ((A i j).2 : ℂ) * Complex.I) - (Matrix.trace (Matrix.of fun i j => ((A i j).1 : ℂ) + ((A i j).2 : ℂ) * Complex.I) / (r : ℂ)) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
  rw [matTraceFree, OMA.S_mo_139026.M_sub, OMA.S_mo_139026.M_scale, OMA.S_mo_139026.M_id, ← OMA.S_mo_139026.M_tr]
  congr 2
  simp only
  push_cast; ring
theorem OMA.S_mo_139026.M_frob (r : ℕ) (X : Fin r → Fin r → ℚ × ℚ) :
    ((matFrobSq r X : ℚ) : ℂ) = Matrix.trace ((Matrix.of fun i j => ((X i j).1 : ℂ) + ((X i j).2 : ℂ) * Complex.I) * Matrix.conjTranspose (Matrix.of fun i j => ((X i j).1 : ℂ) + ((X i j).2 : ℂ) * Complex.I)) := by
  rw [matFrobSq, OMA.S_mo_139026.finSumQ_eq]
  push_cast
  simp only [OMA.S_mo_139026.finSumQ_eq, Nat.cast_sum, Rat.cast_sum, OMA.S_mo_139026.normSq_eq, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def]

theorem OMA.S_mo_139026.part1 (r : ℕ) (hr : r ≥ 1) (A D B : Fin r → Fin r → ℚ × ℚ) :
    bogomolovDisc r A D B =
      cMul (2 * (r : ℚ), 0)
        (cSub (matTr r (matMul r (matTraceFree r B) (matAdj r (matTraceFree r B))))
              (matTr r (matMul r (matTraceFree r A) (matTraceFree r D)))) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  apply OMA.S_mo_139026.phi_inj
  simp only [bogomolovDisc, chern2, chern1Sq, OMA.S_mo_139026.phi_sub, OMA.S_mo_139026.phi_mul, OMA.S_mo_139026.phi_pair, OMA.S_mo_139026.M_tr,
    OMA.S_mo_139026.M_mul, OMA.S_mo_139026.M_adj, OMA.S_mo_139026.M_tf]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.trace_conjTranspose, smul_eq_mul,
    Fintype.card_fin, smul_smul, star_div₀, star_natCast, Complex.star_def]
  push_cast
  field_simp
  ring

theorem OMA.S_mo_139026.cn_nonneg (z : ℚ × ℚ) : 0 ≤ cNormSq z :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
theorem OMA.S_mo_139026.cn_zero (z : ℚ × ℚ) : cNormSq z = 0 ↔ z = (0, 0) := by
  constructor
  · intro h
    unfold cNormSq at h
    have h1 : z.1 * z.1 = 0 := by nlinarith [mul_self_nonneg z.1, mul_self_nonneg z.2]
    have h2 : z.2 * z.2 = 0 := by nlinarith [mul_self_nonneg z.1, mul_self_nonneg z.2]
    exact Prod.ext (mul_self_eq_zero.mp h1) (mul_self_eq_zero.mp h2)
  · rintro rfl; simp [cNormSq]
theorem OMA.S_mo_139026.frob_nonneg (r : ℕ) (X : Fin r → Fin r → ℚ × ℚ) : 0 ≤ matFrobSq r X := by
  rw [matFrobSq, OMA.S_mo_139026.finSumQ_eq]
  refine sum_nonneg (fun i _ => ?_)
  rw [OMA.S_mo_139026.finSumQ_eq]
  exact sum_nonneg (fun j _ => OMA.S_mo_139026.cn_nonneg _)
theorem OMA.S_mo_139026.frob_zero (r : ℕ) (X : Fin r → Fin r → ℚ × ℚ) :
    matFrobSq r X = 0 ↔ ∀ i j, X i j = (0, 0) := by
  rw [matFrobSq, OMA.S_mo_139026.finSumQ_eq, sum_eq_zero_iff_of_nonneg (fun i _ => by
    rw [OMA.S_mo_139026.finSumQ_eq]; exact sum_nonneg (fun j _ => OMA.S_mo_139026.cn_nonneg _))]
  constructor
  · intro h i j
    have hi := h i (mem_univ _)
    rw [OMA.S_mo_139026.finSumQ_eq, sum_eq_zero_iff_of_nonneg (fun j _ => OMA.S_mo_139026.cn_nonneg _)] at hi
    exact (OMA.S_mo_139026.cn_zero _).mp (hi j (mem_univ _))
  · intro h i _
    rw [OMA.S_mo_139026.finSumQ_eq]
    exact sum_eq_zero (fun j _ => (OMA.S_mo_139026.cn_zero _).mpr (h i j))
theorem OMA.S_mo_139026.tf_twist (r : ℕ) (hr : r ≥ 1) (X : Fin r → Fin r → ℚ × ℚ) (c : ℚ × ℚ) :
    matTraceFree r (matAdd r X (matScale r c (matId r))) = matTraceFree r X := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hM : (Matrix.of fun i j => ((matTraceFree r (matAdd r X (matScale r c (matId r))) i j).1 : ℂ) + ((matTraceFree r (matAdd r X (matScale r c (matId r))) i j).2 : ℂ) * Complex.I) = (Matrix.of fun i j => ((matTraceFree r X i j).1 : ℂ) + ((matTraceFree r X i j).2 : ℂ) * Complex.I) := by
    rw [OMA.S_mo_139026.M_tf, OMA.S_mo_139026.M_tf, OMA.S_mo_139026.M_add, OMA.S_mo_139026.M_scale, OMA.S_mo_139026.M_id]
    simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    generalize (Matrix.of fun i j => ((X i j).1 : ℂ) + ((X i j).2 : ℂ) * Complex.I) = XM
    ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> field_simp <;> ring
  funext i j
  apply OMA.S_mo_139026.phi_inj
  have := congrArg (fun Y : Matrix (Fin r) (Fin r) ℂ => Y i j) hM
  simp only [Matrix.of_apply] at this
  exact this

/-- Map ℚ×ℚ to ℂ and the matrices to Matrix (Fin r) (Fin r) ℂ; the discriminant becomes
2r(tr(B°B°ᴴ) − tr(A°D°)) by trace algebra, Hermitian A with A + D = λI gives D° = −A° so it is a
sum of squared moduli (zero iff all trace-free parts vanish), scalar twists leave X° unchanged, and
the rank-2 examples are direct computations. -/
theorem OMA.solution : type_of% @OMA.S_mo_139026.main := by
  refine ⟨fun r hr A D B => ⟨?_, OMA.S_mo_139026.part1 r hr A D B⟩, fun r hr A D B lam hA hD hAD => ?_,
    fun r hr A D B alpha delta beta => ?_, ?_⟩
  · have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    apply OMA.S_mo_139026.phi_inj
    rw [OMA.S_mo_139026.M_tr, OMA.S_mo_139026.M_tf, OMA.S_mo_139026.phi_zero]
    simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    rw [div_mul_cancel₀ _ hr', sub_self]
  · have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    have hrq : (0 : ℚ) < r := by exact_mod_cast hr
    have hA' : Matrix.conjTranspose (Matrix.of fun i j => ((A i j).1 : ℂ) + ((A i j).2 : ℂ) * Complex.I) = (Matrix.of fun i j => ((A i j).1 : ℂ) + ((A i j).2 : ℂ) * Complex.I) := by rw [← OMA.S_mo_139026.M_adj, hA]
    have hAD' : (Matrix.of fun i j => ((A i j).1 : ℂ) + ((A i j).2 : ℂ) * Complex.I) + (Matrix.of fun i j => ((D i j).1 : ℂ) + ((D i j).2 : ℂ) * Complex.I) = (lam : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
      rw [← OMA.S_mo_139026.M_add, hAD, OMA.S_mo_139026.M_scale, OMA.S_mo_139026.M_id, OMA.S_mo_139026.phi_pair]; simp
    have hD' : (Matrix.of fun i j => ((D i j).1 : ℂ) + ((D i j).2 : ℂ) * Complex.I) = (lam : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) - (Matrix.of fun i j => ((A i j).1 : ℂ) + ((A i j).2 : ℂ) * Complex.I) := by rw [← hAD']; abel
    have hDA : (Matrix.of fun i j => ((matTraceFree r D i j).1 : ℂ) + ((matTraceFree r D i j).2 : ℂ) * Complex.I) = -(Matrix.of fun i j => ((matTraceFree r A i j).1 : ℂ) + ((matTraceFree r A i j).2 : ℂ) * Complex.I) := by
      rw [OMA.S_mo_139026.M_tf, OMA.S_mo_139026.M_tf, hD']
      simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      generalize (Matrix.of fun i j => ((A i j).1 : ℂ) + ((A i j).2 : ℂ) * Complex.I) = XA
      ext i j
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> field_simp <;> ring
    have hAh : Matrix.conjTranspose (Matrix.of fun i j => ((matTraceFree r A i j).1 : ℂ) + ((matTraceFree r A i j).2 : ℂ) * Complex.I) = (Matrix.of fun i j => ((matTraceFree r A i j).1 : ℂ) + ((matTraceFree r A i j).2 : ℂ) * Complex.I) := by
      rw [OMA.S_mo_139026.M_tf, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hA',
        star_div₀, ← Matrix.trace_conjTranspose, hA', star_natCast]
    have fA := OMA.S_mo_139026.M_frob r (matTraceFree r A)
    have fB := OMA.S_mo_139026.M_frob r (matTraceFree r B)
    rw [hAh] at fA
    have key : bogomolovDisc r A D B =
        (2 * (r : ℚ) * (matFrobSq r (matTraceFree r A) + matFrobSq r (matTraceFree r B)), 0) := by
      rw [OMA.S_mo_139026.part1 r hr]
      apply OMA.S_mo_139026.phi_inj
      simp only [OMA.S_mo_139026.phi_mul, OMA.S_mo_139026.phi_pair, OMA.S_mo_139026.phi_sub, OMA.S_mo_139026.M_tr, OMA.S_mo_139026.M_mul, OMA.S_mo_139026.M_adj]
      rw [hDA, Matrix.mul_neg, Matrix.trace_neg, ← fA, ← fB]
      push_cast; ring
    have FA0 := OMA.S_mo_139026.frob_nonneg r (matTraceFree r A)
    have FB0 := OMA.S_mo_139026.frob_nonneg r (matTraceFree r B)
    refine ⟨key, ?_, ?_⟩
    · rw [key]
      show 0 ≤ 2 * (r : ℚ) * (matFrobSq r (matTraceFree r A) + matFrobSq r (matTraceFree r B))
      exact mul_nonneg (by positivity) (add_nonneg FA0 FB0)
    · rw [key]
      show 2 * (r : ℚ) * (matFrobSq r (matTraceFree r A) + matFrobSq r (matTraceFree r B)) = 0 ↔ _
      constructor
      · intro h
        have hsum : matFrobSq r (matTraceFree r A) + matFrobSq r (matTraceFree r B) = 0 := by
          rcases mul_eq_zero.mp h with h' | h'
          · exfalso; linarith
          · exact h'
        have eA := (OMA.S_mo_139026.frob_zero r (matTraceFree r A)).mp (by linarith)
        refine ⟨eA, fun i j => ?_, (OMA.S_mo_139026.frob_zero r (matTraceFree r B)).mp (by linarith)⟩
        apply OMA.S_mo_139026.phi_inj
        have := congrArg (fun X : Matrix (Fin r) (Fin r) ℂ => X i j) hDA
        simp only [Matrix.of_apply, Matrix.neg_apply] at this
        rw [this, eA i j]; simp
      · rintro ⟨eA, -, eB⟩
        rw [(OMA.S_mo_139026.frob_zero r _).mpr eA, (OMA.S_mo_139026.frob_zero r _).mpr eB]; ring
  · dsimp only
    refine ⟨fun i j => by rw [OMA.S_mo_139026.tf_twist r hr], ?_⟩
    rw [OMA.S_mo_139026.part1 r hr, OMA.S_mo_139026.part1 r hr, OMA.S_mo_139026.tf_twist r hr, OMA.S_mo_139026.tf_twist r hr, OMA.S_mo_139026.tf_twist r hr]
  · dsimp only
    have u00 : unstableDiag2 0 0 = (1, 0) := rfl
    have u01 : unstableDiag2 0 1 = (0, 0) := rfl
    have u10 : unstableDiag2 1 0 = (0, 0) := rfl
    have u11 : unstableDiag2 1 1 = (-1, 0) := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [matAdj, cConj, u00, u01, u10, u11]
    · simp [chern1Sq, matTr, finSumC, cMul, cSub, cAdd, matAdj, cConj, u00, u11]
    · simp [bogomolovDisc, chern2, chern1Sq, matTr, matMul, finSumC, cMul, cSub, cAdd, matAdj, cConj,
        u00, u01, u10, u11]
      norm_num
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [matAdj, cConj, matId]
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [matAdd, matScale, cAdd, cMul, matId]
      all_goals norm_num
    · simp [chern1Sq, matTr, finSumC, cMul, cSub, cAdd, matAdj, cConj, matId]
      norm_num
    · simp [chern2, matTr, matMul, finSumC, cMul, cSub, cAdd, matAdj, cConj, matId]
      norm_num
    · simp [bogomolovDisc, chern2, chern1Sq, matTr, matMul, finSumC, cMul, cSub, cAdd, matAdj, cConj,
        matId]
      norm_num
