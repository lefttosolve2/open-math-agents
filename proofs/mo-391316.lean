import OMAStatements.S_mo_391316

open Matrix Polynomial Finset Set
open OMA.S_mo_391316
open scoped Matrix BigOperators

private theorem rankOne_poly {ι : Type*} [Fintype ι] [DecidableEq ι] (v w : ι → ℝ)
    (hn : 0 < Fintype.card ι) :
    (1 + vecMulVec v w).charpoly =
      (X - 1) ^ (Fintype.card ι - 1) * (X - Polynomial.C (1 + v ⬝ᵥ w)) := by
  have h : (1 + vecMulVec v w : Matrix ι ι ℝ) = vecMulVec v w - scalar ι (-1) := by
    rw [map_neg, map_one, sub_neg_eq_add, add_comm]
  rw [h, charpoly_sub_scalar, charpoly_vecMulVec]
  simp only [sub_comp, pow_comp, smul_comp, X_comp,
    map_neg, map_one, ← sub_eq_add_neg, map_add]
  rw [show Fintype.card ι = Fintype.card ι - 1 + 1 by omega]
  rw [show Fintype.card ι - 1 + 1 - 1 = Fintype.card ι - 1 by omega]
  rw [pow_succ, Polynomial.smul_eq_C_mul]
  ring

private theorem spike_gram {n : ℕ} (v : Fin n → ℝ) (t : ℝ) (hv : (∑ i, v i^2) = 1) :
    (spike v t)ᵀ * spike v t = 1 + vecMulVec (fun i => (t^2-1) * v i) v := by
  have hn : v ⬝ᵥ v = 1 := by simpa [dotProduct, pow_two] using hv
  let P := vecMulVec v v
  have hP : P * P = P := by
    simp [P, vecMulVec_mul_vecMulVec, hn]
  have hPt : Pᵀ = P := transpose_vecMulVec _ _
  have hA : spike v t = 1 + (t-1) • P := by
    change 1 + vecMulVec ((t-1) • v) v = 1 + (t-1) • vecMulVec v v
    rw [smul_vecMulVec]
  rw [hA, transpose_add, transpose_one, transpose_smul, hPt, add_mul, mul_add, mul_add,
    one_mul, one_mul, mul_one, smul_mul_assoc, Matrix.mul_smul, hP]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, P]
  ring

private theorem sample_poly {n : ℕ} (v : Fin n → ℝ) (t : ℝ)
    (hv : (∑ i, v i^2) = 1) (s : Finset (Fin n)) (hs : 0 < s.card) :
    (sampleGram (spike v t) s).charpoly =
      (X - 1) ^ (s.card - 1) * (X - Polynomial.C (1 + (t^2-1) * ∑ i ∈ s, v i^2)) := by
  have hh : sampleGram (spike v t) s =
      ((spike v t)ᵀ * spike v t).submatrix ((↑) : ↥s → Fin n) ((↑) : ↥s → Fin n) := by
    ext i j
    rfl
  rw [hh, spike_gram v t hv]
  have hs' : 0 < Fintype.card (↥s) := by simpa using hs
  have hG : (1 + vecMulVec (fun i => (t^2-1) * v i) v).submatrix
      ((↑) : ↥s → Fin n) ((↑) : ↥s → Fin n) =
      1 + vecMulVec (fun i : ↥s => (t^2-1) * v i) (fun i : ↥s => v i) := by
    ext i j
    simp only [submatrix_apply, Matrix.add_apply, Matrix.one_apply, vecMulVec_apply]
    simp only [Subtype.coe_inj]
  rw [hG, rankOne_poly _ _ hs']
  simp only [Fintype.card_coe]
  congr 3
  simp only [dotProduct, mul_assoc, ← Finset.mul_sum, ← pow_two]
  rw [Finset.sum_coe_sort s (fun i => v i ^ 2)]

private theorem cond_sq {n : ℕ} (v : Fin n → ℝ) (t : ℝ)
    (hv : (∑ i, v i^2) = 1) (ht : 1 < t) (s : Finset (Fin n)) (hs : 2 ≤ s.card) :
    caseCondSq (spike v t) s = 1 + (t^2 - 1) * ∑ j ∈ s, v j^2 := by
  let z := 1 + (t^2 - 1) * ∑ j ∈ s, v j^2
  have hz : 1 ≤ z := by
    have ht' : 0 < t^2 - 1 := by nlinarith
    exact le_add_of_nonneg_right (mul_nonneg ht'.le (sum_nonneg fun j _ => sq_nonneg _))
  have hn : s.card - 1 ≠ 0 := by omega
  have hset : eigenSet (sampleGram (spike v t) s) = {1,z} := by
    ext x
    simp only [eigenSet, mem_ofPred_eq, IsRoot, sample_poly v t hv s (by omega),
      eval_mul, eval_pow, eval_sub, eval_X, eval_one, eval_C, mul_eq_zero,
      pow_eq_zero_iff hn, sub_eq_zero, mem_insert_iff, mem_singleton_iff, z]
  unfold caseCondSq
  change sSup (eigenSet (sampleGram (spike v t) s)) /
    sInf (eigenSet (sampleGram (spike v t) s)) = z
  rw [hset, csSup_pair, csInf_pair, max_eq_right hz, min_eq_left hz, div_one]

private theorem full_poly {n : ℕ} (v : Fin n → ℝ) (t : ℝ)
    (hv : (∑ i, v i ^ 2) = 1) (hn : 0 < n) :
    ((spike v t)ᵀ * spike v t).charpoly =
      (X - 1) ^ (n-1) * (X - Polynomial.C (t^2)) := by
  have hdot : ((fun i => (t^2-1) * v i) ⬝ᵥ v) = t^2-1 := by
    simp only [dotProduct, mul_assoc, ← Finset.mul_sum, ← pow_two, hv, mul_one]
  rw [spike_gram v t hv, rankOne_poly _ _ (by simpa using hn), hdot, Fintype.card_fin]
  ring_nf

theorem OMA.solution : type_of% @OMA.S_mo_391316.main := by
  refine ⟨fun n v t hv ht s hs => cond_sq v t hv ht s hs, ?_⟩
  intro n k t hk hkn ht
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hkr : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hknR : (k : ℝ) < n := by exact_mod_cast hkn
  have ht2 : 0 < t^2 - 1 := by nlinarith
  let i₀ : Fin n := ⟨0, hn⟩
  let u (i : Fin n) : ℝ := if i = i₀ then 1 else 0
  let v (_ : Fin n) : ℝ := (Real.sqrt (n : ℝ))⁻¹
  have hu_s (s : Finset (Fin n)) : (∑ i ∈ s, u i ^ 2) = if i₀ ∈ s then 1 else 0 := by
    simp [u, apply_ite (fun x : ℝ => x ^ 2), Finset.sum_ite_eq']
  have hu : (∑ i, u i ^ 2) = 1 := by simpa using hu_s univ
  have hv_s (s : Finset (Fin n)) : (∑ i ∈ s, v i ^ 2) = (s.card : ℝ) / n := by
    simp [v, inv_pow, Real.sq_sqrt hnR.le, div_eq_mul_inv]
  have hv : (∑ i, v i ^ 2) = 1 := by simpa [hnR.ne'] using hv_s univ
  let c := 1 + (t^2-1) * ((k : ℝ) / n)
  have hcr : 0 < (k : ℝ) / n := div_pos hkr hnR
  have hcr' : (k : ℝ) / n < 1 := (div_lt_one hnR).2 hknR
  have hc : c ∈ Set.Ioo 1 (t^2) := by
    exact ⟨by dsimp [c]; nlinarith [mul_pos ht2 hcr],
      by dsimp [c]; nlinarith [mul_pos ht2 (sub_pos.2 hcr')]⟩
  refine ⟨spike u t, spike v t, ?_, full_poly u t hu hn, c, hc, ?_, ?_⟩
  · rw [full_poly u t hu hn, full_poly v t hv hn]
  · classical
    unfold chance
    have hfalse : (univ.powersetCard k : Finset (Finset (Fin n))).filter
        (fun s => caseCondSq (spike u t) s ∈ ({c} : Set ℝ)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro s h
      obtain ⟨hs, he⟩ := Finset.mem_filter.1 h
      have hsk := (Finset.mem_powersetCard.1 hs).2
      rw [cond_sq u t hu ht s (by omega), hu_s, Set.mem_singleton_iff] at he
      split_ifs at he <;> linarith [hc.1, hc.2]
    erw [hfalse]
    simp
  · classical
    unfold chance
    have hall : (univ.powersetCard k : Finset (Finset (Fin n))).filter
        (fun s => caseCondSq (spike v t) s ∈ ({c} : Set ℝ)) = univ.powersetCard k := by
      apply Finset.filter_true_of_mem
      intro s hs
      have hsk := (Finset.mem_powersetCard.1 hs).2
      simp [cond_sq v t hv ht s (by omega), hv_s, hsk, c]
    erw [hall]
    rw [card_powersetCard, card_univ, Fintype.card_fin, div_self]
    exact_mod_cast (Nat.choose_pos hkn.le).ne'
