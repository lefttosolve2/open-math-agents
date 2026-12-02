import OMAStatements.S_mo_435791
import Mathlib

open scoped Matrix

namespace OMA.S_mo_435791

private lemma entryConj_apply_435 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    entryConj n M i j = starRingEnd ℂ (M i j) := rfl

private lemma rowCandidate_eq_mul_435 {n : ℕ} (z : Matrix (Fin n) (Fin n) ℂ)
    (hz : z * entryConj n z = 1) (s : Finset (Fin n)) :
    entryConj n (rowCandidate z s) = rowCandidate z s * z := by
  have hz' : entryConj n z * z = 1 := mul_eq_one_comm.mp hz
  ext i j
  by_cases hi : i ∈ s
  · have h1 : (1 + entryConj n z) * z = 1 + z := by
      rw [add_mul, one_mul, hz', add_comm]
    have hrow : ∀ k, rowCandidate z s i k = (1 + entryConj n z) i k := by
      intro k; simp [rowCandidate, hi]
    calc
      entryConj n (rowCandidate z s) i j
          = starRingEnd ℂ ((1 + entryConj n z) i j) := by simp [entryConj_apply_435, rowCandidate, hi]
      _ = (1 + z) i j := by
          simp only [Matrix.add_apply, Matrix.one_apply, entryConj_apply_435, map_add,
            RingHomCompTriple.comp_apply, RingHom.id_apply]
          split_ifs <;> simp
      _ = ((1 + entryConj n z) * z) i j := by rw [h1]
      _ = (rowCandidate z s * z) i j := by
          simp only [Matrix.mul_apply, hrow]
  · have h2 : (Complex.I • (1 - entryConj n z)) * z = (-Complex.I) • (1 - z) := by
      rw [Matrix.smul_mul, sub_mul, one_mul, hz']
      ext a b
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    have hrow : ∀ k, rowCandidate z s i k = (Complex.I • (1 - entryConj n z)) i k := by
      intro k; simp [rowCandidate, hi]
    calc
      entryConj n (rowCandidate z s) i j
          = starRingEnd ℂ (Complex.I * (1 - entryConj n z) i j) := by
              simp [entryConj_apply_435, rowCandidate, hi]
      _ = ((-Complex.I) • (1 - z)) i j := by
          simp only [map_mul, Complex.conj_I, Matrix.smul_apply, Matrix.sub_apply,
            Matrix.one_apply, entryConj_apply_435, map_sub, smul_eq_mul]
          split_ifs <;> simp
      _ = ((Complex.I • (1 - entryConj n z)) * z) i j := by rw [h2]
      _ = (rowCandidate z s * z) i j := by
          simp only [Matrix.mul_apply, hrow]

private lemma det_add_rows_sum_435 {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (A + B).det =
      ∑ s : Finset (Fin n), (Matrix.of fun i j => if i ∈ s then A i j else B i j).det := by
  simp only [Matrix.det_apply', Matrix.add_apply, Matrix.of_apply]
  trans ∑ σ : Equiv.Perm (Fin n), ∑ s : Finset (Fin n),
      (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin n, (if σ i ∈ s then A (σ i) i else B (σ i) i)
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Fintype.prod_add]
    refine Fintype.sum_equiv (Equiv.finsetCongr σ) _ _ fun t => ?_
    rw [Finset.prod_ite]
    have h1 : Finset.univ.filter (fun i => σ i ∈ Equiv.finsetCongr σ t) = t := by
      ext i; simp [Equiv.finsetCongr]
    have h2 : Finset.univ.filter (fun i => σ i ∉ Equiv.finsetCongr σ t) = tᶜ := by
      ext i; simp [Equiv.finsetCongr]
    rw [h1, h2]
  · rw [Finset.sum_comm]

private lemma det_scale_rows_435 {n : ℕ} (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (s : Finset (Fin n)) :
    (Matrix.of fun i j => if i ∈ s then M i j else c * M i j).det =
      c ^ (sᶜ.card) * M.det := by
  simp only [Matrix.det_apply', Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h1 : ∀ i : Fin n, (if σ i ∈ s then M (σ i) i else c * M (σ i) i) =
      (if σ i ∈ s then (1 : ℂ) else c) * M (σ i) i := by
    intro i; split_ifs <;> simp
  have h2 : (∏ i : Fin n, (if σ i ∈ s then (1 : ℂ) else c)) = c ^ sᶜ.card := by
    rw [Equiv.prod_comp σ (fun j => if j ∈ s then (1 : ℂ) else c)]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    have hfilt : Finset.univ.filter (fun j => j ∉ s) = sᶜ := by ext j; simp
    rw [hfilt]
  simp_rw [h1, Finset.prod_mul_distrib, h2]
  ring

private theorem w_main_435 :
    (∀ (n : ℕ) (z : Matrix (Fin n) (Fin n) ℂ), z * entryConj n z = 1 →
      ∃ s : Finset (Fin n), (rowCandidate z s).det ≠ 0 ∧
        entryConj n (rowCandidate z s) = rowCandidate z s * z) ∧
    rowCandidate (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) {0} =
      !![1, 1; -Complex.I, Complex.I] := by
  constructor
  · intro n z hz
    by_contra hall
    push Not at hall
    set A : Matrix (Fin n) (Fin n) ℂ := 1 + entryConj n z
    set B : Matrix (Fin n) (Fin n) ℂ := (-Complex.I) • (Complex.I • (1 - entryConj n z))
    have hAB : A + B = (2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      simp only [A, B, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
        smul_eq_mul]
      have hI : (-Complex.I) * Complex.I = 1 := by simp
      calc
        (if i = j then (1 : ℂ) else 0) + entryConj n z i j +
            -Complex.I * (Complex.I * ((if i = j then 1 else 0) - entryConj n z i j))
            = (if i = j then 1 else 0) + entryConj n z i j +
              ((-Complex.I) * Complex.I) * ((if i = j then 1 else 0) - entryConj n z i j) := by ring
        _ = 2 * (if i = j then 1 else 0) := by rw [hI]; ring
    have hdet_lhs : (A + B).det = (2 : ℂ) ^ n := by
      rw [hAB, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    have hdet_rhs : (A + B).det = 0 := by
      rw [det_add_rows_sum_435 A B]
      refine Finset.sum_eq_zero fun s _ => ?_
      have hM : (Matrix.of fun i j => if i ∈ s then A i j else B i j) =
          (Matrix.of fun i j => if i ∈ s then rowCandidate z s i j else (-Complex.I) * rowCandidate z s i j) := by
        ext i j
        by_cases hi : i ∈ s <;> simp [A, B, rowCandidate, hi]
      rw [hM, det_scale_rows_435]
      have h0 : (rowCandidate z s).det = 0 := by
        by_contra hne
        exact hall s hne (rowCandidate_eq_mul_435 z hz s)
      rw [h0, mul_zero]
    rw [hdet_lhs] at hdet_rhs
    exact pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0) hdet_rhs
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [rowCandidate, entryConj]

end OMA.S_mo_435791

theorem OMA.solution : type_of% @OMA.S_mo_435791.main := OMA.S_mo_435791.w_main_435
