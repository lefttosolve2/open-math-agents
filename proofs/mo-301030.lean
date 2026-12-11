import OMAStatements.S_mo_301030
import Mathlib

-- Problem: mo-301030
-- Upstream: https://mathoverflow.net/questions/301030
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_301030
open Polynomial OMA.S_mo_301030

abbrev Idx (r s a b : ℕ) := (Fin r ⊕ Fin s) ⊕ (Fin a ⊕ Fin b)

def rowE (r s a b : ℕ) : Idx r s a b ≃ Fin (r + a + (s + b)) :=
  (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

def colE (r s a b : ℕ) : Idx r s a b ≃ Fin (r + a + (s + b)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans
    ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv)

lemma rowVal1 (r s a b : ℕ) (i : Fin r) : (rowE r s a b (.inl (.inl i))).val = i := by
  simp [rowE]

lemma rowVal2 (r s a b : ℕ) (i : Fin s) : (rowE r s a b (.inl (.inr i))).val = r + i := by
  simp [rowE]

lemma rowVal3 (r s a b : ℕ) (i : Fin a) : (rowE r s a b (.inr (.inl i))).val = r + s + i := by
  simp [rowE]

lemma rowVal4 (r s a b : ℕ) (i : Fin b) : (rowE r s a b (.inr (.inr i))).val = r + s + a + i := by
  simp [rowE, add_assoc]

lemma colVal1 (r s a b : ℕ) (i : Fin r) : (colE r s a b (.inl (.inl i))).val = i := by
  simp [colE, Equiv.sumSumSumComm]

lemma colVal2 (r s a b : ℕ) (i : Fin s) : (colE r s a b (.inl (.inr i))).val = r + a + i := by
  simp [colE, Equiv.sumSumSumComm]

lemma colVal3 (r s a b : ℕ) (i : Fin a) : (colE r s a b (.inr (.inl i))).val = r + i := by
  simp [colE, Equiv.sumSumSumComm]

lemma colVal4 (r s a b : ℕ) (i : Fin b) : (colE r s a b (.inr (.inr i))).val = r + a + s + i := by
  simp [colE, Equiv.sumSumSumComm, add_assoc]

lemma shuffleSign (r s a b : ℕ) :
    Equiv.Perm.sign ((rowE r s a b).symm.trans (colE r s a b)) = (-1) ^ (s * a) := by
  classical
  let σ := (rowE r s a b).symm.trans (colE r s a b)
  change Equiv.Perm.sign σ = _
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  trans ∏ i : Fin (r+a+(s+b)), ∏ j : Fin (r+a+(s+b)),
    if i < j ∧ ¬ σ i < σ j then (-1 : ℤˣ) else 1
  · congr 1
    funext i
    rw [← Finset.prod_ite_mem_eq (Finset.Ioi i) (fun j => if σ i < σ j then (1 : ℤˣ) else -1)]
    congr 1
    funext j
    simp only [Finset.mem_Ioi]
    split_ifs <;> simp_all
  rw [← (rowE r s a b).prod_comp]
  simp_rw [← (rowE r s a b).prod_comp (fun j => if _ < j ∧ ¬ σ _ < σ j then (-1 : ℤˣ) else 1)]
  simp only [σ, Equiv.trans_apply, Equiv.symm_apply_apply, Fintype.prod_sum_type]
  simp only [Fin.lt_def, rowVal1, rowVal2, rowVal3, rowVal4, colVal1, colVal2, colVal3, colVal4]
  simp (disch := omega) only [if_pos, if_neg, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, one_pow, one_mul, mul_one, ← pow_mul]
  rw [Nat.mul_comm]


noncomputable def ent {R : Type*} [Semiring R] (p : R[X]) (n i j : ℕ) : R :=
  if j ≤ i ∧ i ≤ j + n then p.coeff (i - j) else 0

lemma entG {R : Type*} [Semiring R] (F G : R[X]) (d e : ℕ) (i j : Fin (d+e))
    (h : j.val < d) : sylvester F G d e i j = ent G e i j := by
  let k : Fin d := ⟨j, h⟩
  have heq : j = Fin.castAdd e k := Fin.ext rfl
  rw [heq]
  simp [sylvester, ent, Set.mem_Icc]

lemma entF {R : Type*} [Semiring R] (F G : R[X]) (d e : ℕ) (i j : Fin (d+e))
    (h : d ≤ j.val) : sylvester F G d e i j = ent F d i (j.val-d) := by
  let k : Fin e := ⟨j.val-d, by omega⟩
  have heq : j = Fin.natAdd d k := Fin.ext (by simp [k]; omega)
  rw [heq]
  simp [sylvester, ent, Set.mem_Icc]

lemma coneCoeff {K : Type*} [Semiring K] (P : (K[X])[X]) (t k : ℕ) :
    (tangentCone P t).coeff k = if k ≤ t then (P.coeff k).coeff (t-k) else 0 := by
  classical
  simp [tangentCone, Finset.sum_ite_eq]

lemma tailCoeff {K : Type*} [Semiring K] (P : (K[X])[X]) (d t k : ℕ) :
    (sliceTail P d t).coeff k = if k ≤ d-t then (P.coeff (t+k)).coeff 0 else 0 := by
  classical
  simp [sliceTail, Finset.sum_ite_eq]

lemma entOrder {K : Type*} [CommRing K] (P : (K[X])[X]) (t n i j L : ℕ)
    (ht : VanishesBelowOrder P t) :
    X ^ min (t+j) L ∣ (X ^ min i L : K[X]) * ent P n i j := by
  rw [X_pow_dvd_iff]
  intro k hk
  rw [coeff_X_pow_mul']
  split_ifs with h
  · unfold ent
    split_ifs with h'
    · apply ht
      omega
    · simp
  · rfl

lemma entCone {K : Type*} [CommRing K] (P : (K[X])[X]) (t n i j L : ℕ)
    (ht : t ≤ n) (hi : i < L) (hj : t+j < L) :
    ((X ^ min i L : K[X]) * ent P n i j).coeff (min (t+j) L) =
      ent (tangentCone P t) t i j := by
  rw [min_eq_left hi.le, min_eq_left hj.le, coeff_X_pow_mul']
  unfold ent
  rw [coneCoeff]
  split_ifs <;> first | rfl | exact coeff_zero _ | omega | skip
  rw [show t+j-i = t-(i-j) by omega]

lemma entLowerLeft {K : Type*} [CommRing K] (P : (K[X])[X]) (t n i j L : ℕ)
    (hi : L ≤ i) (hj : t+j < L) :
    ((X ^ min i L : K[X]) * ent P n i j).coeff (min (t+j) L) = 0 := by
  rw [min_eq_right hi, min_eq_left hj.le, coeff_X_pow_mul']
  simp [show ¬ L ≤ t+j by omega]

lemma entTail {K : Type*} [CommRing K] (P : (K[X])[X]) (t m c k j : ℕ)
    (ht : VanishesBelowOrder P t) :
    ((X ^ min (t+c+k) (t+c) : K[X]) * ent P (t+m) (t+c+k) (c+j)).coeff
      (min (t+(c+j)) (t+c)) = ent (sliceTail P (t+m) t) m k j := by
  rw [min_eq_right (by omega), min_eq_right (by omega), coeff_X_pow_mul']
  unfold ent
  rw [tailCoeff]
  simp only [Nat.sub_self]
  split_ifs <;> first | rfl | exact coeff_zero _ | omega | skip
  · rw [show t+c+k-(c+j) = t+(k-j) by omega]
  · apply ht
    omega


def rwgt (r s a b : ℕ) (i : Idx r s a b) : ℕ :=
  min ((rowE r s a b i).val) (r+s)

def cwgt (r s a b : ℕ) : Idx r s a b → ℕ
  | .inl (.inl j) => min (s+(j:ℕ)) (r+s)
  | .inl (.inr j) => min (r+(j:ℕ)) (r+s)
  | .inr (.inl j) => min (s+(r+(j:ℕ))) (r+s)
  | .inr (.inr j) => min (r+(s+(j:ℕ))) (r+s)

noncomputable def mat {K : Type*} [CommRing K] (F G : (K[X])[X]) (r s a b : ℕ) :
    Matrix (Idx r s a b) (Idx r s a b) K[X] :=
  fun i j => match j with
    | .inl (.inl k) => ent G (s+b) (rowE r s a b i) k
    | .inl (.inr k) => ent F (r+a) (rowE r s a b i) k
    | .inr (.inl k) => ent G (s+b) (rowE r s a b i) (r+(k:ℕ))
    | .inr (.inr k) => ent F (r+a) (rowE r s a b i) (s+(k:ℕ))

lemma mat_eq {K : Type*} [CommRing K] (F G : (K[X])[X]) (r s a b : ℕ) :
    mat F G r s a b = (sylvester F G (r+a) (s+b)).submatrix
      (rowE r s a b) (colE r s a b) := by
  ext i j
  rcases j with (j|j)|(j|j)
  · simp only [mat, Matrix.submatrix_apply]
    rw [entG _ _ _ _ _ _ (by rw [colVal1]; omega), colVal1]
  · simp only [mat, Matrix.submatrix_apply]
    rw [entF _ _ _ _ _ _ (by rw [colVal2]; omega), colVal2]
    rw [show r+a+(j:ℕ)-(r+a) = (j:ℕ) by omega]
  · simp only [mat, Matrix.submatrix_apply]
    rw [entG _ _ _ _ _ _ (by rw [colVal3]; omega), colVal3]
  · simp only [mat, Matrix.submatrix_apply]
    rw [entF _ _ _ _ _ _ (by rw [colVal4]; omega), colVal4]
    rw [show r+a+s+(j:ℕ)-(r+a) = s+(j:ℕ) by omega]

lemma mat_det {K : Type*} [CommRing K] (F G : (K[X])[X]) (r s a b : ℕ) :
    (mat F G r s a b).det = (-1 : K[X])^(s*a) * resultant F G (r+a) (s+b) := by
  rw [mat_eq]
  let σ := (rowE r s a b).symm.trans (colE r s a b)
  have H : (sylvester F G (r+a) (s+b)).submatrix (rowE r s a b) (colE r s a b) =
      ((sylvester F G (r+a) (s+b)).submatrix id σ).submatrix (rowE r s a b) (rowE r s a b) := by
    ext i j
    simp [σ]
  rw [H, Matrix.det_submatrix_equiv_self, Matrix.det_permute']
  change (↑↑(Equiv.Perm.sign ((rowE r s a b).symm.trans (colE r s a b))) : K[X]) * _ = _
  rw [shuffleSign]
  simp [resultant]

lemma weight_sum (r s a b : ℕ) :
    (∑ i, cwgt r s a b i) = (∑ i, rwgt r s a b i) + r*s := by
  classical
  simp only [Fintype.sum_sum_type, rwgt, cwgt, rowVal1, rowVal2, rowVal3, rowVal4]
  simp (disch := omega) only [min_eq_left, min_eq_right]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

lemma mat_div {K : Type*} [CommRing K] (F G : (K[X])[X]) (r s a b : ℕ)
    (hF : VanishesBelowOrder F r) (hG : VanishesBelowOrder G s) (i j : Idx r s a b) :
    X ^ cwgt r s a b j ∣ X ^ rwgt r s a b i * mat F G r s a b i j := by
  rcases j with (j|j)|(j|j) <;> simp only [cwgt, rwgt, mat]
  all_goals apply entOrder; assumption

lemma mat_scaled {K : Type*} [CommRing K] (F G : (K[X])[X]) (r s a b : ℕ)
    (B : Matrix (Idx r s a b) (Idx r s a b) K[X])
    (hB : ∀ i j, X ^ rwgt r s a b i * mat F G r s a b i j =
      X ^ cwgt r s a b j * B i j) :
    (mat F G r s a b).det = X^(r*s) * B.det := by
  classical
  have heq : (Matrix.of fun i j => (X : K[X]) ^ rwgt r s a b i * mat F G r s a b i j) =
      (Matrix.of fun i j => (X : K[X]) ^ cwgt r s a b j * B i j) := by
    apply Matrix.ext
    exact hB
  have hd := congrArg Matrix.det heq
  rw [Matrix.det_mul_column, Matrix.det_mul_row, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum, weight_sum, pow_add, mul_assoc] at hd
  ext n
  have h := congrArg (fun p : K[X] => p.coeff (n + ∑ i, rwgt r s a b i)) hd
  simpa only [coeff_X_pow_mul] using h


lemma rowLow (r s a b : ℕ) (i : Fin r ⊕ Fin s) :
    (rowE r s a b (.inl i)).val = (finSumFinEquiv i).val := by
  rcases i with i|i <;> simp [rowVal1, rowVal2]

lemma rowHigh (r s a b : ℕ) (i : Fin a ⊕ Fin b) :
    (rowE r s a b (.inr i)).val = r+s+(finSumFinEquiv i).val := by
  rcases i with i|i <;> simp [rowVal3, rowVal4, add_assoc]

lemma eval_mat_scaled {K : Type*} [CommRing K] (F G : (K[X])[X]) (r s a b : ℕ)
    (hF : VanishesBelowOrder F r) (hG : VanishesBelowOrder G s)
    (B : Matrix (Idx r s a b) (Idx r s a b) K[X])
    (hB : ∀ i j, X ^ rwgt r s a b i * mat F G r s a b i j =
      X ^ cwgt r s a b j * B i j) :
    B.det.eval 0 = resultant (tangentCone F r) (tangentCone G s) r s *
      resultant (sliceTail F (r+a) r) (sliceTail G (s+b) s) a b := by
  classical
  let A := (sylvester (tangentCone F r) (tangentCone G s) r s).submatrix
    finSumFinEquiv finSumFinEquiv
  let D := (sylvester (sliceTail F (r+a) r) (sliceTail G (s+b) s) a b).submatrix
    finSumFinEquiv finSumFinEquiv
  let E : Matrix (Idx r s a b) (Idx r s a b) K := (evalRingHom 0).mapMatrix B
  let H : Matrix (Fin r ⊕ Fin s) (Fin a ⊕ Fin b) K := fun i j => E (.inl i) (.inr j)
  have hcoeff (i j : Idx r s a b) : E i j =
      (X ^ rwgt r s a b i * mat F G r s a b i j).coeff (cwgt r s a b j) := by
    rw [hB]
    change (B i j).eval 0 = _
    rw [← coeff_zero_eq_eval_zero, coeff_X_pow_mul']
    simp
  have hblock : E = Matrix.fromBlocks A H 0 D := by
    apply Matrix.ext
    intro i j
    rcases i with i|i <;> rcases j with j|j
    · rw [hcoeff]
      rcases j with j|j
      · simp only [rwgt, rowLow, cwgt, mat, Matrix.fromBlocks_apply₁₁, A,
          Matrix.submatrix_apply, finSumFinEquiv_apply_left]
        rw [entCone _ _ _ _ _ _ (by omega) (Fin.isLt _) (by omega)]
        rw [entG _ _ _ _ _ _ (by simp)]
        simp
      · simp only [rwgt, rowLow, cwgt, mat, Matrix.fromBlocks_apply₁₁, A,
          Matrix.submatrix_apply, finSumFinEquiv_apply_right]
        rw [entCone _ _ _ _ _ _ (by omega) (Fin.isLt _) (by omega)]
        rw [entF _ _ _ _ _ _ (by simp)]
        simp
    · rfl
    · rw [hcoeff]
      rcases j with j|j
      · simp only [rwgt, rowHigh, cwgt, mat, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        exact entLowerLeft _ _ _ _ _ _ (by omega) (by omega)
      · simp only [rwgt, rowHigh, cwgt, mat, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        exact entLowerLeft _ _ _ _ _ _ (by omega) (by omega)
    · rw [hcoeff]
      rcases j with j|j
      · simp only [rwgt, rowHigh, cwgt, mat, Matrix.fromBlocks_apply₂₂, D,
          Matrix.submatrix_apply, finSumFinEquiv_apply_left]
        rw [show r+s = s+r by omega]
        rw [entTail _ _ _ _ _ _ hG, entG _ _ _ _ _ _ (by simp)]
        simp
      · simp only [rwgt, rowHigh, cwgt, mat, Matrix.fromBlocks_apply₂₂, D,
          Matrix.submatrix_apply, finSumFinEquiv_apply_right]
        rw [entTail _ _ _ _ _ _ hF, entF _ _ _ _ _ _ (by simp)]
        simp
  change (evalRingHom 0) B.det = _
  rw [RingHom.map_det]
  change E.det = _
  rw [hblock, Matrix.det_fromBlocks_zero₂₁]
  simp [A, D, resultant]


lemma factor_add {K : Type*} [CommRing K] (F G : (K[X])[X]) (r s a b : ℕ)
    (hF : VanishesBelowOrder F r) (hG : VanishesBelowOrder G s) :
    ∃ Q : K[X], resultant F G (r+a) (s+b) = X^(r*s) * Q ∧
      Q.eval 0 = (-1 : K)^(s*a) *
        resultant (tangentCone F r) (tangentCone G s) r s *
        resultant (sliceTail F (r+a) r) (sliceTail G (s+b) s) a b := by
  classical
  choose B hB using mat_div F G r s a b hF hG
  refine ⟨(-1 : K[X])^(s*a) * Matrix.det B, ?_, ?_⟩
  · have h := (mat_det F G r s a b).symm.trans (mat_scaled F G r s a b B hB)
    have hs : (-1 : K[X])^(s*a) * (-1 : K[X])^(s*a) = 1 := by
      rw [← mul_pow]
      simp
    calc
      resultant F G (r+a) (s+b) = (-1 : K[X])^(s*a) *
          ((-1 : K[X])^(s*a) * resultant F G (r+a) (s+b)) := by rw [← mul_assoc, hs, one_mul]
      _ = X^(r*s) * ((-1 : K[X])^(s*a) * Matrix.det B) := by rw [h]; ring
  · rw [eval_mul, eval_pow, eval_mat_scaled F G r s a b hF hG B hB]
    simp [mul_assoc]

lemma factor {K : Type*} [CommRing K] (F G : (K[X])[X]) (d e r s : ℕ)
    (hr : r ≤ d) (hs : s ≤ e) (hF : VanishesBelowOrder F r) (hG : VanishesBelowOrder G s) :
    ∃ Q : K[X], resultant F G d e = X^(r*s) * Q ∧
      Q.eval 0 = (-1 : K)^(s*(d-r)) *
        resultant (tangentCone F r) (tangentCone G s) r s *
        resultant (sliceTail F d r) (sliceTail G e s) (d-r) (e-s) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hs
  simpa using factor_add F G r s a b hF hG

lemma outerNd {K : Type*} [CommRing K] (F : (K[X])[X]) (d : ℕ)
    (h : F.natDegree ≤ d) (hc : (F.coeff d).coeff 0 ≠ 0) : F.natDegree = d := by
  apply natDegree_eq_of_le_of_coeff_ne_zero h
  intro hz
  exact hc (by simp [hz])

lemma coneNd {K : Type*} [CommRing K] (F : (K[X])[X]) (r : ℕ)
    (hc : (F.coeff r).coeff 0 ≠ 0) : (tangentCone F r).natDegree = r := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    simp [coneCoeff, not_le.mpr hn]
  · simpa [coneCoeff] using hc

lemma tailNd {K : Type*} [CommRing K] (F : (K[X])[X]) (d r : ℕ)
    (hr : r ≤ d) (hc : (F.coeff d).coeff 0 ≠ 0) : (sliceTail F d r).natDegree = d-r := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    simp [tailCoeff, not_le.mpr hn]
  · simpa [tailCoeff, Nat.add_sub_of_le hr] using hc

lemma coneNZ {K : Type*} [CommRing K] (F : (K[X])[X]) (r : ℕ)
    (hc : (F.coeff r).coeff 0 ≠ 0) : tangentCone F r ≠ 0 := by
  intro hz
  apply hc
  have h := congrArg (fun p : K[X] => p.coeff r) hz
  simpa [coneCoeff] using h

lemma criterion {K : Type*} [Field K] (F G : (K[X])[X]) (d e r s : ℕ)
    (hr : r ≤ d) (hs : s ≤ e) (hd : F.natDegree ≤ d) (he : G.natDegree ≤ e)
    (hF : VanishesBelowOrder F r) (hG : VanishesBelowOrder G s)
    (hFd : (F.coeff d).coeff 0 ≠ 0) (hGe : (G.coeff e).coeff 0 ≠ 0)
    (hFr : (F.coeff r).coeff 0 ≠ 0) (hGs : (G.coeff s).coeff 0 ≠ 0)
    (hc : IsCoprime (sliceTail F d r) (sliceTail G e s)) :
    (¬ (X^(r*s+1) ∣ resultant F G)) ↔ IsCoprime (tangentCone F r) (tangentCone G s) := by
  obtain ⟨Q, hQ, hQ0⟩ := factor F G d e r s hr hs hF hG
  rw [outerNd F d hd hFd, outerNd G e he hGe, hQ, pow_succ,
    mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero), X_dvd_iff]
  rw [coeff_zero_eq_eval_zero, hQ0]
  have hTail : resultant (sliceTail F d r) (sliceTail G e s) (d-r) (e-s) ≠ 0 := by
    rw [← tailNd F d r hr hFd, ← tailNd G e s hs hGe]
    exact resultant_ne_zero _ _ hc
  have hCone : resultant (tangentCone F r) (tangentCone G s) r s ≠ 0 ↔
      IsCoprime (tangentCone F r) (tangentCone G s) := by
    have hh : resultant (tangentCone F r) (tangentCone G s) r s =
        resultant (tangentCone F r) (tangentCone G s) := by
      rw [coneNd F r hFr, coneNd G s hGs]
    rw [hh, ne_eq, resultant_eq_zero_iff]
    simp [coneNZ F r hFr]
  simpa [mul_eq_zero, hTail] using hCone

end OMA.Aux_mo_301030

open OMA.Aux_mo_301030 OMA.S_mo_301030 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_301030.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ F G d e r s hr hs hd he hF hG
    exact factor F G d e r s hr hs hF hG
  · intro K _ F G d e r s hr hs hd he hF hG
    obtain ⟨Q, hQ, _⟩ := factor F G d e r s hr hs hF hG
    exact ⟨Q, hQ⟩
  · intro K _ F G d e r s hr hs hd he hF hG hFd hGe hFr hGs hc
    exact criterion F G d e r s hr hs hd he hF hG hFd hGe hFr hGs hc
  · intro K _ _ F G d e r s hr hs hd he hF hG hFd hGe hFr hGs hc
    rw [criterion F G d e r s hr hs hd he hF hG hFd hGe hFr hGs hc]
    simpa [aeval_def] using
      (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K (tangentCone F r) (tangentCone G s))
  · intro K _ F G d e r s hr0 hr hs0 hs hd he hF hG hFd hGe hFr hGs hc
    have hcrit := criterion F G d e r s hr hs hd he hF hG hFd hGe hFr hGs hc
    have hdiv : X^(r*s) ∣ resultant F G := by
      obtain ⟨Q, hQ, _⟩ := factor F G d e r s hr hs hF hG
      rw [outerNd F d hd hFd, outerNd G e he hGe]
      exact ⟨Q, hQ⟩
    constructor
    · rintro ⟨_, hn⟩
      have hlt : r*s < 2 := by
        by_contra! hh
        exact hn ((pow_dvd_pow X hh).trans hdiv)
      have hrr : r ≤ r*s := Nat.le_mul_of_pos_right _ (by omega)
      have hss : s ≤ r*s := Nat.le_mul_of_pos_left _ (by omega)
      have hr1 : r = 1 := by omega
      have hs1 : s = 1 := by omega
      subst r
      subst s
      exact ⟨rfl, rfl, hcrit.mp (by simpa using hn)⟩
    · rintro ⟨rfl, rfl, hh⟩
      exact ⟨by simpa using hdiv, by simpa using hcrit.mpr hh⟩
