import OMAStatements.S_mo_385566
import Mathlib

open Matrix in
def OMA.Rep72 {n : ℕ} (p : MvPolynomial (Fin n) ℚ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (a : MvPolynomial (Fin n) ℚ)
    (r c : ι → MvPolynomial (Fin n) ℚ) (D E : Matrix ι ι (MvPolynomial (Fin n) ℚ)),
    a.totalDegree ≤ 1 ∧ (∀ i, (r i).totalDegree ≤ 1) ∧ (∀ i, (c i).totalDegree ≤ 1) ∧
    (∀ i j, (D i j).totalDegree ≤ 1) ∧ D * E = 1 ∧ E * D = 1 ∧ D.det = 1 ∧
    p = a - r ⬝ᵥ (E *ᵥ c)

open Matrix in
theorem OMA.rep72_base {n : ℕ} (a : MvPolynomial (Fin n) ℚ) (ha : a.totalDegree ≤ 1) :
    OMA.Rep72 a :=
  ⟨Empty, inferInstance, inferInstance, a, fun _ => 0, fun _ => 0, 0, 0, ha,
    fun i => i.elim, fun i => i.elim, fun i => i.elim, Subsingleton.elim _ _,
    Subsingleton.elim _ _, by simp, by simp⟩

open Matrix in
theorem OMA.rep72_add {n : ℕ} (p q : MvPolynomial (Fin n) ℚ) (hp : OMA.Rep72 p)
    (hq : OMA.Rep72 q) : OMA.Rep72 (p + q) := by
  obtain ⟨ι, _, _, a, r, c, D, E, ha, hr, hc, hD, h1, h2, h3, rfl⟩ := hp
  obtain ⟨κ, _, _, a', r', c', D', E', ha', hr', hc', hD', h1', h2', h3', rfl⟩ := hq
  refine ⟨ι ⊕ κ, inferInstance, inferInstance, a + a', Sum.elim r r', Sum.elim c c',
    fromBlocks D 0 0 D', fromBlocks E 0 0 E', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (MvPolynomial.totalDegree_add _ _).trans (max_le ha ha')
  · rintro (i | i) <;> simp [hr, hr']
  · rintro (i | i) <;> simp [hc, hc']
  · rintro (i | i) (j | j) <;> simp [hD, hD']
  · simp [fromBlocks_multiply, h1, h1']
  · simp [fromBlocks_multiply, h2, h2']
  · rw [det_fromBlocks_zero₁₂, h3, h3', one_mul]
  · simp only [dotProduct, mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    ring

open Matrix in
theorem OMA.rep72_mulX {n : ℕ} (p : MvPolynomial (Fin n) ℚ) (k : Fin n) (hp : OMA.Rep72 p) :
    OMA.Rep72 (p * MvPolynomial.X k) := by
  obtain ⟨ι, _, _, a, r, c, D, E, ha, hr, hc, hD, h1, h2, h3, rfl⟩ := hp
  refine ⟨Unit ⊕ ι, inferInstance, inferInstance, 0, Sum.elim (fun _ => -MvPolynomial.X k) 0,
    Sum.elim (fun _ => a) c, fromBlocks 1 (of fun _ j => r j) 0 D,
    fromBlocks 1 (of fun _ j => -(r ᵥ* E) j) 0 E, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | i) <;> simp [MvPolynomial.totalDegree_X]
  · rintro (i | i) <;> simp [ha, hc]
  · rintro (i | i) (j | j) <;> simp [hD, hr]
  · rw [fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add, h1]
    rw [← fromBlocks_one]
    congr 1
    ext i j
    simp [Matrix.mul_apply, vecMul, dotProduct]
  · rw [fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add, h2]
    rw [← fromBlocks_one]
    congr 1
    ext i j
    have key : ((r ᵥ* E) ᵥ* D) j = r j := by rw [vecMul_vecMul, h2, vecMul_one]
    simp only [vecMul, dotProduct] at key
    simp [Matrix.mul_apply, Finset.sum_neg_distrib, vecMul, dotProduct, key]
  · rw [det_fromBlocks_zero₂₁, h3, det_one, one_mul]
  · simp only [dotProduct, mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add, Pi.zero_apply,
      Finset.univ_unique, Finset.sum_singleton, Matrix.one_apply_eq, one_mul, of_apply, vecMul]
    simp only [Finset.mul_sum, Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    simp only [mul_assoc, mul_comm, mul_left_comm]
    ring

open Matrix in
theorem OMA.rep72_all {n : ℕ} (p : MvPolynomial (Fin n) ℚ) : OMA.Rep72 p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact OMA.rep72_base _ (by simp)
  | add p q hp hq => exact OMA.rep72_add p q hp hq
  | mul_X p k hp => exact OMA.rep72_mulX p k hp

open Matrix in
theorem OMA.clause1_72 (n : ℕ) (p : MvPolynomial (Fin n) ℚ) :
    ∃ (m : ℕ) (L : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℚ)),
      (∀ i j, (L i j).totalDegree ≤ 1) ∧ L.det = p := by
  obtain ⟨ι, _, _, a, r, c, D, E, ha, hr, hc, hD, h1, h2, h3, rfl⟩ := OMA.rep72_all p
  let M : Matrix (Unit ⊕ ι) (Unit ⊕ ι) (MvPolynomial (Fin n) ℚ) :=
    fromBlocks (of fun _ _ => a) (of fun _ j => r j) (of fun i _ => c i) D
  let e := Fintype.equivFin (Unit ⊕ ι)
  refine ⟨Fintype.card (Unit ⊕ ι), reindex e e M, ?_, ?_⟩
  · intro i j
    simp only [reindex_apply, submatrix_apply, M]
    rcases e.symm i with i | i <;> rcases e.symm j with j | j <;> simp [ha, hr, hc, hD]
  · rw [det_reindex_self]
    let _ : Invertible D := ⟨E, h2, h1⟩
    have hE : D⁻¹ = E := Matrix.inv_eq_right_inv h1
    rw [det_fromBlocks₂₂, h3, one_mul, det_unique]
    simp [Matrix.mul_apply, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, mul_assoc, hE]
    rw [Finset.sum_comm]
open Polynomial Matrix in
theorem OMA.powA72 {R : Type*} [Ring R] (d n : ℕ) (m : ℕ) (x y : Fin (d + 1) × Fin n) :
    ((of fun (x y : Fin (d + 1) × Fin n) =>
        if x.2 = y.2 ∧ x.1.val = y.1.val + 1 then (X : R[X]) else 0) ^ m) x y =
      if x.2 = y.2 ∧ x.1.val = y.1.val + m then X ^ m else 0 := by
  induction m generalizing x y with
  | zero =>
    rw [pow_zero, one_apply]
    have : x = y ↔ (x.2 = y.2 ∧ x.1.val = y.1.val + 0) := by
      rw [Prod.ext_iff, Fin.ext_iff]; omega
    by_cases h : x = y
    · rw [if_pos h, if_pos (this.1 h), pow_zero]
    · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]
  | succ m ih =>
    rw [pow_succ, mul_apply]
    simp only [ih, of_apply]
    by_cases h : x.2 = y.2 ∧ x.1.val = y.1.val + (m + 1)
    · rw [if_pos h]
      have hl : y.1.val + 1 < d + 1 := by have := x.1.isLt; omega
      rw [Finset.sum_eq_single (⟨y.1.val + 1, hl⟩, y.2)]
      · have e : x.1.val = y.1.val + 1 + m := by omega
        simp [h.1, e, pow_succ]
      · intro z _ hz
        split_ifs with h1 h2
        · exfalso; apply hz
          rw [Prod.ext_iff, Fin.ext_iff]; exact ⟨by simp; omega, h2.1⟩
        · simp
        · simp
        · simp
      · simp
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro z _
      split_ifs with h1 h2
      · exfalso; exact h ⟨h1.1.trans h2.1, by omega⟩
      · simp
      · simp
      · simp

open Polynomial Matrix in
theorem OMA.clause2_72 (R : Type*) [Ring R] (n : ℕ) (P : Matrix (Fin n) (Fin n) R[X]) :
      ∃ (d : ℕ)
        (B : Matrix (Fin n) (Fin (d + 1) × Fin n) R[X])
        (C : Matrix (Fin (d + 1) × Fin n) (Fin n) R[X])
        (D E : Matrix (Fin (d + 1) × Fin n) (Fin (d + 1) × Fin n) R[X]),
        (∀ i j, (B i j).natDegree ≤ 1) ∧
        (∀ i j, (C i j).natDegree ≤ 1) ∧
        (∀ i j, (D i j).natDegree ≤ 1) ∧
        D * E = 1 ∧ E * D = 1 ∧ -(B * E * C) = P := by
  classical
  let d := Finset.univ.sup (fun ij : Fin n × Fin n => (P ij.1 ij.2).natDegree)
  have hd : ∀ i j, (P i j).natDegree ≤ d := fun i j =>
    Finset.le_sup (f := fun ij : Fin n × Fin n => (P ij.1 ij.2).natDegree) (Finset.mem_univ (i, j))
  let A : Matrix (Fin (d + 1) × Fin n) (Fin (d + 1) × Fin n) R[X] :=
    of fun x y => if x.2 = y.2 ∧ x.1.val = y.1.val + 1 then (X : R[X]) else 0
  have hA : A ^ (d + 1) = 0 := by
    ext x y
    rw [OMA.powA72, Matrix.zero_apply, if_neg]
    have := x.1.isLt
    omega
  refine ⟨d, of fun i x => -Polynomial.C ((P i x.2).coeff x.1.val),
    of fun x j => if x = (0, j) then 1 else 0, 1 - A, ∑ m ∈ Finset.range (d + 1), A ^ m,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x; simp
  · intro x j; simp only [of_apply]; split_ifs <;> simp
  · intro x y
    simp only [Matrix.sub_apply, Matrix.one_apply, A, of_apply]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_) <;> split_ifs <;>
      simp [natDegree_X_le]
  · rw [mul_neg_geom_sum, hA, sub_zero]
  · rw [geom_sum_mul_neg, hA, sub_zero]
  · refine Matrix.ext fun i j => ?_
    have hE : ∀ x : Fin (d + 1) × Fin n, (∑ m ∈ Finset.range (d + 1), A ^ m) x (0, j) =
        if x.2 = j then X ^ x.1.val else 0 := by
      intro x
      rw [Matrix.sum_apply]
      simp only [A, OMA.powA72, Fin.val_zero, zero_add]
      by_cases h : x.2 = j
      · simp only [h, true_and, if_true]
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_range]
        rw [if_pos x.1.isLt]
      · simp [h]
    rw [Matrix.neg_apply, Matrix.mul_apply]
    simp only [of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [hE, of_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_comm, Finset.sum_eq_single j (by intro b _ hb; simp [hb]) (by simp)]
    simp only [↓reduceIte]
    rw [Fin.sum_univ_eq_sum_range (fun k => -Polynomial.C ((P i j).coeff k) * X ^ k),
      
      neg_eq_iff_eq_neg]
    simp only [neg_mul, Finset.sum_neg_distrib, neg_neg]
    conv_rhs => rw [(P i j).as_sum_range' (d + 1) (by have := hd i j; omega)]
    simp [C_mul_X_pow_eq_monomial]

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_385566.main :=
  ⟨OMA.clause1_72, OMA.clause2_72⟩
