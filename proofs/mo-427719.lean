import OMAStatements.S_mo_427719

/-!
# Proof for MathOverflow 427719

We verify all five clauses for `P n = ∑ j ∈ range n, C (entry a j n) * binomialPolynomial j`:
1. The defining formula holds definitionally.
2. `P 1 = 1` from `entry a 0 1 = 1` and `binomialPolynomial 0 = 1`.
3. For `n > 1`, `entry a 0 n = 0` and `(binomialPolynomial (j + 1)).eval 0 = 0`, so `(P n).eval 0 = 0`.
4. Since `deg (binomialPolynomial j) ≤ j`, `(P n).natDegree ≤ n - 1`.
5. Since `binomialPolynomial (j + 1)` satisfies the Pascal finite-difference identity
   `Δ binomialPolynomial (j + 1) = binomialPolynomial j`, `Δ binomialPolynomial 0 = 0`, and
   `entry a j k = 0` for `k ≤ j`, exchanging finite sums gives the recurrence for `(P n).eval (x + 1)`.
-/

open Finset Polynomial

namespace OMA.Proof_mo_427719

/-- Evaluation of `(descPochhammer ℤ j).map (Int.castRingHom ℂ)` at `0` vanishes for `j ≥ 1`. -/
private lemma descPochhammer_map_eval_zero (j : ℕ) :
    ((descPochhammer ℤ (j + 1)).map (Int.castRingHom ℂ)).eval 0 = 0 := by
  induction j with
  | zero =>
    simp [descPochhammer_one]
  | succ j ih =>
    rw [descPochhammer_succ_right, Polynomial.map_mul, Polynomial.eval_mul, ih, zero_mul]

/-- Degree bound `(descPochhammer ℤ j).natDegree ≤ j`. -/
private lemma descPochhammer_natDegree_le (j : ℕ) : (descPochhammer ℤ j).natDegree ≤ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [descPochhammer_succ_right]
    refine le_trans (Polynomial.natDegree_mul_le) ?_
    have hdeg1 : (X - (j : ℤ[X])).natDegree ≤ 1 := by
      simpa using Polynomial.natDegree_X_sub_C_le (j : ℤ)
    omega

/-- Degree bound `(binomialPolynomial j).natDegree ≤ j`. -/
private lemma binomialPolynomial_natDegree_le (j : ℕ) :
    (OMA.S_mo_427719.binomialPolynomial j).natDegree ≤ j := by
  dsimp [OMA.S_mo_427719.binomialPolynomial]
  refine le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_C, zero_add]
  exact le_trans Polynomial.natDegree_map_le (descPochhammer_natDegree_le j)

/-- Shift identity for mapped descending Pochhammer polynomials:
`eval (x + 1) (descPochhammer_{j+1}) = (x + 1) * eval x (descPochhammer_j)`. -/
private lemma descPochhammer_map_eval_add_one (j : ℕ) (x : ℂ) :
    ((descPochhammer ℤ (j + 1)).map (Int.castRingHom ℂ)).eval (x + 1) =
      (x + 1) * ((descPochhammer ℤ j).map (Int.castRingHom ℂ)).eval x := by
  induction j with
  | zero =>
    simp [descPochhammer_one]
  | succ j ih =>
    rw [descPochhammer_succ_right, Polynomial.map_mul, Polynomial.eval_mul, ih]
    have heval : ((X - ((j + 1 : ℕ) : ℤ[X])).map (Int.castRingHom ℂ)).eval (x + 1) =
        x - (j : ℂ) := by
      simp
    have heval2 : ((X - (j : ℤ[X])).map (Int.castRingHom ℂ)).eval x = x - (j : ℂ) := by
      simp
    rw [heval, mul_assoc, ← heval2, ← Polynomial.eval_mul, ← Polynomial.map_mul,
      ← descPochhammer_succ_right]

/-- Pascal finite-difference identity for `binomialPolynomial`. -/
private lemma binomialPolynomial_eval_add_one (j : ℕ) (x : ℂ) :
    (OMA.S_mo_427719.binomialPolynomial (j + 1)).eval (x + 1) -
      (OMA.S_mo_427719.binomialPolynomial (j + 1)).eval x =
      (OMA.S_mo_427719.binomialPolynomial j).eval x := by
  dsimp [OMA.S_mo_427719.binomialPolynomial]
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  have h1 := descPochhammer_map_eval_add_one j x
  have h2 : ((descPochhammer ℤ (j + 1)).map (Int.castRingHom ℂ)).eval x =
      ((descPochhammer ℤ j).map (Int.castRingHom ℂ)).eval x * (x - (j : ℂ)) := by
    rw [descPochhammer_succ_right, Polynomial.map_mul, Polynomial.eval_mul]
    simp
  rw [h1, h2]
  have hne : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hfac : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hfac_succ : (((j + 1).factorial : ℕ) : ℂ) = ((j + 1 : ℕ) : ℂ) * (j.factorial : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  rw [hfac_succ]
  field_simp
  push_cast
  ring

/-- `entry a j k = 0` whenever `k ≤ j`. -/
private lemma entry_eq_zero_of_le (a : ℕ → ℂ) (j k : ℕ) (hkj : k ≤ j) :
    OMA.S_mo_427719.entry a j k = 0 := by
  induction j generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp [OMA.S_mo_427719.entry]
  | succ j ih =>
    dsimp [OMA.S_mo_427719.entry]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmj : m ≤ j := by
      have := Finset.mem_range.mp hm
      omega
    rw [ih m hmj, mul_zero]

end OMA.Proof_mo_427719

/-- Proof of `OMA.S_mo_427719.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_427719.main := by
  intro a _
  let P : ℕ → Polynomial ℂ := fun n =>
    ∑ j ∈ range n, C (OMA.S_mo_427719.entry a j n) * OMA.S_mo_427719.binomialPolynomial j
  refine ⟨P, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · simp [P, OMA.S_mo_427719.entry, OMA.S_mo_427719.binomialPolynomial]
  · intro n hn
    dsimp [P]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    rcases j with _ | j
    · have h0 : OMA.S_mo_427719.entry a 0 n = 0 := by
        dsimp [OMA.S_mo_427719.entry]
        simp [show n ≠ 1 by omega]
      rw [h0, zero_mul]
    · dsimp [OMA.S_mo_427719.binomialPolynomial]
      rw [Polynomial.eval_mul, OMA.Proof_mo_427719.descPochhammer_map_eval_zero, mul_zero, mul_zero]
  · intro n
    dsimp [P]
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    refine Finset.sup_le fun j hj => ?_
    have hj_lt : j < n := Finset.mem_range.mp hj
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact le_trans (OMA.Proof_mo_427719.binomialPolynomial_natDegree_le j) (by omega)
  · intro n hn x
    have hdiff : (P n).eval (x + 1) - (P n).eval x =
        ∑ k ∈ range n, OMA.S_mo_427719.bell a n k * (P k).eval x := by
      have hL : (P n).eval (x + 1) - (P n).eval x =
          ∑ j ∈ range (n - 1),
            OMA.S_mo_427719.entry a (j + 1) n * (OMA.S_mo_427719.binomialPolynomial j).eval x := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_C, ← Finset.sum_sub_distrib]
        rcases m with _ | m
        · simp [OMA.S_mo_427719.binomialPolynomial]
        · rw [Finset.sum_range_succ']
          have h0 :
              OMA.S_mo_427719.entry a 0 (m + 1 + 1) *
                  (OMA.S_mo_427719.binomialPolynomial 0).eval (x + 1) -
                OMA.S_mo_427719.entry a 0 (m + 1 + 1) *
                  (OMA.S_mo_427719.binomialPolynomial 0).eval x = 0 := by
            simp [OMA.S_mo_427719.binomialPolynomial]
          rw [h0, add_zero]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_sub, OMA.Proof_mo_427719.binomialPolynomial_eval_add_one]
      have hR : ∑ k ∈ range n, OMA.S_mo_427719.bell a n k * (P k).eval x =
          ∑ k ∈ range n, ∑ j ∈ range (n - 1),
            OMA.S_mo_427719.bell a n k * OMA.S_mo_427719.entry a j k *
              (OMA.S_mo_427719.binomialPolynomial j).eval x := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k < n := Finset.mem_range.mp hk
        dsimp [P]
        rw [Polynomial.eval_finsetSum, Finset.mul_sum]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, ← mul_assoc]
        have hsub : range k ⊆ range (n - 1) := by
          intro j hj
          exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
        rw [Finset.sum_subset hsub]
        intro j _ hjk
        have hkj : k ≤ j := by
          rw [Finset.mem_range] at hjk
          omega
        rw [OMA.Proof_mo_427719.entry_eq_zero_of_le a j k hkj, mul_zero, zero_mul]
      rw [hL, hR, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [OMA.S_mo_427719.entry]
      rw [Finset.sum_mul]
    exact eq_add_of_sub_eq' (by rw [sub_eq_add_neg]; exact hdiff)
