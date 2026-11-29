import OMAStatements.S_mo_330082
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Proof of mo-330082

We exhibit explicit unitriangular matrices `L`, `P`, `C`, `T` on `Fin (n + 1)` over `ℚ`
relating the involution Hankel matrix `H n` and the Vandermonde matrix `V n` to the
factorial diagonal matrix `D n`:
- `L i k = (i.choose k) * I (i - k)` and `C = L.transpose`;
- `P i k = i.choose k` and `T j k` is the `j`-th coefficient of the falling-factorial
  polynomial `∏ r < k, (X - (r + 1))`.

The factorization `H n = L * D n * C` follows from the involution addition identity proved
by strong induction on `a`, and `V n * T = P * D n` follows from evaluating the monic
polynomials at `i + 1`. Unitriangularity forces determinant `1` for `L`, `P`, `C`, `T`,
yielding `(H n).det = (D n).det = (V n).det`.
-/

namespace OMA.S_mo_330082

open Matrix Polynomial Finset

private lemma I_succ (m : ℕ) : I (m + 1) = I m + m * I (m - 1) := by
  cases m with
  | zero => simp [I]
  | succ k => simp [I]

private lemma I_add_succ_left (a b : ℕ) :
    I (a + 1 + b) = I (a + b) + a * I (a - 1 + b) + b * I (a + (b - 1)) := by
  have h1 : a + 1 + b = (a + b) + 1 := by omega
  rw [h1, I_succ (a + b), add_mul, add_assoc]
  congr 1
  congr 1
  · cases a with
    | zero => simp
    | succ a' =>
      have : a' + 1 + b - 1 = a' + b := by omega
      simp [this]
  · cases b with
    | zero => simp
    | succ b' =>
      have : a + (b' + 1) - 1 = a + b' := by omega
      simp [this]

private lemma choose_mul_sub (a k : ℕ) (hk : k ≤ a) :
    a.choose k * (a - k) = a * (a - 1).choose k := by
  cases a with
  | zero => simp
  | succ a' =>
    simp only [Nat.add_sub_cancel]
    by_cases hka : k ≤ a'
    · have hpos : 0 < k.factorial * (a' - k).factorial :=
        Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (a' - k))
      apply Nat.eq_of_mul_eq_mul_right hpos
      have hsub : a' + 1 - k = (a' - k) + 1 := by omega
      have h1 : (a' + 1).choose k * k.factorial * (a' + 1 - k).factorial = (a' + 1).factorial :=
        Nat.choose_mul_factorial_mul_factorial hk
      have h2 : a'.choose k * k.factorial * (a' - k).factorial = a'.factorial :=
        Nat.choose_mul_factorial_mul_factorial hka
      calc (a' + 1).choose k * (a' + 1 - k) * (k.factorial * (a' - k).factorial)
          = (a' + 1).choose k * k.factorial * ((a' - k + 1) * (a' - k).factorial) := by
            rw [hsub]; ring
        _ = (a' + 1).choose k * k.factorial * (a' + 1 - k).factorial := by
            rw [← Nat.factorial_succ, ← hsub]
        _ = (a' + 1).factorial := h1
        _ = (a' + 1) * a'.factorial := Nat.factorial_succ a'
        _ = (a' + 1) * (a'.choose k * k.factorial * (a' - k).factorial) := by rw [← h2]
        _ = (a' + 1) * a'.choose k * (k.factorial * (a' - k).factorial) := by ring
    · have hkeq : k = a' + 1 := by omega
      subst hkeq
      simp

private lemma choose_succ_mul_succ (b k : ℕ) :
    b.choose (k + 1) * (k + 1) = b * (b - 1).choose k := by
  cases b with
  | zero => simp
  | succ b' =>
    simp only [Nat.add_sub_cancel]
    by_cases hkb : k ≤ b'
    · have hpos : 0 < k.factorial * (b' - k).factorial :=
        Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (b' - k))
      apply Nat.eq_of_mul_eq_mul_right hpos
      have h1 : (b' + 1).choose (k + 1) * (k + 1).factorial * (b' - k).factorial =
          (b' + 1).factorial := by
        simpa [Nat.add_sub_add_right] using
          Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hkb)
      have h2 : b'.choose k * k.factorial * (b' - k).factorial = b'.factorial :=
        Nat.choose_mul_factorial_mul_factorial hkb
      calc (b' + 1).choose (k + 1) * (k + 1) * (k.factorial * (b' - k).factorial)
          = (b' + 1).choose (k + 1) * ((k + 1) * k.factorial) * (b' - k).factorial := by ring
        _ = (b' + 1).choose (k + 1) * (k + 1).factorial * (b' - k).factorial := by
            rw [← Nat.factorial_succ]
        _ = (b' + 1).factorial := h1
        _ = (b' + 1) * b'.factorial := Nat.factorial_succ b'
        _ = (b' + 1) * (b'.choose k * k.factorial * (b' - k).factorial) := by rw [← h2]
        _ = (b' + 1) * b'.choose k * (k.factorial * (b' - k).factorial) := by ring
    · have hlt1 : b' + 1 < k + 1 := by omega
      have hlt2 : b' < k := by omega
      simp [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]

private lemma choose_mul_I_succ (a k : ℕ) (hk : k ≤ a) :
    a.choose k * I (a + 1 - k) =
      a.choose k * I (a - k) + a * (a - 1).choose k * I (a - 1 - k) := by
  have h1 : a + 1 - k = (a - k) + 1 := by omega
  have h2 : a - k - 1 = a - 1 - k := by omega
  rw [h1, I_succ (a - k), mul_add, h2, ← mul_assoc, choose_mul_sub a k hk]

private lemma I_add_formula : ∀ a b : ℕ,
    I (a + b) = ∑ k ∈ Finset.range (a + 1),
      a.choose k * b.choose k * k.factorial * I (a - k) * I (b - k) := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b
    cases a with
    | zero => simp [I]
    | succ a' =>
      rw [I_add_succ_left a' b]
      -- Rewrite RHS by splitting k = 0 and k = k' + 1
      have hrhs :
          (∑ k ∈ Finset.range (a' + 2),
              (a' + 1).choose k * b.choose k * k.factorial * I (a' + 1 - k) * I (b - k)) =
          (∑ k ∈ Finset.range (a' + 1),
              a'.choose k * b.choose k * k.factorial * I (a' + 1 - k) * I (b - k)) +
          (∑ k ∈ Finset.range (a' + 1),
              a'.choose k * b.choose (k + 1) * (k + 1).factorial * I (a' - k) * I (b - (k + 1))) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.factorial_zero, Nat.sub_zero, one_mul, mul_one]
        have hstep :
            (∑ k ∈ Finset.range (a' + 1),
                (a' + 1).choose (k + 1) * b.choose (k + 1) * (k + 1).factorial *
                  I (a' + 1 - (k + 1)) * I (b - (k + 1))) =
            (∑ k ∈ Finset.range (a' + 1),
                a'.choose (k + 1) * b.choose (k + 1) * (k + 1).factorial *
                  I (a' - k) * I (b - (k + 1))) +
            (∑ k ∈ Finset.range (a' + 1),
                a'.choose k * b.choose (k + 1) * (k + 1).factorial *
                  I (a' - k) * I (b - (k + 1))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Nat.choose_succ_succ, Nat.add_sub_add_right]
          ring
        rw [hstep]
        have hpart1 :
            (∑ k ∈ Finset.range (a' + 1),
                a'.choose (k + 1) * b.choose (k + 1) * (k + 1).factorial *
                  I (a' - k) * I (b - (k + 1))) + I (a' + 1) * I b =
            ∑ k ∈ Finset.range (a' + 1),
              a'.choose k * b.choose k * k.factorial * I (a' + 1 - k) * I (b - k) := by
          rw [add_comm]
          have hzero :
              a'.choose (a' + 1) * b.choose (a' + 1) * (a' + 1).factorial *
                I (a' - a') * I (b - (a' + 1)) = 0 := by
            simp
          have htop :
              (∑ k ∈ Finset.range (a' + 1),
                a'.choose (k + 1) * b.choose (k + 1) * (k + 1).factorial *
                  I (a' - k) * I (b - (k + 1))) =
              ∑ k ∈ Finset.range a',
                a'.choose (k + 1) * b.choose (k + 1) * (k + 1).factorial *
                  I (a' - k) * I (b - (k + 1)) := by
            rw [Finset.sum_range_succ, hzero, add_zero]
          rw [htop]
          symm
          rw [Finset.sum_range_succ']
          simp only [Nat.choose_zero_right, Nat.factorial_zero, Nat.sub_zero, one_mul, mul_one,
            Nat.add_sub_add_right]
          ring
        linarith
      rw [hrhs]
      -- Simplify the first sum using choose_mul_I_succ
      have hsum1 :
          (∑ k ∈ Finset.range (a' + 1),
              a'.choose k * b.choose k * k.factorial * I (a' + 1 - k) * I (b - k)) =
          I (a' + b) + a' * I (a' - 1 + b) := by
        have hsplit :
            (∑ k ∈ Finset.range (a' + 1),
                a'.choose k * b.choose k * k.factorial * I (a' + 1 - k) * I (b - k)) =
            (∑ k ∈ Finset.range (a' + 1),
                a'.choose k * b.choose k * k.factorial * I (a' - k) * I (b - k)) +
            a' * (∑ k ∈ Finset.range (a' + 1),
                (a' - 1).choose k * b.choose k * k.factorial * I (a' - 1 - k) * I (b - k)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkle : k ≤ a' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hkey := choose_mul_I_succ a' k hkle
          calc a'.choose k * b.choose k * k.factorial * I (a' + 1 - k) * I (b - k)
              = (a'.choose k * I (a' + 1 - k)) * (b.choose k * k.factorial * I (b - k)) := by ring
            _ = (a'.choose k * I (a' - k) + a' * (a' - 1).choose k * I (a' - 1 - k)) *
                  (b.choose k * k.factorial * I (b - k)) := by rw [hkey]
            _ = a'.choose k * b.choose k * k.factorial * I (a' - k) * I (b - k) +
                  a' * ((a' - 1).choose k * b.choose k * k.factorial * I (a' - 1 - k) * I (b - k)) := by
                ring
        rw [hsplit, ← ih a' (Nat.lt_succ_self a') b]
        congr 1
        cases a' with
        | zero => simp
        | succ m =>
          simp only [Nat.add_sub_cancel]
          rw [Finset.sum_range_succ]
          have hzero :
              m.choose (m + 1) * b.choose (m + 1) * (m + 1).factorial *
                I (m - (m + 1)) * I (b - (m + 1)) = 0 := by
            simp
          rw [hzero, add_zero, ← ih m (by omega) b]
      -- Simplify the second sum using choose_succ_mul_succ
      have hsum2 :
          (∑ k ∈ Finset.range (a' + 1),
              a'.choose k * b.choose (k + 1) * (k + 1).factorial * I (a' - k) * I (b - (k + 1))) =
          b * I (a' + (b - 1)) := by
        rw [ih a' (Nat.lt_succ_self a') (b - 1), Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsub : b - (k + 1) = (b - 1) - k := by omega
        rw [hsub, Nat.factorial_succ]
        have hch := choose_succ_mul_succ b k
        calc a'.choose k * b.choose (k + 1) * ((k + 1) * k.factorial) * I (a' - k) * I (b - 1 - k)
            = (b.choose (k + 1) * (k + 1)) * (a'.choose k * k.factorial * I (a' - k) * I (b - 1 - k)) := by
              ring
          _ = (b * (b - 1).choose k) * (a'.choose k * k.factorial * I (a' - k) * I (b - 1 - k)) := by
              rw [hch]
          _ = b * (a'.choose k * (b - 1).choose k * k.factorial * I (a' - k) * I (b - 1 - k)) := by
              ring
      rw [hsum1, hsum2]

private lemma I_add_range (n a b : ℕ) (ha : a ≤ n) :
    I (a + b) = ∑ k ∈ Finset.range (n + 1),
      a.choose k * b.choose k * k.factorial * I (a - k) * I (b - k) := by
  rw [I_add_formula a b]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ ha)) ?_
  intro k _ hk
  have hlt : a < k := by
    simp only [Finset.mem_range] at hk
    omega
  simp [Nat.choose_eq_zero_of_lt hlt]

private noncomputable def fallPoly (k : ℕ) : Polynomial ℚ :=
  ∏ r ∈ Finset.range k, (Polynomial.X - Polynomial.C ((r + 1 : ℕ) : ℚ))

private lemma fallPoly_monic (k : ℕ) : (fallPoly k).Monic := by
  unfold fallPoly
  exact Polynomial.monic_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C _

private lemma fallPoly_natDegree (k : ℕ) : (fallPoly k).natDegree = k := by
  unfold fallPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C _]
  rw [Finset.sum_congr rfl fun r _ => Polynomial.natDegree_X_sub_C ((r + 1 : ℕ) : ℚ)]
  simp

private lemma prod_sub_eq_descFactorial (m k : ℕ) :
    (∏ r ∈ Finset.range k, ((m : ℚ) - (r : ℚ))) = (m.descFactorial k : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
    by_cases hmk : k ≤ m
    · rw [Nat.cast_mul, Nat.cast_sub hmk]
      ring
    · have hzero : m.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [hzero]

private lemma eval_fallPoly (i k : ℕ) :
    (fallPoly k).eval ((i : ℚ) + 1) = (i.choose k : ℚ) * (k.factorial : ℚ) := by
  unfold fallPoly
  rw [Polynomial.eval_prod]
  have hprod :
      (∏ r ∈ Finset.range k,
          (Polynomial.X - Polynomial.C ((r + 1 : ℕ) : ℚ)).eval ((i : ℚ) + 1)) =
      ∏ r ∈ Finset.range k, ((i : ℚ) - (r : ℚ)) := by
    refine Finset.prod_congr rfl fun r _ => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Nat.cast_add, Nat.cast_one]
    ring
  rw [hprod, prod_sub_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  ring

private lemma det_eq_one_of_lower {n : ℕ} {A : Mat n} (hA : lower A) : A.det = 1 := by
  have htri : A.BlockTriangular OrderDual.toDual := by
    intro i j hij
    exact hA.2 i j hij
  rw [Matrix.det_of_isLowerTriangular A htri]
  simp [hA.1]

private def Lmat (n : ℕ) : Mat n :=
  fun i k => (i.val.choose k.val : ℚ) * (I (i.val - k.val) : ℚ)

private def Pmat (n : ℕ) : Mat n :=
  fun i k => (i.val.choose k.val : ℚ)

private noncomputable def Tmat (n : ℕ) : Mat n :=
  fun j k => (fallPoly k.val).coeff j.val

private lemma lower_Lmat (n : ℕ) : lower (Lmat n) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · simp [Lmat, I]
  · simp [Lmat, Nat.choose_eq_zero_of_lt (Fin.lt_def.mp hij)]

private lemma lower_Pmat (n : ℕ) : lower (Pmat n) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · simp [Pmat]
  · simp [Pmat, Nat.choose_eq_zero_of_lt (Fin.lt_def.mp hij)]

private lemma lower_Tmat_transpose (n : ℕ) : lower (Tmat n).transpose := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · simp only [transpose_apply, Tmat]
    have hcoeff : (fallPoly i.val).coeff i.val = (fallPoly i.val).leadingCoeff := by
      rw [Polynomial.leadingCoeff, fallPoly_natDegree]
    rw [hcoeff]
    exact (fallPoly_monic i.val).leadingCoeff
  · simp only [transpose_apply, Tmat]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [fallPoly_natDegree]
    exact Fin.lt_def.mp hij

private lemma H_eq_LDC (n : ℕ) : H n = Lmat n * D n * (Lmat n).transpose := by
  ext i j
  rw [Matrix.mul_apply, D]
  simp only [H, Matrix.mul_diagonal, transpose_apply, Lmat]
  have hnat := I_add_range n i.val j.val (Nat.lt_succ_iff.mp i.isLt)
  rw [hnat, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

private lemma VT_eq_PD (n : ℕ) : V n * Tmat n = Pmat n * D n := by
  ext i k
  rw [D, Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, V, Tmat, Pmat]
  have heval :
      (∑ j : Fin (n + 1), ((i.val : ℚ) + 1) ^ j.val * (fallPoly k.val).coeff j.val) =
      (fallPoly k.val).eval ((i.val : ℚ) + 1) := by
    rw [Polynomial.eval_eq_sum_range' (n := n + 1)]
    · rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => by ring
    · rw [fallPoly_natDegree]
      exact k.isLt
  rw [heval, eval_fallPoly]

end OMA.S_mo_330082

theorem OMA.solution : type_of% @OMA.S_mo_330082.main := by
  intro n
  open OMA.S_mo_330082 in
  refine ⟨Lmat n, Pmat n, (Lmat n).transpose, Tmat n, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact lower_Lmat n
  · exact lower_Pmat n
  · simpa using lower_Lmat n
  · exact lower_Tmat_transpose n
  · exact H_eq_LDC n
  · exact VT_eq_PD n
  · have hL : (Lmat n).det = 1 := det_eq_one_of_lower (lower_Lmat n)
    have hP : (Pmat n).det = 1 := det_eq_one_of_lower (lower_Pmat n)
    have hC : (Lmat n).transpose.det = 1 := by rw [Matrix.det_transpose, hL]
    have hT : (Tmat n).det = 1 := by
      rw [← Matrix.det_transpose]
      exact det_eq_one_of_lower (lower_Tmat_transpose n)
    have hH : (H n).det = (D n).det := by
      rw [H_eq_LDC n, Matrix.det_mul, Matrix.det_mul, hL, hC, one_mul, mul_one]
    have hV : (V n).det = (D n).det := by
      have h1 : (V n * Tmat n).det = (Pmat n * D n).det := congrArg Matrix.det (VT_eq_PD n)
      rw [Matrix.det_mul, Matrix.det_mul, hT, hP, mul_one, one_mul] at h1
      exact h1
    rw [hH, hV]
