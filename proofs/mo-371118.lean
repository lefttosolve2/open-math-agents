import OMAStatements.S_mo_371118
import Mathlib.Tactic

/-!
The complete multipartite answer to MathOverflow 371118. The rectangular
incidence factorization lifts walks from the complete graph on the part
labels. One rank-one shift gives the characteristic polynomial, and two
orthogonal idempotents give all the positive-length return moments.
-/

open Matrix Polynomial Finset OMA.S_mo_371118

namespace MultipartiteWalks

private def U (r s : ℕ) : Matrix (Fin r × Fin s) (Fin r) ℚ :=
  fun i j => if i.1 = j then 1 else 0

private def V (r s : ℕ) : Matrix (Fin r) (Fin r × Fin s) ℚ :=
  fun i j => if i = j.1 then 0 else 1

private def J (r : ℕ) : Matrix (Fin r) (Fin r) ℚ :=
  fun _ _ => 1

private theorem UV (r s : ℕ) : U r s * V r s = A r s := by
  classical
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply,Finset.sum_eq_single i.1]
  · change U r s i i.1 * V r s i.1 j = if i.1 ≠ j.1 then 1 else 0
    by_cases hij : i.1 = j.1 <;> simp [U,V,hij]
  · intro q _ hq
    simp [U,Ne.symm hq]
  · simp

private theorem VU (r s : ℕ) : V r s * U r s = (s : ℚ) • (J r - 1) := by
  classical
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single j]
  · by_cases h : i = j
    · subst j
      simp [U,V,J,Matrix.smul_apply,Matrix.sub_apply]
    · simp [U,V,J,Matrix.smul_apply,Matrix.sub_apply,h]
  · intro q _ hq
    simp [U,V,hq]
  · simp

private theorem charpoly_formula (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    (A r s).charpoly =
      X ^ (r * s - r) * (X + C (s : ℚ)) ^ (r - 1) *
        (X - C ((s : ℚ) * ((r : ℚ) - 1))) := by
  classical
  have hle : Fintype.card (Fin r) ≤ Fintype.card (Fin r × Fin s) := by
    simp only [Fintype.card_prod,Fintype.card_fin]
    exact Nat.le_mul_of_pos_right _ hs
  have hscalar :
      (s : ℚ) • (J r - 1) =
        Matrix.vecMulVec (fun _ : Fin r => (s : ℚ)) (fun _ => 1) -
          Matrix.scalar (Fin r) (s : ℚ) := by
    rw [Matrix.scalar_apply]
    apply Matrix.ext
    intro i j
    by_cases h : i = j
    · subst j
      simp [J,Matrix.smul_apply,Matrix.sub_apply,Matrix.vecMulVec_apply]
    · simp [J,Matrix.smul_apply,Matrix.sub_apply,Matrix.vecMulVec_apply,h]
  have hd :
      ((fun _ : Fin r => (s : ℚ)) ⬝ᵥ (fun _ => 1)) = (r : ℚ) * (s : ℚ) := by
    simp [dotProduct,nsmul_eq_mul]
  rw [← UV,Matrix.charpoly_mul_comm_of_le (U r s) (V r s) hle,VU,hscalar,
    Matrix.charpoly_sub_scalar,Matrix.charpoly_vecMulVec,hd]
  simp only [Fintype.card_prod,Fintype.card_fin,Polynomial.sub_comp,
    Polynomial.pow_comp,Polynomial.X_comp,Polynomial.smul_eq_C_mul,Polynomial.mul_comp,Polynomial.C_comp]
  have hp : (X + C (s : ℚ)) ^ r = (X + C (s : ℚ)) ^ (r - 1) * (X + C (s : ℚ)) := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hp]
  have hc : C (s : ℚ) - C ((r : ℚ) * (s : ℚ)) =
      - C ((s : ℚ) * ((r : ℚ)-1)) := by
    rw [← map_sub,← map_neg]
    congr 1
    ring
  linear_combination (X ^ (r*s-r) * (X + C (s : ℚ)) ^ (r-1)) * hc

private theorem rect_pow {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (u : Matrix m n ℚ) (v : Matrix n m ℚ) (k : ℕ) :
    (u*v)^(k+1) = u*(v*u)^k*v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,ih,pow_succ]
    simp only [Matrix.mul_assoc]

private theorem two_powers {r : ℕ} (E P : Matrix (Fin r) (Fin r) ℚ)
    (he : E*E = E) (hp : P*P = P) (hep : E*P = 0) (hpe : P*E = 0)
    (hs : E+P = 1) (a b : ℚ) (k : ℕ) :
    (a • E + b • P)^k = a^k • E + b^k • P := by
  induction k with
  | zero => simpa using hs.symm
  | succ k ih =>
    rw [pow_succ,ih]
    simp [Matrix.add_mul,Matrix.mul_add,smul_smul,he,hp,hep,hpe,pow_succ]
    rw [mul_comm a (a^k),mul_comm b (b^k)]

private theorem trace_formula (r s k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    (A r s ^ k).trace =
      ((s : ℚ) * ((r : ℚ)-1))^k + ((r : ℚ)-1) * (-(s : ℚ))^k := by
  classical
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  let E : Matrix (Fin r) (Fin r) ℚ := (r : ℚ)⁻¹ • J r
  let P : Matrix (Fin r) (Fin r) ℚ := 1 - E
  have hJ : J r * J r = (r : ℚ) • J r := by
    apply Matrix.ext
    intro i j
    simp [J,Matrix.mul_apply,Matrix.smul_apply,nsmul_eq_mul]
  have hE : E * E = E := by
    change ((r : ℚ)⁻¹ • J r) * ((r : ℚ)⁻¹ • J r) = (r : ℚ)⁻¹ • J r
    rw [smul_mul_assoc,mul_smul_comm,hJ,smul_smul,smul_smul]
    congr 1
    field_simp
  have hep : E*P = 0 := by
    change E * (1-E) = 0
    rw [Matrix.mul_sub,Matrix.mul_one,hE,sub_self]
  have hpe : P*E = 0 := by
    change (1-E) * E = 0
    rw [Matrix.sub_mul,Matrix.one_mul,hE,sub_self]
  have hp : P*P = P := by
    change (1-E)*P = P
    rw [Matrix.sub_mul,Matrix.one_mul,hep,sub_zero]
  have hsum : E+P = 1 := by
    change E+(1-E) = 1
    exact add_sub_cancel E 1
  have hjE : (r : ℚ) • E = J r := by
    change (r : ℚ) • ((r : ℚ)⁻¹ • J r) = _
    rw [smul_smul,mul_inv_cancel₀ hr',one_smul]
  have hB : V r s * U r s = ((s : ℚ) * ((r : ℚ)-1)) • E + (-(s : ℚ)) • P := by
    rw [VU,← hjE]
    change (s : ℚ) • ((r : ℚ) • E - 1) =
      ((s : ℚ) * ((r : ℚ)-1)) • E + (-(s : ℚ)) • (1-E)
    module
  have htJ : (J r).trace = (r : ℚ) := by
    simp [Matrix.trace,J,nsmul_eq_mul]
  have htE : E.trace = 1 := by
    change ((r : ℚ)⁻¹ • J r).trace = 1
    rw [Matrix.trace_smul,htJ]
    exact inv_mul_cancel₀ hr'
  have htP : P.trace = (r : ℚ)-1 := by
    change ((1 : Matrix (Fin r) (Fin r) ℚ)-E).trace = _
    rw [Matrix.trace_sub,Matrix.trace_one,htE,Fintype.card_fin]
  have hpow : ((V r s * U r s)^k).trace =
      ((s : ℚ) * ((r : ℚ)-1))^k + ((r : ℚ)-1) * (-(s : ℚ))^k := by
    rw [hB,two_powers E P hE hp hep hpe hsum,Matrix.trace_add,
      Matrix.trace_smul (((s : ℚ) * ((r : ℚ)-1))^k) E,Matrix.trace_smul ((-(s : ℚ))^k) P,htE,htP]
    simp only [smul_eq_mul,mul_one]
    ring
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [← UV,rect_pow,Matrix.trace_mul_comm,← Matrix.mul_assoc,← pow_succ']
  exact hpow

end MultipartiteWalks

theorem OMA.solution : type_of% @OMA.S_mo_371118.main := by
  intro r s hr hs
  exact ⟨MultipartiteWalks.charpoly_formula r s (by omega) (by omega),
    fun k hk => MultipartiteWalks.trace_formula r s k (by omega) hk⟩
