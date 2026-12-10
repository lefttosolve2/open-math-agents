import OMAStatements.S_mo_457111
import Mathlib

open scoped Matrix.Norms.L2Operator BigOperators Pointwise

namespace OMA.Proof_mo_457111

open OMA.S_mo_457111 Matrix

private lemma norm_one_eq_one {n : ℕ} [NeZero n] :
    ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ = 1 := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun _ : Fin n => (1 : ℝ)) := by
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  rw [h1, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    simp
  · have h := norm_le_pi_norm (fun _ : Fin n => (1 : ℝ)) ⟨0, NeZero.pos n⟩
    simpa using h

private lemma norm_unitary_eq_one {n : ℕ} [NeZero n] (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : Uᴴ * U = 1) : ‖U‖ = 1 := by
  have hsq : ‖U‖ * ‖U‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hU, norm_one_eq_one]
  nlinarith [norm_nonneg U]

private lemma norm_unitary_conj {n : ℕ} [NeZero n] (U M : Matrix (Fin n) (Fin n) ℝ)
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) : ‖U * M * Uᴴ‖ = ‖M‖ := by
  have hUn : ‖U‖ = 1 := norm_unitary_eq_one U hU1
  have hUhn : ‖Uᴴ‖ = 1 := by rw [Matrix.l2_opNorm_conjTranspose, hUn]
  refine le_antisymm ?_ ?_
  · calc
      ‖U * M * Uᴴ‖ ≤ ‖U * M‖ * ‖Uᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖U‖ * ‖M‖) * ‖Uᴴ‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ = ‖M‖ := by rw [hUn, hUhn]; ring
  · have hM : M = Uᴴ * (U * M * Uᴴ) * U := by
      calc
        M = 1 * M * 1 := by simp
        _ = (Uᴴ * U) * M * (Uᴴ * U) := by rw [hU1]
        _ = Uᴴ * (U * M * Uᴴ) * U := by simp only [Matrix.mul_assoc]
    calc
      ‖M‖ = ‖Uᴴ * (U * M * Uᴴ) * U‖ := by rw [← hM]
      _ ≤ ‖Uᴴ * (U * M * Uᴴ)‖ * ‖U‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Uᴴ‖ * ‖U * M * Uᴴ‖) * ‖U‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ = ‖U * M * Uᴴ‖ := by rw [hUn, hUhn]; ring

private lemma norm_hermitian_eq_norm_eigenvalues {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ‖A‖ = ‖hA.eigenvalues‖ := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU1 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU2 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᴴ := by
    have h := hA.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
  conv_lhs => rw [hspec]
  rw [norm_unitary_conj U (Matrix.diagonal hA.eigenvalues) hU1 hU2,
    Matrix.l2_opNorm_diagonal]

private lemma norm_hermitian_sub_scalar {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (c : ℝ) :
    ‖A - Matrix.diagonal (fun _ : Fin n => c)‖ = ‖fun k : Fin n => hA.eigenvalues k - c‖ := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU1 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU2 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᴴ := by
    have h := hA.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
  have hsub : A - Matrix.diagonal (fun _ : Fin n => c) =
      U * Matrix.diagonal (fun k : Fin n => hA.eigenvalues k - c) * Uᴴ := by
    have hc : Matrix.diagonal (fun _ : Fin n => c) = c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    have hdiag : Matrix.diagonal (fun k : Fin n => hA.eigenvalues k - c) =
        Matrix.diagonal hA.eigenvalues - c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
    conv_lhs => rw [hspec]
    rw [hc, hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hU2]
  rw [hsub, norm_unitary_conj U _ hU1 hU2, Matrix.l2_opNorm_diagonal]

private lemma abs_sub_le_lemma {d a b : ℝ} (hd : 0 < d) (ha : |a| ≤ d) (hb : |b| ≤ d) :
    |a - b| ≤ d - a * b / d := by
  have ha1 : -d ≤ a := (abs_le.mp ha).1
  have ha2 : a ≤ d := (abs_le.mp ha).2
  have hb1 : -d ≤ b := (abs_le.mp hb).1
  have hb2 : b ≤ d := (abs_le.mp hb).2
  rw [abs_le]
  constructor
  · have h : 0 ≤ (d + a) * (d - b) / d :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt hd)
    linarith [show d - a * b / d + (a - b) = (d + a) * (d - b) / d by field_simp; ring]
  · have h : 0 ≤ (d + b) * (d - a) / d :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt hd)
    linarith [show d - a * b / d - (a - b) = (d + b) * (d - a) / d by field_simp; ring]

private lemma trace_norm_lower_bound {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian) (hdiag : ∀ i : Fin n, X i i = 0) :
    ∑ i : Fin n, ∑ j : Fin n, |X i j| ≤ ((n : ℝ) / 2) * ∑ k : Fin n, |hX.eigenvalues k| := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU1 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hspec : X = U * Matrix.diagonal hX.eigenvalues * Uᴴ := by
    have h := hX.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
  let lp : Fin n → ℝ := fun k => max (hX.eigenvalues k) 0
  let lm : Fin n → ℝ := fun k => max (-hX.eigenvalues k) 0
  have hlp_nonneg : ∀ k, 0 ≤ lp k := fun k => le_max_right _ _
  have hlm_nonneg : ∀ k, 0 ≤ lm k := fun k => le_max_right _ _
  have hsub_l : ∀ k, lp k - lm k = hX.eigenvalues k := by
    intro k; simp only [lp, lm]
    rcases le_total 0 (hX.eigenvalues k) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hadd_l : ∀ k, lp k + lm k = |hX.eigenvalues k| := by
    intro k; simp only [lp, lm]
    rcases le_total 0 (hX.eigenvalues k) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ∑ k : Fin n, U i k * U j k * lp k
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ∑ k : Fin n, U i k * U j k * lm k
  have hX_entry : ∀ i j : Fin n, X i j = A i j - B i j := by
    intro i j
    have h1 : X i j = ∑ k : Fin n, U i k * hX.eigenvalues k * U j k := by
      conv_lhs => rw [hspec]
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Finset.sum_mul, Finset.mul_sum]
    rw [h1]
    simp only [A, B, Matrix.of_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hsub_l k]; ring
  let d : Fin n → ℝ := fun i => A i i
  have hd_eq_B : ∀ i : Fin n, B i i = d i := by
    intro i
    have h0 := hdiag i
    rw [hX_entry i i] at h0
    exact (sub_eq_zero.mp h0).symm
  have hd_nonneg : ∀ i : Fin n, 0 ≤ d i := by
    intro i
    simp only [d, A, Matrix.of_apply]
    refine Finset.sum_nonneg fun k _ => ?_
    have : 0 ≤ U i k * U i k := mul_self_nonneg _
    exact mul_nonneg this (hlp_nonneg k)
  have hU_col : ∀ k : Fin n, ∑ i : Fin n, U i k * U i k = 1 := by
    intro k
    have h := congr_fun (congr_fun hU1 k) k
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have hsum_d_p : ∑ i : Fin n, d i = ∑ k : Fin n, lp k := by
    simp only [d, A, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, hU_col k, one_mul]
  have hsum_d_m : ∑ i : Fin n, d i = ∑ k : Fin n, lm k := by
    have : ∑ i : Fin n, d i = ∑ i : Fin n, B i i :=
      Finset.sum_congr rfl fun i _ => (hd_eq_B i).symm
    rw [this]
    simp only [B, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, hU_col k, one_mul]
  have htwo_sum_d : 2 * ∑ i : Fin n, d i = ∑ k : Fin n, |hX.eigenvalues k| := by
    have : 2 * ∑ i : Fin n, d i = (∑ k : Fin n, lp k) + (∑ k : Fin n, lm k) := by
      linarith [hsum_d_p, hsum_d_m]
    rw [this, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => hadd_l k
  have hA_bound : ∀ i j : Fin n, |A i j| ≤ Real.sqrt (d i) * Real.sqrt (d j) := by
    intro i j
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun k : Fin n => U i k * Real.sqrt (lp k))
      (g := fun k : Fin n => U j k * Real.sqrt (lp k))
    have hL : (∑ k : Fin n, (U i k * Real.sqrt (lp k)) * (U j k * Real.sqrt (lp k))) = A i j := by
      simp only [A, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsq : Real.sqrt (lp k) * Real.sqrt (lp k) = lp k := Real.mul_self_sqrt (hlp_nonneg k)
      calc
        U i k * Real.sqrt (lp k) * (U j k * Real.sqrt (lp k)) =
            U i k * U j k * (Real.sqrt (lp k) * Real.sqrt (lp k)) := by ring
        _ = U i k * U j k * lp k := by rw [hsq]
    have hR1 : (∑ k : Fin n, (U i k * Real.sqrt (lp k)) ^ 2) = d i := by
      simp only [d, A, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, Real.sq_sqrt (hlp_nonneg k)]; ring
    have hR2 : (∑ k : Fin n, (U j k * Real.sqrt (lp k)) ^ 2) = d j := by
      simp only [d, A, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, Real.sq_sqrt (hlp_nonneg k)]; ring
    rw [hL, hR1, hR2] at hcs
    have hsq_le : |A i j| ^ 2 ≤ (Real.sqrt (d i) * Real.sqrt (d j)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (hd_nonneg i), Real.sq_sqrt (hd_nonneg j)]
      exact hcs
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq_le
  have hB_bound : ∀ i j : Fin n, |B i j| ≤ Real.sqrt (d i) * Real.sqrt (d j) := by
    intro i j
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun k : Fin n => U i k * Real.sqrt (lm k))
      (g := fun k : Fin n => U j k * Real.sqrt (lm k))
    have hL : (∑ k : Fin n, (U i k * Real.sqrt (lm k)) * (U j k * Real.sqrt (lm k))) = B i j := by
      simp only [B, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsq : Real.sqrt (lm k) * Real.sqrt (lm k) = lm k := Real.mul_self_sqrt (hlm_nonneg k)
      calc
        U i k * Real.sqrt (lm k) * (U j k * Real.sqrt (lm k)) =
            U i k * U j k * (Real.sqrt (lm k) * Real.sqrt (lm k)) := by ring
        _ = U i k * U j k * lm k := by rw [hsq]
    have hR1 : (∑ k : Fin n, (U i k * Real.sqrt (lm k)) ^ 2) = d i := by
      rw [← hd_eq_B i]
      simp only [B, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, Real.sq_sqrt (hlm_nonneg k)]; ring
    have hR2 : (∑ k : Fin n, (U j k * Real.sqrt (lm k)) ^ 2) = d j := by
      rw [← hd_eq_B j]
      simp only [B, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, Real.sq_sqrt (hlm_nonneg k)]; ring
    rw [hL, hR1, hR2] at hcs
    have hsq_le : |B i j| ^ 2 ≤ (Real.sqrt (d i) * Real.sqrt (d j)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (hd_nonneg i), Real.sq_sqrt (hd_nonneg j)]
      exact hcs
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq_le
  let e : Fin n → ℝ := fun i => if d i = 0 then 0 else (Real.sqrt (d i))⁻¹
  have hpointwise : ∀ i j : Fin n,
      |X i j| ≤ Real.sqrt (d i) * Real.sqrt (d j) - e i * e j * A i j * B i j := by
    intro i j
    rw [hX_entry i j]
    by_cases hdi : d i = 0
    · have hA0 : A i j = 0 := by
        have := hA_bound i j; rw [hdi, Real.sqrt_zero, zero_mul] at this
        exact abs_le.mp this |>.2.antisymm (by linarith [(abs_le.mp this).1])
      have hB0 : B i j = 0 := by
        have := hB_bound i j; rw [hdi, Real.sqrt_zero, zero_mul] at this
        exact abs_le.mp this |>.2.antisymm (by linarith [(abs_le.mp this).1])
      simp [e, hdi, hA0, hB0]
    · by_cases hdj : d j = 0
      · have hA0 : A i j = 0 := by
          have := hA_bound i j; rw [hdj, Real.sqrt_zero, mul_zero] at this
          exact abs_le.mp this |>.2.antisymm (by linarith [(abs_le.mp this).1])
        have hB0 : B i j = 0 := by
          have := hB_bound i j; rw [hdj, Real.sqrt_zero, mul_zero] at this
          exact abs_le.mp this |>.2.antisymm (by linarith [(abs_le.mp this).1])
        simp [e, hdj, hA0, hB0]
      · have hdi_pos : 0 < d i := lt_of_le_of_ne (hd_nonneg i) (Ne.symm hdi)
        have hdj_pos : 0 < d j := lt_of_le_of_ne (hd_nonneg j) (Ne.symm hdj)
        have hmul_pos : 0 < Real.sqrt (d i) * Real.sqrt (d j) := by positivity
        have hlem := abs_sub_le_lemma hmul_pos (hA_bound i j) (hB_bound i j)
        have heq : A i j * B i j / (Real.sqrt (d i) * Real.sqrt (d j)) =
            e i * e j * A i j * B i j := by
          simp only [e, if_neg hdi, if_neg hdj]
          ring
        linarith
  have hschur : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, e i * e j * A i j * B i j := by
    have hrew : ∑ k : Fin n, ∑ l : Fin n, lp k * lm l * (∑ i : Fin n, e i * U i k * U i l) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, e i * e j * A i j * B i j := by
      have h1 : ∀ k l : Fin n,
          lp k * lm l * (∑ i : Fin n, e i * U i k * U i l) ^ 2 =
            ∑ i : Fin n, ∑ j : Fin n,
              e i * e j * (U i k * U j k * lp k) * (U i l * U j l * lm l) := by
        intro k l
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      simp_rw [h1]
      -- Swap (k, l) and (i, j) via Fintype sum_product
      have hswap : ∀ f : Fin n → Fin n → Fin n → Fin n → ℝ,
          (∑ k : Fin n, ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n, f k l i j) =
            ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, f k l i j := by
        intro f
        trans ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, f p.1 p.2 q.1 q.2
        · simp [Fintype.sum_prod_type]
        · rw [Finset.sum_comm]
          simp [Fintype.sum_prod_type]
      rw [hswap]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [A, B, Matrix.of_apply]
      rw [mul_assoc (e i * e j), Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [← hrew]
    refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => ?_
    exact mul_nonneg (mul_nonneg (hlp_nonneg k) (hlm_nonneg l)) (sq_nonneg _)
  have hsum1 : ∑ i : Fin n, ∑ j : Fin n, |X i j| ≤ (∑ i : Fin n, Real.sqrt (d i)) ^ 2 := by
    calc
      ∑ i : Fin n, ∑ j : Fin n, |X i j|
          ≤ ∑ i : Fin n, ∑ j : Fin n,
              (Real.sqrt (d i) * Real.sqrt (d j) - e i * e j * A i j * B i j) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpointwise i j
      _ = (∑ i : Fin n, ∑ j : Fin n, Real.sqrt (d i) * Real.sqrt (d j)) -
            (∑ i : Fin n, ∑ j : Fin n, e i * e j * A i j * B i j) := by
            simp only [Finset.sum_sub_distrib]
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, Real.sqrt (d i) * Real.sqrt (d j) := by linarith
      _ = (∑ i : Fin n, Real.sqrt (d i)) ^ 2 := by
            rw [sq, Finset.sum_mul_sum]
  have hcs_n : (∑ i : Fin n, Real.sqrt (d i)) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, d i := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun _ : Fin n => (1 : ℝ)) (g := fun i : Fin n => Real.sqrt (d i))
    simpa [Real.sq_sqrt (hd_nonneg _)] using hcs
  have hdn : (n : ℝ) * ∑ i : Fin n, d i = ((n : ℝ) / 2) * ∑ k : Fin n, |hX.eigenvalues k| := by
    rw [← htwo_sum_d]; ring
  linarith

private lemma maxOffDiagonal_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ maxOffDiagonal A := by
  unfold maxOffDiagonal
  have hfin : (Set.insert (0 : ℝ) {r : ℝ | ∃ i j : Fin n, i ≠ j ∧ r = |A i j|}).Finite := by
    refine Set.Finite.insert 0 ?_
    have hsub : {r : ℝ | ∃ i j : Fin n, i ≠ j ∧ r = |A i j|} ⊆
        Set.range (fun p : Fin n × Fin n => |A p.1 p.2|) := by
      rintro r ⟨i, j, _, rfl⟩
      exact ⟨(i, j), rfl⟩
    exact (Set.finite_range _).subset hsub
  exact le_csSup hfin.bddAbove (Set.mem_insert 0 _)

private lemma abs_le_maxOffDiagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {i j : Fin n} (hij : i ≠ j) : |A i j| ≤ maxOffDiagonal A := by
  unfold maxOffDiagonal
  have hfin : (Set.insert (0 : ℝ) {r : ℝ | ∃ i j : Fin n, i ≠ j ∧ r = |A i j|}).Finite := by
    refine Set.Finite.insert 0 ?_
    have hsub : {r : ℝ | ∃ i j : Fin n, i ≠ j ∧ r = |A i j|} ⊆
        Set.range (fun p : Fin n × Fin n => |A p.1 p.2|) := by
      rintro r ⟨i, j, _, rfl⟩
      exact ⟨(i, j), rfl⟩
    exact (Set.finite_range _).subset hsub
  exact le_csSup hfin.bddAbove (Set.mem_insert_of_mem 0 ⟨i, j, hij, rfl⟩)

private lemma part1 {n : ℕ} (hn : 1 < n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    diagonalDistance A ≤ (n : ℝ) / 2 * maxOffDiagonal A := by
  haveI : NeZero n := ⟨by omega⟩
  set M : ℝ := maxOffDiagonal A
  have hM_nonneg : 0 ≤ M := maxOffDiagonal_nonneg A
  set r : ℝ := (n : ℝ) / 2 * M
  have hr_nonneg : 0 ≤ r := by positivity
  let K : Set (Matrix (Fin n) (Fin n) ℝ) :=
    {Y | ∃ d : Fin n → ℝ, ‖Y - Matrix.diagonal d‖ ≤ r}
  have hK_convex : Convex ℝ K := by
    rintro Y1 ⟨d1, h1⟩ Y2 ⟨d2, h2⟩ a b ha hb hab
    refine ⟨fun i => a * d1 i + b * d2 i, ?_⟩
    have hdiag : Matrix.diagonal (fun i => a * d1 i + b * d2 i) =
        a • Matrix.diagonal d1 + b • Matrix.diagonal d2 := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal_apply, hij]
    have heq : (a • Y1 + b • Y2) - Matrix.diagonal (fun i => a * d1 i + b * d2 i) =
        a • (Y1 - Matrix.diagonal d1) + b • (Y2 - Matrix.diagonal d2) := by
      rw [hdiag]; module
    rw [heq]
    calc
      ‖a • (Y1 - Matrix.diagonal d1) + b • (Y2 - Matrix.diagonal d2)‖
          ≤ ‖a • (Y1 - Matrix.diagonal d1)‖ + ‖b • (Y2 - Matrix.diagonal d2)‖ := norm_add_le _ _
      _ = a * ‖Y1 - Matrix.diagonal d1‖ + b * ‖Y2 - Matrix.diagonal d2‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * r + b * r := by gcongr
      _ = r := by rw [← add_mul, hab, one_mul]
  have hK_closed : IsClosed K := by
    refine IsSeqClosed.isClosed fun u Y hu hlim => ?_
    choose d hd using hu
    have hnorm_lim : Filter.Tendsto (fun m => ‖u m‖) Filter.atTop (nhds ‖Y‖) := hlim.norm
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnorm_lim 1 zero_lt_one
    let R : ℝ := max (‖Y‖ + 1) ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ (fun m => ‖u m‖)) + r
    have hd_mem : ∀ m : ℕ, d m ∈ Metric.closedBall (0 : Fin n → ℝ) R := by
      intro m
      rw [Metric.mem_closedBall, dist_zero_right]
      have hdm : ‖d m‖ ≤ ‖u m‖ + r := by
        rw [← Matrix.l2_opNorm_diagonal (d m)]
        calc
          ‖Matrix.diagonal (d m)‖ = ‖u m - (u m - Matrix.diagonal (d m))‖ := by abel_nf
          _ ≤ ‖u m‖ + ‖u m - Matrix.diagonal (d m)‖ := norm_sub_le _ _
          _ ≤ ‖u m‖ + r := by linarith [hd m]
      have hum : ‖u m‖ ≤ max (‖Y‖ + 1)
          ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ (fun m => ‖u m‖)) := by
        by_cases hm : m ≤ N
        · exact le_trans (Finset.le_sup' (f := fun m => ‖u m‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))) (le_max_right _ _)
        · push Not at hm
          have h1 := hN m (le_of_lt hm)
          rw [Real.dist_eq, abs_lt] at h1
          exact le_trans (by linarith) (le_max_left _ _)
      linarith
    obtain ⟨d0, _, φ, hφ_mono, hdφ⟩ := (isCompact_closedBall (0 : Fin n → ℝ) R).tendsto_subseq hd_mem
    have hdiag_cont : Continuous (Matrix.diagonal : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) := by
      let diagMap : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
        { toFun := Matrix.diagonal
          map_add' := fun d1 d2 => by ext i j; by_cases hij : i = j <;> simp [hij]
          map_smul' := fun c d => by ext i j; by_cases hij : i = j <;> simp [hij] }
      exact diagMap.continuous_of_finiteDimensional
    have hsub_lim : Filter.Tendsto (fun m => ‖u (φ m) - Matrix.diagonal (d (φ m))‖)
        Filter.atTop (nhds ‖Y - Matrix.diagonal d0‖) :=
      ((hlim.comp hφ_mono.tendsto_atTop).sub (hdiag_cont.continuousAt.tendsto.comp hdφ)).norm
    refine ⟨d0, le_of_tendsto hsub_lim (Filter.Eventually.of_forall fun m => hd (φ m))⟩
  have hA_mem : A ∈ K := by
    by_contra hnot
    obtain ⟨f, u, hfu, hfK⟩ := geometric_hahn_banach_point_closed hK_convex hK_closed hnot
    -- Flip sign so g(Y) < g(A) for all Y in K
    let g : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := -f
    have hg_lt : ∀ Y ∈ K, g Y < g A := by
      intro Y hY
      have h1 := hfK Y hY
      change -f Y < -f A
      linarith
    let W : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => g (Matrix.single i j (1 : ℝ))
    have hg_eq : ∀ Y : Matrix (Fin n) (Fin n) ℝ, g Y = ∑ i : Fin n, ∑ j : Fin n, W i j * Y i j := by
      intro Y
      have hY : Y = ∑ i : Fin n, ∑ j : Fin n, Y i j • Matrix.single i j (1 : ℝ) := by
        ext a b
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro c _ hcb; simp [hcb]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        · intro c _ hca
          refine Finset.sum_eq_zero fun d _ => ?_
          simp [hca]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      conv_lhs => rw [hY]
      simp only [map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [W, mul_comm]
    have hW_diag : ∀ i : Fin n, W i i = 0 := by
      intro i
      by_contra hne
      let t : ℝ := (|g A| + 1) / W i i
      let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun j => if j = i then t else 0)
      have hD_mem : D ∈ K := ⟨fun j => if j = i then t else 0, by simp [D, hr_nonneg]⟩
      have hlt := hg_lt D hD_mem
      have hval : g D = |g A| + 1 := by
        rw [hg_eq D]
        have : ∑ a : Fin n, ∑ b : Fin n, W a b * D a b = W i i * t := by
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single i]
            · simp [D, Matrix.diagonal_apply]
            · intro b _ hbi; simp [D, Matrix.diagonal_apply, hbi.symm]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          · intro a _ hai
            refine Finset.sum_eq_zero fun b _ => ?_
            by_cases hab : a = b
            · subst hab; simp [D, Matrix.diagonal_apply, hai]
            · simp [D, Matrix.diagonal_apply, hab]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [this]
        dsimp only [t]
        field_simp [hne]
      linarith [le_abs_self (g A)]
    let X : Matrix (Fin n) (Fin n) ℝ := ((1 : ℝ) / 2) • (W + Wᵀ)
    have hX_herm : X.IsHermitian := by
      ext i j
      simp [X, Matrix.conjTranspose_apply, Matrix.transpose_apply, add_comm]
    have hX_diag : ∀ i : Fin n, X i i = 0 := by
      intro i
      simp [X, Matrix.transpose_apply, hW_diag i]
    have hX_sym_pair : ∀ Y : Matrix (Fin n) (Fin n) ℝ, Y.IsHermitian →
        ∑ i : Fin n, ∑ j : Fin n, X i j * Y i j = g Y := by
      intro Y hY
      rw [hg_eq Y]
      have hYsym : ∀ i j : Fin n, Y j i = Y i j := by
        intro i j
        have h := congr_fun (congr_fun hY j) i
        simpa [Matrix.conjTranspose_apply] using h.symm
      have hWT : ∑ i : Fin n, ∑ j : Fin n, W j i * Y i j =
          ∑ i : Fin n, ∑ j : Fin n, W i j * Y i j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hYsym j i]
      have hsum : ∑ i : Fin n, ∑ j : Fin n, X i j * Y i j =
          ((1 : ℝ) / 2) * (∑ i : Fin n, ∑ j : Fin n, W i j * Y i j) +
          ((1 : ℝ) / 2) * (∑ i : Fin n, ∑ j : Fin n, W j i * Y i j) := by
        simp only [X, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hsum, hWT]; ring
    -- Construct symmetric E with ‖E‖ ≤ r and ⟨X, E⟩ = r * ∑ |λ_k|
    set U : Matrix (Fin n) (Fin n) ℝ := (hX_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    have hU1 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hX_herm.eigenvectorUnitary
    have hU2 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hX_herm.eigenvectorUnitary
    let s : Fin n → ℝ := fun k => if 0 ≤ hX_herm.eigenvalues k then r else -r
    let E : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal s * Uᴴ
    have hE_herm : E.IsHermitian := by
      change (U * Matrix.diagonal s * Uᴴ)ᴴ = U * Matrix.diagonal s * Uᴴ
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hE_norm : ‖E‖ ≤ r := by
      rw [show E = U * Matrix.diagonal s * Uᴴ from rfl,
        norm_unitary_conj U (Matrix.diagonal s) hU1 hU2, Matrix.l2_opNorm_diagonal]
      rw [pi_norm_le_iff_of_nonneg hr_nonneg]
      intro k
      by_cases hk : 0 ≤ hX_herm.eigenvalues k <;> simp [s, hk, abs_of_nonneg hr_nonneg]
    have hE_mem : E ∈ K := ⟨0, by simpa using hE_norm⟩
    have hXE : ∑ i : Fin n, ∑ j : Fin n, X i j * E i j =
        r * ∑ k : Fin n, |hX_herm.eigenvalues k| := by
      have htr : ∑ i : Fin n, ∑ j : Fin n, X i j * E i j = (X * E).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hEij : E j i = E i j := by
          have h := congr_fun (congr_fun hE_herm j) i
          simpa [Matrix.conjTranspose_apply] using h.symm
        rw [hEij]
      rw [htr]
      have hspec : X = U * Matrix.diagonal hX_herm.eigenvalues * Uᴴ := by
        have h := hX_herm.spectral_theorem
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
      have hprod : X * E = U * Matrix.diagonal (fun k => hX_herm.eigenvalues k * s k) * Uᴴ := by
        conv_lhs => rw [hspec]
        dsimp only [E]
        calc
          U * Matrix.diagonal hX_herm.eigenvalues * Uᴴ * (U * Matrix.diagonal s * Uᴴ)
              = U * Matrix.diagonal hX_herm.eigenvalues * (Uᴴ * U) * Matrix.diagonal s * Uᴴ := by
                  simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal hX_herm.eigenvalues * Matrix.diagonal s) * Uᴴ := by
                  rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun k => hX_herm.eigenvalues k * s k) * Uᴴ := by
                  rw [Matrix.diagonal_mul_diagonal]
      rw [hprod, Matrix.trace_mul_cycle, hU1, Matrix.one_mul, Matrix.trace_diagonal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : 0 ≤ hX_herm.eigenvalues k
      · simp [s, hk, abs_of_nonneg hk, mul_comm]
      · push_neg at hk
        simp [s, not_le.mpr hk, abs_of_neg hk]; ring
    have hXA_le : ∑ i : Fin n, ∑ j : Fin n, X i j * A i j ≤
        M * ∑ i : Fin n, ∑ j : Fin n, |X i j| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp [hX_diag i]
      · calc
          X i j * A i j ≤ |X i j * A i j| := le_abs_self _
          _ = |X i j| * |A i j| := abs_mul _ _
          _ ≤ |X i j| * M := by gcongr; exact abs_le_maxOffDiagonal A hij
          _ = M * |X i j| := mul_comm _ _
    have htn := trace_norm_lower_bound hX_herm hX_diag
    have h1 : r * ∑ k : Fin n, |hX_herm.eigenvalues k| < g A := by
      rw [← hXE, hX_sym_pair E hE_herm]
      exact hg_lt E hE_mem
    have h2 : g A ≤ r * ∑ k : Fin n, |hX_herm.eigenvalues k| := by
      rw [← hX_sym_pair A hA]
      calc
        ∑ i : Fin n, ∑ j : Fin n, X i j * A i j
            ≤ M * ∑ i : Fin n, ∑ j : Fin n, |X i j| := hXA_le
        _ ≤ M * (((n : ℝ) / 2) * ∑ k : Fin n, |hX_herm.eigenvalues k|) := by gcongr
        _ = r * ∑ k : Fin n, |hX_herm.eigenvalues k| := by dsimp only [r]; ring
    linarith
  obtain ⟨d, hd⟩ := hA_mem
  unfold diagonalDistance
  have hbdd : BddBelow (Set.range fun d : Fin n → ℝ => ‖A - Matrix.diagonal d‖) :=
    ⟨0, by rintro _ ⟨d, rfl⟩; exact norm_nonneg _⟩
  exact le_trans (csInf_le hbdd ⟨d, rfl⟩) hd

private def permMat {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = σ j then 1 else 0

private lemma permMat_conj_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ) :
    (permMat σ)ᵀ * M * permMat σ = Matrix.of (fun u v => M (σ u) (σ v)) := by
  ext u v
  simp [permMat, Matrix.mul_apply, Matrix.transpose_apply]

private lemma permMat_isUnitary {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permMat σ)ᴴ * permMat σ = 1 ∧ permMat σ * (permMat σ)ᴴ = 1 := by
  constructor
  · ext i j
    simp [permMat, Matrix.mul_apply, Matrix.one_apply, σ.injective.eq_iff, eq_comm]
  · ext i j
    simp only [permMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      star_trivial, Matrix.one_apply]
    have : (∑ x : Fin n, (if i = σ x then (1 : ℝ) else 0) * (if j = σ x then 1 else 0)) =
        if i = j then 1 else 0 := by
      rw [Finset.sum_eq_single (σ⁻¹ i)]
      · simp [eq_comm]
      · intro x _ hx
        have hne : i ≠ σ x := fun h => hx ((Equiv.symm_apply_eq σ).mpr h).symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact this

private lemma part3 {n : ℕ} (hn : 1 < n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (htrans : TransitiveSymmetry A) :
    diagonalDistance A = spectralDiameter hA / 2 := by
  have : NeZero n := ⟨by omega⟩
  have hne : (Set.range hA.eigenvalues).Nonempty :=
    ⟨hA.eigenvalues ⟨0, NeZero.pos n⟩, ⟨⟨0, NeZero.pos n⟩, rfl⟩⟩
  have hfin : (Set.range hA.eigenvalues).Finite := Set.finite_range _
  set lmax : ℝ := sSup (Set.range hA.eigenvalues)
  set lmin : ℝ := sInf (Set.range hA.eigenvalues)
  have hlmax_ge : ∀ k : Fin n, hA.eigenvalues k ≤ lmax :=
    fun k => le_csSup hfin.bddAbove ⟨k, rfl⟩
  have hlmin_le : ∀ k : Fin n, lmin ≤ hA.eigenvalues k :=
    fun k => csInf_le hfin.bddBelow ⟨k, rfl⟩
  have hdiam_nonneg : 0 ≤ lmax - lmin := by
    have h0 := hlmax_ge ⟨0, NeZero.pos n⟩
    have h1 := hlmin_le ⟨0, NeZero.pos n⟩
    linarith
  have hbdd : BddBelow (Set.range fun d : Fin n → ℝ => ‖A - Matrix.diagonal d‖) :=
    ⟨0, by rintro _ ⟨d, rfl⟩; exact norm_nonneg _⟩
  refine le_antisymm ?_ ?_
  · -- Upper bound: choose constant diagonal c = (lmax + lmin) / 2
    let c : ℝ := (lmax + lmin) / 2
    refine le_trans (csInf_le hbdd ⟨fun _ => c, rfl⟩) ?_
    dsimp only
    rw [norm_hermitian_sub_scalar hA c]
    rw [pi_norm_le_iff_of_nonneg (by unfold spectralDiameter; linarith)]
    intro k
    rw [Real.norm_eq_abs, abs_le]
    unfold spectralDiameter
    have h1 := hlmin_le k
    have h2 := hlmax_ge k
    dsimp only [c, lmax, lmin] at *
    constructor <;> linarith
  · -- Lower bound: average over the symmetry group G of A
    classical
    refine le_csInf ⟨‖A - Matrix.diagonal 0‖, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨d, rfl⟩
    let G : Finset (Equiv.Perm (Fin n)) :=
      Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ u v : Fin n, A (σ u) (σ v) = A u v)
    have h1_mem : (1 : Equiv.Perm (Fin n)) ∈ G := by
      simp [G]
    have hG_pos : (0 : ℝ) < (G.card : ℝ) := by
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, h1_mem⟩)
    let dbar : Fin n → ℝ := fun i => (G.card : ℝ)⁻¹ * ∑ σ ∈ G, d (σ i)
    have hdbar_const : ∀ i j : Fin n, dbar i = dbar j := by
      intro i j
      obtain ⟨τ, hτij, hτA⟩ := htrans i j
      have hτ_mem : ∀ σ ∈ G, σ * τ ∈ G := by
        intro σ hσ
        rw [Finset.mem_filter] at hσ ⊢
        refine ⟨Finset.mem_univ _, fun u v => ?_⟩
        simp only [Equiv.Perm.mul_apply]
        rw [hσ.2, hτA]
      have hsum_eq : ∑ σ ∈ G, d (σ i) = ∑ σ ∈ G, d (σ j) := by
        refine Finset.sum_bij (fun σ _ => σ * τ⁻¹) ?_ ?_ ?_ ?_
        · intro σ hσ
          rw [Finset.mem_filter] at hσ ⊢
          refine ⟨Finset.mem_univ _, fun u v => ?_⟩
          simp only [Equiv.Perm.mul_apply]
          have hτinv : ∀ a b : Fin n, A (τ⁻¹ a) (τ⁻¹ b) = A a b := by
            intro a b
            have := hτA (τ⁻¹ a) (τ⁻¹ b)
            simpa using this.symm
          rw [hσ.2, hτinv]
        · intro σ1 _ σ2 _ h
          exact mul_right_cancel h
        · intro σ hσ
          refine ⟨σ * τ, hτ_mem σ hσ, by simp [mul_assoc]⟩
        · intro σ _
          have : (σ * τ⁻¹) j = σ i := by
            simp only [Equiv.Perm.mul_apply]
            congr 1
            exact (Equiv.symm_apply_eq τ).mpr hτij.symm
          rw [this]
      simp only [dbar, hsum_eq]
    let c : ℝ := dbar ⟨0, NeZero.pos n⟩
    have hdbar_eq : dbar = fun _ => c := funext fun i => hdbar_const i ⟨0, NeZero.pos n⟩
    have hmat_avg : A - Matrix.diagonal dbar =
        (G.card : ℝ)⁻¹ • ∑ σ ∈ G, (A - Matrix.diagonal (fun i => d (σ i))) := by
      ext u v
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub,
        inv_mul_cancel_left₀ (ne_of_gt hG_pos)]
      by_cases huv : u = v
      · subst huv
        simp [dbar, Matrix.diagonal_apply]
      · simp [Matrix.diagonal_apply, huv]
    have hnorm_le : ‖A - Matrix.diagonal (fun _ => c)‖ ≤ ‖A - Matrix.diagonal d‖ := by
      rw [← hdbar_eq, hmat_avg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hG_pos))]
      calc
        (G.card : ℝ)⁻¹ * ‖∑ σ ∈ G, (A - Matrix.diagonal (fun i => d (σ i)))‖
            ≤ (G.card : ℝ)⁻¹ * ∑ σ ∈ G, ‖A - Matrix.diagonal (fun i => d (σ i))‖ := by
              gcongr; exact norm_sum_le _ _
        _ = (G.card : ℝ)⁻¹ * ∑ σ ∈ G, ‖A - Matrix.diagonal d‖ := by
              congr 1
              refine Finset.sum_congr rfl fun σ hσ => ?_
              have hσA : ∀ u v : Fin n, A (σ u) (σ v) = A u v :=
                (Finset.mem_filter.mp hσ).2
              have hconj : (permMat σ)ᵀ * (A - Matrix.diagonal d) * permMat σ =
                  A - Matrix.diagonal (fun i => d (σ i)) := by
                rw [permMat_conj_eq]
                ext u v
                by_cases huv : u = v
                · subst huv; simp [hσA u u, Matrix.diagonal_apply]
                · simp [hσA u v, Matrix.diagonal_apply, huv]
              have hu := permMat_isUnitary σ
              have hT : (permMat σ)ᵀ = (permMat σ)ᴴ := rfl
              rw [← hconj, hT]
              have h1 := norm_unitary_conj (permMat σ)ᴴ (A - Matrix.diagonal d)
                (by simpa using hu.2) (by simpa using hu.1)
              simpa using h1
        _ = ‖A - Matrix.diagonal d‖ := by
              rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ (ne_of_gt hG_pos)]
    -- Now bound ‖A - cI‖ ≥ (lmax - lmin) / 2
    have hsc_lb : spectralDiameter hA / 2 ≤ ‖A - Matrix.diagonal (fun _ => c)‖ := by
      rw [norm_hermitian_sub_scalar hA c]
      obtain ⟨kmax, _, hkmax_ge⟩ :=
        Finset.exists_max_image Finset.univ hA.eigenvalues Finset.univ_nonempty
      obtain ⟨kmin, _, hkmin_le⟩ :=
        Finset.exists_min_image Finset.univ hA.eigenvalues Finset.univ_nonempty
      have hkmax : hA.eigenvalues kmax = lmax :=
        le_antisymm (hlmax_ge kmax) (csSup_le hne (by rintro _ ⟨j, rfl⟩; exact hkmax_ge j (Finset.mem_univ j)))
      have hkmin : hA.eigenvalues kmin = lmin :=
        le_antisymm (le_csInf hne (by rintro _ ⟨j, rfl⟩; exact hkmin_le j (Finset.mem_univ j))) (hlmin_le kmin)
      have h1 : |hA.eigenvalues kmax - c| ≤ ‖fun k : Fin n => hA.eigenvalues k - c‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun k : Fin n => hA.eigenvalues k - c) kmax
      have h2 : |hA.eigenvalues kmin - c| ≤ ‖fun k : Fin n => hA.eigenvalues k - c‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun k : Fin n => hA.eigenvalues k - c) kmin
      rw [hkmax] at h1
      rw [hkmin] at h2
      unfold spectralDiameter
      have ha1 := (abs_le.mp h1).2
      have ha2 := (abs_le.mp h2).1
      dsimp only [lmax, lmin] at *
      linarith
    exact le_trans hsc_lb hnorm_le

private lemma quad_form_eigenvalues {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (v : Fin n → ℝ) :
    ∑ i : Fin n, v i * (A *ᵥ v) i =
      ∑ k : Fin n, hA.eigenvalues k *
        (∑ i : Fin n, (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i k * v i) ^ 2 ∧
    ∑ i : Fin n, (v i) ^ 2 =
      ∑ k : Fin n,
        (∑ i : Fin n, (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i k * v i) ^ 2 := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU2 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᴴ := by
    have h := hA.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
  constructor
  · calc
      ∑ i : Fin n, v i * (A *ᵥ v) i
          = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
              hA.eigenvalues k * (U i k * v i) * (U j k * v j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            conv_lhs => rw [hspec]
            rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
              star_trivial, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hkj : k = k
            · simp [mul_comm, mul_left_comm, mul_assoc]
            · exact absurd rfl hkj
      _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            hA.eigenvalues k * (U i k * v i) * (U j k * v j) := by
            conv_lhs =>
              arg 2; ext i
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
      _ = ∑ k : Fin n, hA.eigenvalues k * (∑ i : Fin n, U i k * v i) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
  · calc
      ∑ i : Fin n, (v i) ^ 2
          = ∑ i : Fin n, ∑ j : Fin n, v i * (1 : Matrix (Fin n) (Fin n) ℝ) i j * v j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · simp [sq]
            · intro j _ hji; simp [hji.symm]
            · intro hi; exact absurd (Finset.mem_univ i) hi
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (U i k * v i) * (U j k * v j) := by
            rw [← hU2]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
              Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
      _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, (U i k * v i) * (U j k * v j) := by
            conv_lhs =>
              arg 2; ext i
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
      _ = ∑ k : Fin n, (∑ i : Fin n, U i k * v i) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [sq, Finset.sum_mul_sum]

private lemma part2 {n : ℕ} (hn : 1 < n) :
    diagonalDistance (fun i j : Fin n => if i = j then (0 : ℝ) else 1) = (n : ℝ) / 2 := by
  have : NeZero n := ⟨by omega⟩
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j => if i = j then 0 else 1
  have hA : A.IsHermitian := by
    change Aᴴ = A
    ext i j
    rw [Matrix.conjTranspose_apply]
    simp [A, eq_comm]
  have htrans : TransitiveSymmetry A := by
    intro i j
    refine ⟨Equiv.swap i j, Equiv.swap_apply_left i j, fun u v => ?_⟩
    by_cases huv : u = v
    · subst huv; simp [A]
    · have hne : Equiv.swap i j u ≠ Equiv.swap i j v := fun h => huv ((Equiv.swap i j).injective h)
      simp [A, huv, hne]
  rw [part3 hn A hA htrans]
  suffices hdiam : spectralDiameter hA = (n : ℝ) by rw [hdiam]
  have hquad_A : ∀ v : Fin n → ℝ,
      ∑ i : Fin n, v i * (A *ᵥ v) i = (∑ i : Fin n, v i) ^ 2 - ∑ i : Fin n, (v i) ^ 2 := by
    intro v
    have h1 : ∑ i : Fin n, v i * (A *ᵥ v) i =
        ∑ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℝ) else v i * v j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j <;> simp [A, hij]
    rw [h1, sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∑ j : Fin n, v i * v j - v i ^ 2 =
        ∑ j : Fin n, (if i = j then (0 : ℝ) else v i * v j) := by
      have hsplit : ∑ j : Fin n, v i * v j =
          v i * v i + ∑ j ∈ Finset.univ.erase i, v i * v j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hsplit2 : ∑ j : Fin n, (if i = j then (0 : ℝ) else v i * v j) =
          0 + ∑ j ∈ Finset.univ.erase i, (if i = j then (0 : ℝ) else v i * v j) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp
      rw [hsplit, hsplit2, zero_add, sq, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [hne.symm]
    exact this.symm
  have heig_bounds : ∀ k : Fin n, (-1 : ℝ) ≤ hA.eigenvalues k ∧ hA.eigenvalues k ≤ (n : ℝ) - 1 := by
    intro k
    let v : Fin n → ℝ := fun i => (hA.eigenvectorBasis k) i
    have hv_norm : ∑ i : Fin n, (v i) ^ 2 = 1 := by
      have h := hA.eigenvectorBasis.orthonormal.1 k
      rw [EuclideanSpace.norm_eq] at h
      have hsq : Real.sqrt (∑ i : Fin n, ‖(hA.eigenvectorBasis k) i‖ ^ 2) ^ 2 = 1 ^ 2 := by
        rw [h]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at hsq
      simpa [v, Real.norm_eq_abs, sq_abs] using hsq
    have hv_eig : ∑ i : Fin n, v i * (A *ᵥ v) i = hA.eigenvalues k := by
      have h := hA.eigenvalues_eq k
      simpa [v, dotProduct, mul_comm] using h.symm
    have hq := hquad_A v
    rw [hv_eig, hv_norm] at hq
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun _ : Fin n => (1 : ℝ)) (g := v)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hv_norm] at hcs
    constructor <;> nlinarith [sq_nonneg (∑ i : Fin n, v i)]
  have hex_max : ∃ k : Fin n, hA.eigenvalues k = (n : ℝ) - 1 := by
    let v : Fin n → ℝ := fun _ => 1
    obtain ⟨h1, h2⟩ := quad_form_eigenvalues hA v
    have hv_sum : ∑ i : Fin n, (v i) ^ 2 = (n : ℝ) := by simp [v]
    have hv_quad : ∑ i : Fin n, v i * (A *ᵥ v) i = ((n : ℝ) - 1) * (n : ℝ) := by
      rw [hquad_A v]
      simp only [v, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        one_pow]
      ring
    have hzero : ∑ k : Fin n, (((n : ℝ) - 1) - hA.eigenvalues k) *
        (∑ i : Fin n, (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i k * v i) ^ 2 = 0 := by
      have : ∑ k : Fin n, (((n : ℝ) - 1) - hA.eigenvalues k) *
          (∑ i : Fin n, (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i k * v i) ^ 2 =
          ((n : ℝ) - 1) * (∑ k : Fin n,
            (∑ i : Fin n, (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i k * v i) ^ 2) -
          (∑ k : Fin n, hA.eigenvalues k *
            (∑ i : Fin n, (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i k * v i) ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [this, ← h1, ← h2, hv_sum, hv_quad, sub_self]
    have hpos : 0 < ∑ k : Fin n,
        (∑ i : Fin n, (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i k * v i) ^ 2 := by
      rw [← h2, hv_sum]; positivity
    have hex : ∃ k : Fin n,
        (∑ i : Fin n, (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i k * v i) ^ 2 ≠ 0 := by
      by_contra hall
      push_neg at hall
      have : ∑ k : Fin n,
          (∑ i : Fin n, (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i k * v i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun k _ => hall k
      linarith
    obtain ⟨k, hk⟩ := hex
    have hterm : (((n : ℝ) - 1) - hA.eigenvalues k) *
        (∑ i : Fin n, (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i k * v i) ^ 2 = 0 := by
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        mul_nonneg (sub_nonneg.mpr (heig_bounds j).2) (sq_nonneg _))).mp hzero
      exact hall0 k (Finset.mem_univ k)
    rcases mul_eq_zero.mp hterm with h | h
    · exact ⟨k, by linarith⟩
    · exact absurd h hk
  have hex_min : ∃ k : Fin n, hA.eigenvalues k = -1 := by
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, hn⟩
    have hi01 : i0 ≠ i1 := by
      intro h
      have hv := congr_arg Fin.val h
      dsimp only [i0, i1] at hv
      omega
    let w : Fin n → ℝ := fun i => if i = i0 then 1 else if i = i1 then -1 else 0
    obtain ⟨h1, h2⟩ := quad_form_eigenvalues hA w
    have hw_sum0 : ∑ i : Fin n, w i = 0 := by
      have hsplit : ∑ i : Fin n, w i = w i0 + ∑ i ∈ Finset.univ.erase i0, w i :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
      rw [hsplit]
      have hsplit2 : ∑ i ∈ Finset.univ.erase i0, w i =
          w i1 + ∑ i ∈ (Finset.univ.erase i0).erase i1, w i :=
        (Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)).symm
      rw [hsplit2]
      have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, w i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hne1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
        have hne0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [w, hne0, hne1]
      rw [hrest]
      simp [w, hi01.symm]
    have hw_sq : ∑ i : Fin n, (w i) ^ 2 = 2 := by
      have hsplit : ∑ i : Fin n, (w i) ^ 2 = (w i0) ^ 2 + ∑ i ∈ Finset.univ.erase i0, (w i) ^ 2 :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
      rw [hsplit]
      have hsplit2 : ∑ i ∈ Finset.univ.erase i0, (w i) ^ 2 =
          (w i1) ^ 2 + ∑ i ∈ (Finset.univ.erase i0).erase i1, (w i) ^ 2 :=
        (Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)).symm
      rw [hsplit2]
      have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, (w i) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hne1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
        have hne0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [w, hne0, hne1]
      rw [hrest]
      simp [w, hi01.symm]
      norm_num
    have hw_quad : ∑ i : Fin n, w i * (A *ᵥ w) i = -2 := by
      rw [hquad_A w, hw_sum0, hw_sq]; norm_num
    have hzero : ∑ k : Fin n, (hA.eigenvalues k - (-1)) *
        (∑ i : Fin n, (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i k * w i) ^ 2 = 0 := by
      have : ∑ k : Fin n, (hA.eigenvalues k - (-1)) *
          (∑ i : Fin n, (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i k * w i) ^ 2 =
          (∑ k : Fin n, hA.eigenvalues k *
            (∑ i : Fin n, (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i k * w i) ^ 2) +
          (∑ k : Fin n,
            (∑ i : Fin n, (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i k * w i) ^ 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [this, ← h1, ← h2, hw_quad, hw_sq]; norm_num
    have hex : ∃ k : Fin n,
        (∑ i : Fin n, (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i k * w i) ^ 2 ≠ 0 := by
      by_contra hall
      push_neg at hall
      have : ∑ k : Fin n,
          (∑ i : Fin n, (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i k * w i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun k _ => hall k
      linarith
    obtain ⟨k, hk⟩ := hex
    have hterm : (hA.eigenvalues k - (-1)) *
        (∑ i : Fin n, (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i k * w i) ^ 2 = 0 := by
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        mul_nonneg (sub_nonneg.mpr (heig_bounds j).1) (sq_nonneg _))).mp hzero
      exact hall0 k (Finset.mem_univ k)
    rcases mul_eq_zero.mp hterm with h | h
    · exact ⟨k, by linarith⟩
    · exact absurd h hk
  have hfin : (Set.range hA.eigenvalues).Finite := Set.finite_range _
  have hsup : sSup (Set.range hA.eigenvalues) = (n : ℝ) - 1 := by
    obtain ⟨k, hk⟩ := hex_max
    refine le_antisymm ?_ ?_
    · exact csSup_le ⟨hA.eigenvalues k, ⟨k, rfl⟩⟩ (by rintro _ ⟨j, rfl⟩; exact (heig_bounds j).2)
    · rw [← hk]; exact le_csSup hfin.bddAbove ⟨k, rfl⟩
  have hinf : sInf (Set.range hA.eigenvalues) = -1 := by
    obtain ⟨k, hk⟩ := hex_min
    refine le_antisymm ?_ ?_
    · rw [← hk]; exact csInf_le hfin.bddBelow ⟨k, rfl⟩
    · exact le_csInf ⟨hA.eigenvalues k, ⟨k, rfl⟩⟩ (by rintro _ ⟨j, rfl⟩; exact (heig_bounds j).1)
  unfold spectralDiameter
  rw [hsup, hinf]
  ring

end OMA.Proof_mo_457111

theorem OMA.solution : type_of% @OMA.S_mo_457111.main := by
  intro n hn
  exact ⟨OMA.Proof_mo_457111.part1 hn,
    OMA.Proof_mo_457111.part2 hn,
    OMA.Proof_mo_457111.part3 hn⟩
