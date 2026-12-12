import OMAStatements.S_oeis_a377251
namespace Proof_S_oeis_a377251

open PowerSeries

private noncomputable def F : PowerSeries ℚ := 1 + X

private noncomputable def U : PowerSeries ℚ := F⁻¹

private noncomputable def g : PowerSeries ℚ := -X * U

private lemma q0 : constantCoeff F = 1 := by
  simp [F]

private lemma q1 : constantCoeff U = 1 := by
  simp [U, constantCoeff_inv, q0]

private lemma q2 : constantCoeff g = 0 := by
  simp [g]

private lemma q3 : F * U = 1 :=
  PowerSeries.mul_inv_cancel F (by simp [q0])

private lemma q4 : U * F = 1 := by
  rw [mul_comm, q3]

private lemma q5 : HasSubst g :=
  HasSubst.of_constantCoeff_zero' q2

private noncomputable def s : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ :=
  substAlgHom q5

private lemma q6 (B : PowerSeries ℚ) : s B = subst g B := by
  change substAlgHom q5 B = subst g B
  rw [coe_substAlgHom]

private lemma s_X : s X = g :=
  substAlgHom_X q5

private lemma s_C (a : ℚ) : s (C a) = C a := by
  rw [q6, subst_C]
  rfl

private lemma s_F : s F = U := by
  change s (1 + X) = U
  rw [map_add, map_one, s_X]
  calc
    1 + g = F * U - X * U := by rw [q3]; simp [g, sub_eq_add_neg]
    _ = U := by unfold F; ring

private lemma s_U : s U = F := by
  have h := congrArg (fun B => s B) q3
  simp only [map_mul, s_F, map_one] at h
  calc
    s U = (F * U) * s U := by rw [q3, one_mul]
    _ = F := by rw [mul_assoc, h, mul_one]

private lemma s_g : s g = X := by
  unfold g
  rw [map_mul, map_neg, s_X, s_U]
  change -(-X * U) * F = X
  simp only [neg_mul, neg_neg]
  rw [mul_assoc, q4, mul_one]

private lemma s_s (B : PowerSeries ℚ) : s (s B) = B := by
  have hg : subst g g = X := (q6 g).symm.trans s_g
  rw [q6, q6, subst_comp_subst_apply q5 q5, hg, X_subst]

private lemma q7 (B : PowerSeries ℚ) : constantCoeff (s B) = constantCoeff B := by
  have h := congrArg (fun Q => constantCoeff (s Q)) (sub_const_eq_X_mul_shift B)
  simp only [map_sub, map_mul, s_C, s_X, q2, zero_mul, constantCoeff_C] at h
  exact sub_eq_zero.mp h

private noncomputable def q8 (d : ℕ) (B : PowerSeries ℚ) : PowerSeries ℚ :=
  F ^ d * s B

private lemma q9 (d : ℕ) (B D : PowerSeries ℚ) :
    q8 d (B + D) = q8 d B + q8 d D := by
  simp [q8, mul_add]

private lemma qa (d : ℕ) (B D : PowerSeries ℚ) :
    q8 d (B - D) = q8 d B - q8 d D := by
  simp [q8, mul_sub]

private lemma qb (d e : ℕ) (B D : PowerSeries ℚ) :
    q8 (d + e) (B * D) = q8 d B * q8 e D := by
  simp only [q8, pow_add, map_mul]
  ac_rfl

private lemma qc (d n : ℕ) (B : PowerSeries ℚ) :
    q8 (d * n) (B ^ n) = q8 d B ^ n := by
  rw [q8, pow_mul, map_pow, ← mul_pow, q8]

private lemma qd (d : ℕ) (B : PowerSeries ℚ) :
    q8 d (q8 d B) = B := by
  simp only [q8, map_mul, map_pow, s_F, s_s]
  rw [← mul_assoc, ← mul_pow, q3, one_pow, one_mul]

private lemma qe : q8 2 F = F := by
  rw [q8, s_F, pow_two, mul_assoc, q3, mul_one]

private lemma qf (d : ℕ) (B : PowerSeries ℚ) :
    constantCoeff (q8 d B) = constantCoeff B := by
  simp [q8, q0, q7]

private lemma g_pow (i : ℕ) :
    g ^ i = X ^ i * (C ((-1 : ℚ) ^ i) * U ^ i) := by
  have hg : g = X * (C (-1) * U) := by simp [g, C]
  rw [hg, mul_pow, mul_pow, map_pow]

private lemma qg (d i : ℕ) (B : PowerSeries ℚ) :
    q8 d (X ^ i * B) =
      X ^ i * (C ((-1 : ℚ) ^ i) * (F ^ d * U ^ i * s B)) := by
  simp only [q8, map_mul, map_pow, s_X, g_pow]
  ac_rfl

private lemma qh (d i : ℕ) (B : PowerSeries ℚ) :
    coeff i (q8 d (X ^ i * B)) = (-1 : ℚ) ^ i * constantCoeff B := by
  rw [qg, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
  simp [q0, q1, q7]

private lemma qi {d i : ℕ} (h : i ≤ d) : F ^ d * U ^ i = F ^ (d - i) := by
  conv_lhs => rw [← Nat.sub_add_cancel h, pow_add]
  rw [mul_assoc, ← mul_pow, q3, one_pow, mul_one]

private lemma qj (d i : ℕ) : coeff i (F ^ d) = (d.choose i : ℚ) := by
  have h : (((1 + Polynomial.X : Polynomial ℚ) ^ d : Polynomial ℚ) : PowerSeries ℚ) =
      F ^ d := by simp [F]
  rw [← h, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

private lemma qk (d i : ℕ) (h : i ≤ d) (a : ℚ) :
    coeff (d + 1) (q8 d (monomial i a)) = 0 := by
  rw [monomial_eq_C_mul_X_pow, mul_comm, qg, qi h, s_C]
  rw [coeff_X_pow_mul', if_pos (by omega), coeff_C_mul, coeff_mul_C, qj]
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, mul_zero]

private lemma ql (d j : ℕ) (h : j ≤ d + 1) (B : PowerSeries ℚ) :
    coeff (d + 1) (q8 d (trunc j B : PowerSeries ℚ)) = 0 := by
  induction j with
  | zero => simp [q8]
  | succ j ih =>
    rw [trunc_succ, Polynomial.coe_add, Polynomial.coe_monomial, q9, map_add,
      ih (by omega), qk d j (by omega), add_zero]

private lemma qm (d : ℕ) (B : PowerSeries ℚ) :
    coeff (d + 1) (q8 d B) = (-1 : ℚ) ^ (d + 1) * coeff (d + 1) B := by
  conv_lhs => rw [eq_X_pow_mul_shift_add_trunc (d + 1) B]
  rw [q9, map_add, ql d (d + 1) le_rfl, add_zero, qh]
  simp

private lemma qn (m : ℕ) (B : PowerSeries ℚ) :
    coeff m (X ^ m * B) = constantCoeff B := by
  rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply]

private lemma qo (A : PowerSeries ℚ)
    (ha0 : constantCoeff A = 1) (ha1 : coeff 1 A = 1) :
    coeff 1 (q8 2 A) = 1 := by
  have h : (X : PowerSeries ℚ) ^ 2 ∣ A - F := X_pow_dvd_iff.mpr (by
    intro i hi
    interval_cases i <;> simp [F, ha0, ha1, coeff_one])
  obtain ⟨Q, hQ⟩ := h
  have hs := congrArg (q8 2) hQ
  rw [qa, qe, qg] at hs
  have hc := congrArg (fun B => coeff 1 B) hs
  simpa [coeff_X_pow_mul', F, coeff_one, sub_eq_zero] using hc

private lemma qp {A B Q : PowerSeries ℚ} {m : ℕ}
    (h : A - B = X ^ m * Q) (ha : constantCoeff A = 1) (hb : constantCoeff B = 1)
    (n : ℕ) :
    ∃ R : PowerSeries ℚ, A ^ n - B ^ n = X ^ m * R ∧
      constantCoeff R = (n : ℚ) * constantCoeff Q := by
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨R, hR, hc⟩ := ih
    refine ⟨A * R + Q * B ^ n, ?_, ?_⟩
    · calc
        A ^ (n + 1) - B ^ (n + 1) =
            A * (A ^ n - B ^ n) + (A - B) * B ^ n := by
          rw [pow_succ', pow_succ']
          ring
        _ = _ := by rw [hR, h]; ring
    · simp only [map_add, map_mul, map_pow, ha, hb, hc, one_mul, one_pow, mul_one,
        Nat.cast_succ]
      ring

private lemma qq (A : PowerSeries ℚ)
    (ha0 : constantCoeff A = 1) (ha1 : coeff 1 A = 1)
    (hvanish : ∀ n : ℕ, coeff (2 * n + 1) (A ^ n) = 0) :
    q8 2 A = A := by
  let B := q8 2 A
  have hb0 : constantCoeff B = 1 := (qf 2 A).trans ha0
  have hb1 : coeff 1 B = 1 := qo A ha0 ha1
  have hbvanish (n : ℕ) : coeff (2 * n + 1) (B ^ n) = 0 := by
    change coeff (2 * n + 1) (q8 2 A ^ n) = 0
    rw [← qc, qm, hvanish, mul_zero]
  have hanti : q8 2 (A - B) = -(A - B) := by
    simp only [qa, B, qd]
    abel
  change B = A
  symm
  apply PowerSeries.ext
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hdvd : (X : PowerSeries ℚ) ^ m ∣ A - B := X_pow_dvd_iff.mpr (by
      intro i hi
      rw [map_sub, ih i hi, sub_self])
    obtain ⟨Q, hQ⟩ := hdvd
    have hc : coeff m (A - B) = constantCoeff Q := by rw [hQ, qn]
    apply sub_eq_zero.mp
    rw [← map_sub, hc]
    rcases Nat.even_or_odd m with he | ⟨n, rfl⟩
    · have hs : coeff m (q8 2 (A - B)) = constantCoeff Q := by
        rw [hQ, qh, he.neg_one_pow, one_mul]
      rw [hanti, map_neg, hc] at hs
      linarith
    · by_cases hn : n = 0
      · subst n
        exact hc.symm.trans (by simp [ha1, hb1])
      · obtain ⟨R, hR, hRc⟩ := qp hQ ha0 hb0 n
        have hz : coeff (2 * n + 1) (A ^ n - B ^ n) = 0 := by
          rw [map_sub, hvanish, hbvanish, sub_zero]
        rw [hR, qn, hRc] at hz
        exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hn)

private lemma qr (A : PowerSeries ℚ)
    (ha0 : constantCoeff A = 1) (ha1 : coeff 1 A = 1)
    (hvanish : ∀ n : ℕ, coeff (2 * n + 1) (A ^ n) = 0) :
    (∀ n : ℕ, coeff (2 * n + 2) (A ^ n) = -coeff (2 * n + 3) (A ^ n)) ∧
    (∀ n k : ℕ, coeff (2 * n + 2 * k + 1) ((1 + X) ^ k * A ^ n) = 0) := by
  have hfix := qq A ha0 ha1 hvanish
  have hv (n k : ℕ) : coeff (2 * n + 2 * k + 1) (F ^ k * A ^ n) = 0 := by
    have h : q8 (2 * n + 2 * k) (F ^ k * A ^ n) = F ^ k * A ^ n := by
      rw [add_comm (2 * n) (2 * k), qb, qc, qc,
        qe, hfix]
    have hc := qm (2 * n + 2 * k) (F ^ k * A ^ n)
    have he : Even (2 * n + 2 * k) := ⟨n + k, by omega⟩
    rw [h, pow_succ, he.neg_one_pow] at hc
    linarith
  refine ⟨?_, hv⟩
  intro n
  have hk := hv n 1
  change coeff (2 * n + 2 + 1) (F ^ 1 * A ^ n) = 0 at hk
  rw [pow_one, F, add_mul, one_mul, map_add, coeff_succ_X_mul] at hk
  linarith

end Proof_S_oeis_a377251

theorem OMA.solution : type_of% @OMA.S_oeis_a377251.main := by
  intro A hA
  obtain ⟨h0, h1, _, hv⟩ := hA
  exact Proof_S_oeis_a377251.qr A
    (by simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0) h1 hv
