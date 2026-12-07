import OMAStatements.S_oeis_a188475
import Mathlib

noncomputable section
open scoped BigOperators Polynomial
open Finset
namespace OMA.S_oeis_a188475

private abbrev PS := PowerSeries ℚ
private abbrev PX := ℚ[X]
private abbrev Xs : PS := PowerSeries.X
private abbrev Xp : PX := Polynomial.X
private abbrev Cp := Polynomial.C (R := ℚ)
private abbrev cf := PowerSeries.coeff (R := ℚ)

private def C : PS := PowerSeries.catalanSeries.map (Nat.castRingHom ℚ)
private def F : PS := PowerSeries.mk q
private def T : PS := C ^ 2
private def M : PS := 1 + 2 * F

private lemma cEq : C ^ 2 * Xs + 1 = C := by
  simpa [C, Xs] using congrArg (PowerSeries.map (Nat.castRingHom ℚ)) PowerSeries.catalanSeries_sq_mul_X_add_one

private lemma c2 (f : PS) (n : ℕ) : cf n (2 * f) = 2 * cf n f := by rw [two_mul, map_add, two_mul]

private lemma tEq : T * (1 - 2 * Xs - Xs ^ 2 * T) = 1 := by
  have hx : Xs * C ^ 2 = C - 1 := by linear_combination cEq
  dsimp [T]; linear_combination -(1 + C + Xs * C ^ 2) * hx

private lemma tCf (n : ℕ) : cf n T = (catalan (n + 1) : ℚ) := by
  simpa [T, cf, Xs, PowerSeries.coeff_succ_mul_X, C] using congrArg (cf (n + 1)) cEq

private lemma sEq : F = Xs ^ 2 + 2 * Xs * F + 2 * Xs ^ 2 * F + Xs ^ 2 * (T * F) := by
  have cv (n : ℕ) : cf n (T * F) = ∑ k ∈ range (n + 1), (catalan (k + 1) : ℚ) * q (n - k) := by
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]; simp [tCf, F]
  have cF (k : ℕ) : cf k F = q k := by simp [F]
  have l1 (k : ℕ) : cf k (2 * Xs * F) = 2 * cf k (Xs * F) := by rw [mul_assoc, c2]
  have l2 (k : ℕ) : cf k (2 * Xs ^ 2 * F) = 2 * cf k (Xs ^ 2 * F) := by rw [mul_assoc, c2]
  ext n; rcases n with _ | _ | _ | n
  · simp [F, q]
  · simp [cf, Xs, map_add, l1, l2, PowerSeries.coeff_X_pow_mul', cF, q]
  · simp [cf, Xs, map_add, l1, l2, PowerSeries.coeff_X_pow_mul', cF, q, cv]
  · simp only [map_add, l1, l2, cF]
    rw [show n + 1 + 1 + 1 = n + 3 by omega, PowerSeries.coeff_X_pow, if_neg (by omega : n + 3 ≠ 2),
      show n + 3 = (n + 2) + 1 by omega, PowerSeries.coeff_succ_X_mul,
      show n + 2 + 1 = (n + 1) + 2 by omega, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_X_pow_mul,
      cv, sum_range_succ, sum_range_succ]
    simp [cF, q]

private lemma rEq : M * (1 - 2 * Xs ^ 2 * T) = 1 := by
  dsimp [M]; linear_combination 2 * T * sEq - 2 * F * tEq

private def β (n : ℕ) : ℚ := if n = 0 then 2 else 1

private def P : ℕ → PX
  | 0 => 1
  | 1 => Xp
  | n + 2 => (Xp - Cp 2) * P (n + 1) - Cp (β n) * P n

private def A : ℕ → PX
  | 0 => 1
  | 1 => 1
  | n + 2 => (1 - Cp 2 * Xp) * A (n + 1) - Cp (β n) * Xp ^ 2 * A n

private def Q : ℕ → PX
  | 0 => 0
  | 1 => 1
  | n + 2 => (1 - Cp 2 * Xp) * Q (n + 1) - Cp (β n) * Xp ^ 2 * Q n

private def E (n : ℕ) : PS := M * (A n : PS) - (Q n : PS)

private lemma eRec (n : ℕ) : E (n + 2) = (1 - 2 * Xs) * E (n + 1) - PowerSeries.C (β n) * Xs ^ 2 * E n := by
  have h2 : ((2 : PX) : PS) = 2 := by simpa only [map_ofNat] using Polynomial.coe_C (R := ℚ) 2
  simp only [E, A, Q, Cp, Xp, Xs, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_one,
    Polynomial.coe_X, Polynomial.coe_pow, Polynomial.coe_C, h2, map_ofNat]
  ring

private lemma e1 : E 1 = 2 * Xs ^ 2 * T * M := by
  simp only [E, A, Q, Polynomial.coe_one, mul_one]; linear_combination rEq

private lemma eEx (n : ℕ) : E (n + 1) = Xs ^ (2 * (n + 1)) * (2 * T ^ (n + 1) * M) := by
  have st : ∀ k, E (k + 2) = Xs ^ 2 * T * E (k + 1) := fun k => by
    induction k with
    | zero =>
      rw [eRec, e1, show β 0 = 2 by rfl]
      simp only [E, A, Q, Polynomial.coe_one, Polynomial.coe_zero, mul_one, sub_zero, map_ofNat]
      linear_combination 2 * Xs ^ 2 * M * tEq
    | succ k ih =>
      rw [show k + 1 + 2 = (k + 1) + 2 by omega, eRec, show β (k + 1) = 1 by simp [β],
        map_one, one_mul, show k + 1 + 1 = k + 2 by omega, ih]
      linear_combination Xs ^ 2 * E (k + 1) * tEq
  induction n with
  | zero => norm_num only [Nat.zero_add, Nat.reduceMul, pow_one]; rw [e1]; ring
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 by omega, st, ih, show 2 * (n + 1 + 1) = 2 + 2 * (n + 1) by omega,
      pow_add, pow_succ]
    ring

private lemma pMon (n : ℕ) : (P n).IsMonicOfDegree n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [P]
  | one => simpa [P] using Polynomial.isMonicOfDegree_X (R := ℚ)
  | more n hn hn1 =>
    rw [P]
    have hm := (Polynomial.isMonicOfDegree_X_sub_one (2 : ℚ)).mul hn1
    have hl : (Cp (β n) * P n).natDegree < 1 + (n + 1) :=
      Polynomial.natDegree_mul_le.trans_lt (by simp only [Cp, Polynomial.natDegree_C, zero_add, hn.natDegree_eq]; omega)
    simpa only [show 1 + (n + 1) = n + 2 by omega] using hm.sub hl

private lemma revP (n : ℕ) : A n = Polynomial.reflect n (P n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [A, P]
  | one => simp [A, P, Xp, Polynomial.reflect_one_X]
  | more n hn hn1 =>
    have h1 := Polynomial.reflect_mul (Xp - Cp 2) (P (n + 1)) (F := 1) (G := n + 1)
      (by compute_degree!) (pMon (n + 1)).natDegree_eq.le
    have h2 := Polynomial.reflect_mul (Cp (β n)) (P n) (F := 2) (G := n)
      (by simp [Cp]) (pMon n).natDegree_eq.le
    simp only [Cp, Xp, Polynomial.reflect_sub, Polynomial.reflect_one_X, Polynomial.reflect_C,
      pow_one, show 1 + (n + 1) = n + 2 by omega, Nat.add_comm 2 n] at h1 h2
    rw [A, P, Polynomial.reflect_sub, h1, h2, ← hn, ← hn1]

private def B : PX →ₗ[ℚ] ℚ := Polynomial.lsum fun n => (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (cf n M)

private lemma mPair (f : PX) (N : ℕ) (hf : f.natDegree ≤ N) :
    B f = cf N (M * (Polynomial.reflect N f : PS)) := by
  change (f.sum fun n c => c * cf n M) = _
  rw [f.sum_over_range' (fun _ => by simp) (N + 1) (by omega),
    PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun k hk => ?_
  rw [Polynomial.coeff_coe, Polynomial.coeff_reflect,
    ← Polynomial.revAt_le (by simpa [mem_range] using hk), Polynomial.revAt_invol]
  ring

private lemma qDeg (n : ℕ) : n = 0 ∨ (Q n).natDegree < n := by
  induction n using Nat.twoStepInduction with
  | zero => exact Or.inl rfl
  | one => exact Or.inr (by simp [Q])
  | more n hn hn1 =>
    right; by_cases h0 : n = 0
    · subst n; norm_num [Q, β]; compute_degree!
    · have hq0 := hn.resolve_left h0
      have hq1 := hn1.resolve_left (by omega)
      rw [Q]; refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · refine Polynomial.natDegree_mul_le.trans_lt ?_
        have : (1 - Cp 2 * Xp).natDegree ≤ 1 := by compute_degree!
        omega
      · refine Polynomial.natDegree_mul_le.trans_lt ?_
        have : (Cp (β n) * Xp ^ 2).natDegree ≤ 2 := Polynomial.natDegree_mul_le.trans (by simp [Cp, Xp])
        omega

private lemma mOrt (n k : ℕ) (hk : k ≤ n) :
    B (Xp ^ k * P n) = if k = n then (if n = 0 then 1 else 2) else 0 := by
  cases n with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp only [pow_zero, P, one_mul, ite_true]
    rw [mPair 1 0 (by simp)]; simp [Polynomial.reflect_one, cf, M, F, q]
  | succ n =>
    have hd : (Xp ^ k * P (n + 1)).natDegree ≤ n + 1 + k :=
      Polynomial.natDegree_mul_le.trans (by rw [(pMon (n + 1)).natDegree_eq]; simp [Xp]; omega)
    have hrm : Polynomial.reflect (n + 1 + k) (Xp ^ k * P (n + 1)) = A (n + 1) := by
      have hm := Polynomial.reflect_mul (Xp ^ k) (P (n + 1)) (F := k) (G := n + 1)
        (by simp [Xp]) (pMon (n + 1)).natDegree_eq.le
      rw [Polynomial.reflect_monomial, Polynomial.revAt_le le_rfl, Nat.sub_self, pow_zero, one_mul] at hm
      simpa only [Nat.add_comm k (n + 1), revP] using hm
    rw [mPair _ (n + 1 + k) hd, hrm, show M * (A (n + 1) : PS) = E (n + 1) + (Q (n + 1) : PS) by simp [E],
      map_add, show cf (n + 1 + k) (Q (n + 1) : PS) = 0 from by
        rw [Polynomial.coeff_coe]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le ((qDeg (n + 1)).resolve_left (by omega)) (by omega)),
      add_zero]
    by_cases he : k = n + 1
    · subst k
      have hL : cf (2 * (n + 1)) (E (n + 1)) = 2 := by
        rw [eEx, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply]
        have hc0 : PowerSeries.constantCoeff C = 1 := by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [C]
        have ht0 : PowerSeries.constantCoeff T = 1 := by simp only [T, map_pow, hc0, one_pow]
        have hm0 : PowerSeries.constantCoeff M = 1 := by simp [M, F, q]
        norm_num [map_ofNat, ht0, hm0]
      simpa only [ite_true, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false,
        show n + 1 + (n + 1) = 2 * (n + 1) by omega] using hL
    · rw [if_neg he, eEx, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]

private lemma pOrt (i j : ℕ) : B (P i * P j) = if i = j then (if i = 0 then 1 else 2) else 0 := by
  have ex (f g : PX) (N : ℕ) (hf : f.natDegree < N) : B (f * g) = ∑ k ∈ range N, f.coeff k * B (Xp ^ k * g) := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow' hf]
    rw [sum_mul, map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [show Polynomial.C (f.coeff k) * Xp ^ k * g = f.coeff k • (Xp ^ k * g) by
      rw [← Polynomial.smul_eq_C_mul, smul_mul_assoc], map_smul]; rfl
  wlog hij : i ≤ j generalizing i j
  · rw [mul_comm, this j i (by omega)]; simp only [if_neg (by omega : j ≠ i), if_neg (by omega : i ≠ j)]
  by_cases he : i = j
  · subst j
    rw [if_pos rfl, ex (P i) (P i) (i + 1) (by rw [(pMon i).natDegree_eq]; omega), sum_range_succ,
      sum_eq_zero fun k hk => by rw [mOrt i k (by have := mem_range.mp hk; omega), if_neg (by have := mem_range.mp hk; omega), mul_zero],
      zero_add, mOrt i i le_rfl, if_pos rfl, ((Polynomial.isMonicOfDegree_iff (P i) i).mp (pMon i)).2, one_mul]
  · rw [if_neg he, ex (P i) (P j) (i + 1) (by rw [(pMon i).natDegree_eq]; omega)]
    exact sum_eq_zero fun k hk => by rw [mOrt j k (by have := mem_range.mp hk; omega), if_neg (by have := mem_range.mp hk; omega), mul_zero]

private def G (N : ℕ) : Matrix (Fin N) (Fin N) ℚ := fun i j => cf (i.val + j.val) M
private def U (N : ℕ) : Matrix (Fin N) (Fin N) ℚ := fun i j => (P j.val).coeff i.val
private def ν (i : ℕ) : ℚ := if i = 0 then 1 else 2

private lemma uDet (N : ℕ) : (U N).det = 1 := by
  have hu : (U N).IsUpperTriangular := fun i j h =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(pMon j.val).natDegree_eq]; exact h)
  rw [Matrix.det_of_isUpperTriangular hu]
  exact prod_eq_one fun i _ => ((Polynomial.isMonicOfDegree_iff (P i.val) i.val).mp (pMon i.val)).2

private lemma gCong (N : ℕ) : (U N).transpose * G N * U N = Matrix.diagonal (fun i : Fin N => ν i.val) := by
  have pe (f g : PX) (hf : f.natDegree < N) (hg : g.natDegree < N) :
      B (f * g) = ∑ i ∈ range N, ∑ j ∈ range N, f.coeff i * cf (i + j) M * g.coeff j := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow' hf, g.as_sum_range_C_mul_X_pow' hg]
    rw [sum_mul, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, map_sum]
    refine sum_congr rfl fun j _ => ?_
    have hp : Cp (f.coeff i) * Xp ^ i * (Cp (g.coeff j) * Xp ^ j) = (f.coeff i * g.coeff j) • Xp ^ (i + j) := by
      rw [Polynomial.smul_eq_C_mul, map_mul, pow_add]; ring
    rw [hp, map_smul, show B (Xp ^ (i + j)) = cf (i + j) M by simp [B, Xp, Polynomial.X_pow_eq_monomial]]
    change (f.coeff i * g.coeff j) * _ = _; ring
  ext i j; rw [Matrix.diagonal_apply]
  change (∑ k : Fin N, (∑ l : Fin N, (P i.val).coeff l.val * cf (l.val + k.val) M) * (P j.val).coeff k.val) = _
  simp_rw [sum_mul]
  rw [sum_comm, Fin.sum_univ_eq_sum_range (fun l => ∑ k : Fin N, (P i.val).coeff l * cf (l + k.val) M * (P j.val).coeff k.val) N]
  have hi (l : ℕ) := Fin.sum_univ_eq_sum_range (fun k => (P i.val).coeff l * cf (l + k) M * (P j.val).coeff k) N
  simp_rw [hi]
  rw [← pe (P i.val) (P j.val) (by rw [(pMon i.val).natDegree_eq]; exact i.isLt)
    (by rw [(pMon j.val).natDegree_eq]; exact j.isLt), pOrt]
  by_cases h : i = j
  · subst j; simp [ν]
  · simp [h, show i.val ≠ j.val from fun e => h (Fin.ext e)]

private lemma pSq (n : ℕ) : (P (n + 1)).coeff 0 ^ 2 = 4 * (n : ℚ) ^ 2 := by
  have hc : ∀ m, (P (m + 1)).coeff 0 = 2 * (-1 : ℚ) ^ m * m := fun m => by
    induction m using Nat.twoStepInduction with
    | zero => simp [P, Xp]
    | one => norm_num [P, β, Xp, Cp]
    | more m h0 h1 =>
      rw [show m + 2 + 1 = (m + 1) + 2 by omega, P]
      simp only [Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_C, β,
        Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]
      have hrec : (P (m + 1 + 1)).coeff 0 = 2 * (-1 : ℚ) ^ (m + 1) * (m + 1) := by simpa using h1
      simp only [Finset.Nat.antidiagonal_zero, sum_singleton, Polynomial.coeff_sub, Polynomial.coeff_X,
        Polynomial.coeff_C, if_pos rfl, zero_sub, Cp, Xp]
      rw [show m + 1 + 1 = m + 2 by omega] at hrec ⊢
      rw [hrec, h0]; push_cast; rw [pow_succ, pow_succ]; ring
  rw [hc, mul_pow, mul_pow, show ((-1 : ℚ) ^ n) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  norm_num

private lemma detSum (N : ℕ) : (hankel N).det = 1 + 2 * ∑ k ∈ range N, (k : ℚ) ^ 2 := by
  have adj : (G (N + 1)).adjugate =
      U (N + 1) * (Matrix.diagonal (fun i : Fin (N + 1) => ν i.val)).adjugate * (U (N + 1)).transpose := by
    rw [← gCong, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_adjugate, uDet, one_smul, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.adjugate_mul, Matrix.det_transpose, uDet, one_smul, Matrix.mul_one]
  have nAdj : (Matrix.diagonal (fun i : Fin (N + 1) => ν i.val)).adjugate =
      Matrix.diagonal (fun i : Fin (N + 1) => 2 ^ N / ν i.val) := by
    rw [Matrix.adjugate_diagonal]; congr 1; funext i
    have h := prod_erase_mul (s := (univ : Finset (Fin (N + 1)))) (f := fun j => ν j.val) (mem_univ i)
    have hd : (∏ j : Fin (N + 1), ν j.val) = 2 ^ N := by rw [Fin.prod_univ_succ]; simp [ν]
    rw [hd] at h; exact (eq_div_iff (by simp [ν]; split_ifs <;> norm_num)).mpr h
  have cof : (G (N + 1)).adjugate 0 0 = 2 ^ N * (1 + 2 * ∑ k ∈ range N, (k : ℚ) ^ 2) := by
    rw [adj, nAdj, Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    change (∑ i : Fin (N + 1), (P i.val).coeff 0 * (2 ^ N / ν i.val) * (P i.val).coeff 0) = _
    rw [Fin.sum_univ_succ]
    have tm (i : Fin N) : (P i.succ.val).coeff 0 * (2 ^ N / ν i.succ.val) * (P i.succ.val).coeff 0 =
        2 ^ N * (2 * (i.val : ℚ) ^ 2) := by
      simp only [Fin.val_succ, ν, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]
      linear_combination (2 ^ N / 2) * pSq i.val
    simp_rw [tm]
    rw [Fin.sum_univ_eq_sum_range (fun k => (2 : ℚ) ^ N * (2 * (k : ℚ) ^ 2)) N, ← mul_sum, ← mul_sum]
    simp only [Fin.val_zero, P, Polynomial.coeff_one, ite_true, ν, div_one, one_mul, mul_one]; ring
  have gm : (G (N + 1)).submatrix (0 : Fin (N + 1)).succAbove (0 : Fin (N + 1)).succAbove = (2 : ℚ) • hankel N := by
    ext i j; simp [G, hankel, cf, M, F, c2, Matrix.smul_apply, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have hc := Matrix.adjugate_fin_succ_eq_det_submatrix (G (N + 1)) 0 0
  rw [gm, Matrix.det_smul, cof] at hc
  simp only [Fin.val_zero, zero_add, pow_zero, one_mul, Fintype.card_fin] at hc
  exact mul_left_cancel₀ (pow_ne_zero N (by norm_num : (2 : ℚ) ≠ 0)) hc.symm

end OMA.S_oeis_a188475

theorem OMA.solution : type_of% @OMA.S_oeis_a188475.main := fun n => by
  rw [OMA.S_oeis_a188475.detSum (n + 1)]
  have sq (m : ℕ) : (∑ k ∈ Finset.range (m + 1), (k : ℚ) ^ 2) = (m : ℚ) * (m + 1) * (2 * m + 1) / 6 := by
    induction m with
    | zero => norm_num
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [sq]; ring
