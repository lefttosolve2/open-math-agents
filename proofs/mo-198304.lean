import OMAStatements.S_mo_198304
import Mathlib

namespace OMA.MO198304Proof

open MvPolynomial OMA.S_mo_198304
open scoped Cardinal

/-! ### Section 1: Bounds and dyadic approximations for `beta i` -/

private def expAt (i k : ℕ) : ℕ := radix k ^ (i + 1)

private lemma two_le_radix (k : ℕ) : 2 ≤ radix k := by
  dsimp only [radix]
  have h1 : 1 ≤ (k + 1).factorial := Nat.factorial_pos (k + 1)
  calc 2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ (k + 1).factorial := Nat.pow_le_pow_right (by norm_num) h1

private lemma radix_pos (k : ℕ) : 0 < radix k :=
  Nat.lt_of_lt_of_le (by norm_num) (two_le_radix k)

private lemma radix_succ (k : ℕ) : radix (k + 1) = radix k ^ (k + 2) := by
  dsimp only [radix]
  rw [Nat.factorial_succ, mul_comm, pow_mul]

private lemma radix_step (k : ℕ) : 2 * radix k ≤ radix (k + 1) := by
  rw [radix_succ]
  have hr : 2 ≤ radix k := two_le_radix k
  calc 2 * radix k ≤ radix k * radix k := Nat.mul_le_mul_right _ hr
    _ = radix k ^ 2 := (sq _).symm
    _ ≤ radix k ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private lemma two_le_expAt (i k : ℕ) : 2 ≤ expAt i k := by
  dsimp only [expAt]
  calc 2 ≤ radix k := two_le_radix k
    _ = radix k ^ 1 := (pow_one _).symm
    _ ≤ radix k ^ (i + 1) := Nat.pow_le_pow_right (radix_pos k) (by omega)

private lemma expAt_succ_ge (i k : ℕ) : expAt i k + 1 ≤ expAt i (k + 1) := by
  dsimp only [expAt]
  have hr : 2 * radix k ≤ radix (k + 1) := radix_step k
  have h1 : radix k ^ (i + 1) * 2 ≤ (2 * radix k) ^ (i + 1) := by
    rw [mul_pow, mul_comm (2 ^ (i + 1))]
    exact Nat.mul_le_mul_left _ (by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 : (2 * radix k) ^ (i + 1) ≤ radix (k + 1) ^ (i + 1) := Nat.pow_le_pow_left hr _
  have h3 : 1 ≤ radix k ^ (i + 1) := by have := two_le_expAt i k; dsimp only [expAt] at this; omega
  omega

private lemma expAt_add_ge (i k m : ℕ) : expAt i k + m ≤ expAt i (m + k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := expAt_succ_ge i (m + k)
    have hrew : m + 1 + k = (m + k) + 1 := by omega
    rw [hrew]
    omega

private lemma le_expAt (i k : ℕ) : k ≤ expAt i k := by
  have := expAt_add_ge i 0 k
  simp only [add_zero] at this
  omega

private lemma expAt_mono_k (i : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : expAt i k₁ ≤ expAt i k₂ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm]
  exact le_trans (Nat.le_add_right _ _) (expAt_add_ge i k₁ m)

private lemma expAt_mono_i {i₁ i₂ : ℕ} (h : i₁ ≤ i₂) (k : ℕ) : expAt i₁ k ≤ expAt i₂ k := by
  dsimp only [expAt]
  exact Nat.pow_le_pow_right (radix_pos k) (by omega)

private lemma summable_beta_term (i : ℕ) :
    Summable (fun k : ℕ => (1 / 2 : ℝ) ^ expAt i k) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) summable_geometric_two
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_expAt i k)

private noncomputable def betaTrunc (i k : ℕ) : ℝ :=
  ∑ m ∈ Finset.range k, (1 / 2 : ℝ) ^ expAt i m

private lemma beta_sub_trunc_eq (i k : ℕ) :
    beta i - betaTrunc i k = ∑' m : ℕ, (1 / 2 : ℝ) ^ expAt i (m + k) := by
  have hs := summable_beta_term i
  have h := hs.sum_add_tsum_nat_add k
  change betaTrunc i k + ∑' m : ℕ, (1 / 2 : ℝ) ^ expAt i (m + k) = beta i at h
  linarith

private lemma beta_sub_trunc_lower (i k : ℕ) :
    (1 / 2 : ℝ) ^ expAt i k ≤ beta i - betaTrunc i k := by
  rw [beta_sub_trunc_eq]
  have hs : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ expAt i (m + k)) :=
    (summable_beta_term i).comp_injective (fun _ _ h => by omega)
  have hle := hs.le_tsum 0 (fun m _ => by positivity)
  simpa using hle

private lemma beta_sub_trunc_upper (i k : ℕ) :
    beta i - betaTrunc i k ≤ 2 * (1 / 2 : ℝ) ^ expAt i k := by
  rw [beta_sub_trunc_eq]
  have hs : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ expAt i (m + k)) :=
    (summable_beta_term i).comp_injective (fun _ _ h => by omega)
  have hs2 : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ expAt i k * (1 / 2 : ℝ) ^ m) :=
    summable_geometric_two.mul_left _
  have hle : ∑' m : ℕ, (1 / 2 : ℝ) ^ expAt i (m + k) ≤
      ∑' m : ℕ, (1 / 2 : ℝ) ^ expAt i k * (1 / 2 : ℝ) ^ m := by
    refine hs.tsum_le_tsum (fun m => ?_) hs2
    rw [← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (expAt_add_ge i k m)
  rw [tsum_mul_left, tsum_geometric_two] at hle
  linarith

private lemma beta_pos (i : ℕ) : 0 < beta i := by
  have h := beta_sub_trunc_lower i 0
  simp only [betaTrunc, Finset.range_zero, Finset.sum_empty, sub_zero] at h
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ expAt i 0 := by positivity
  linarith

private lemma beta_le_one (i : ℕ) : beta i ≤ 1 := by
  have h := beta_sub_trunc_upper i 0
  simp only [betaTrunc, Finset.range_zero, Finset.sum_empty, sub_zero] at h
  have hpow : (1 / 2 : ℝ) ^ expAt i 0 ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (two_le_expAt i 0)
  linarith

private lemma betaTrunc_nonneg (i k : ℕ) : 0 ≤ betaTrunc i k :=
  Finset.sum_nonneg (fun _ _ => by positivity)

private lemma betaTrunc_le_one (i k : ℕ) : betaTrunc i k ≤ 1 := by
  have h1 := beta_sub_trunc_lower i k
  have h2 := beta_le_one i
  have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ expAt i k := by positivity
  linarith

private lemma betaTrunc_dyadic_int {i k E : ℕ} (hE : ∀ m < k, expAt i m ≤ E) :
    ∃ z : ℤ, (2 : ℝ) ^ E * betaTrunc i k = (z : ℝ) := by
  dsimp only [betaTrunc]
  rw [Finset.mul_sum]
  refine ⟨∑ m ∈ Finset.range k, ((2 ^ (E - expAt i m) : ℕ) : ℤ), ?_⟩
  push_cast
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : expAt i m ≤ E := hE m (Finset.mem_range.mp hm)
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_eq_iff (by positivity : (2 : ℝ) ^ expAt i m ≠ 0)]
  rw [← pow_add, show E - expAt i m + expAt i m = E by omega]

/-! ### Section 2: Lipschitz and Taylor bounds for polynomials on `[0, 1]` -/

private lemma abs_finset_prod_sub_le {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (hx : ∀ i ∈ s, |x i| ≤ 1) (hy : ∀ i ∈ s, |y i| ≤ 1) :
    |∏ i ∈ s, x i - ∏ i ∈ s, y i| ≤ ∑ i ∈ s, |x i - y i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hxa : |x a| ≤ 1 := hx a (Finset.mem_insert_self a s)
    have hys : |∏ i ∈ s, y i| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun i _ => abs_nonneg _)
        (fun i hi => hy i (Finset.mem_insert_of_mem hi))
    have hsplit : x a * ∏ i ∈ s, x i - y a * ∏ i ∈ s, y i =
        (x a - y a) * ∏ i ∈ s, y i + x a * (∏ i ∈ s, x i - ∏ i ∈ s, y i) := by ring
    rw [hsplit]
    have h1 := abs_add_le ((x a - y a) * ∏ i ∈ s, y i) (x a * (∏ i ∈ s, x i - ∏ i ∈ s, y i))
    have h2 : |(x a - y a) * ∏ i ∈ s, y i| ≤ |x a - y a| := by
      rw [abs_mul]; nlinarith [abs_nonneg (x a - y a)]
    have h3 : |x a * (∏ i ∈ s, x i - ∏ i ∈ s, y i)| ≤ |∏ i ∈ s, x i - ∏ i ∈ s, y i| := by
      rw [abs_mul]; nlinarith [abs_nonneg (∏ i ∈ s, x i - ∏ i ∈ s, y i)]
    have h4 := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
      (fun i hi => hy i (Finset.mem_insert_of_mem hi))
    linarith

private lemma abs_pow_sub_pow_le (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (n : ℕ) :
    |x ^ n - y ^ n| ≤ n * |x - y| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : x ^ (n + 1) - y ^ (n + 1) = (x - y) * y ^ n + x * (x ^ n - y ^ n) := by ring
    rw [hsplit]
    have h1 := abs_add_le ((x - y) * y ^ n) (x * (x ^ n - y ^ n))
    have hyn : |y ^ n| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg y) hy
    have h2 : |(x - y) * y ^ n| ≤ |x - y| := by
      rw [abs_mul]; nlinarith [abs_nonneg (x - y)]
    have h3 : |x * (x ^ n - y ^ n)| ≤ |x ^ n - y ^ n| := by
      rw [abs_mul]; nlinarith [abs_nonneg (x ^ n - y ^ n)]
    push_cast
    linarith

private lemma mvpoly_lipschitz {N : ℕ} (Q : MvPolynomial (Fin N) ℤ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : Fin N → ℝ,
      (∀ i, |x i| ≤ 1) → (∀ i, |y i| ≤ 1) →
      |MvPolynomial.aeval x Q - MvPolynomial.aeval y Q| ≤ L * ∑ i : Fin N, |x i - y i| := by
  refine ⟨∑ α ∈ Q.support, |((Q.coeff α : ℤ) : ℝ)| * (Q.totalDegree : ℝ),
    Finset.sum_nonneg (fun _ _ => by positivity), ?_⟩
  intro x y hx hy
  have hsum : ∀ z : Fin N → ℝ,
      MvPolynomial.aeval z Q = ∑ α ∈ Q.support, ((Q.coeff α : ℤ) : ℝ) * ∏ i : Fin N, z i ^ α i := by
    intro z
    conv_lhs => rw [Q.as_sum]
    simp only [map_sum, MvPolynomial.aeval_monomial, eq_intCast, Finsupp.prod]
    refine Finset.sum_congr rfl fun α _ => ?_
    congr 1
    rw [Finset.prod_subset (Finset.subset_univ _)]
    intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  rw [hsum x, hsum y, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun α hα => ?_
  rw [← mul_sub, abs_mul]
  have hprod : |∏ i : Fin N, x i ^ α i - ∏ i : Fin N, y i ^ α i| ≤
      ∑ i : Fin N, (α i : ℝ) * |x i - y i| := by
    refine (abs_finset_prod_sub_le Finset.univ (fun i => x i ^ α i) (fun i => y i ^ α i)
      (fun i _ => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hx i))
      (fun i _ => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hy i))).trans ?_
    exact Finset.sum_le_sum fun i _ => abs_pow_sub_pow_le (x i) (y i) (hx i) (hy i) (α i)
  have hα_le : ∀ i : Fin N, (α i : ℝ) ≤ (Q.totalDegree : ℝ) := by
    intro i
    have h1 : α i ≤ ∑ j ∈ α.support, α j := by
      by_cases hi : i ∈ α.support
      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
      · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
    have h2 : ∑ j ∈ α.support, α j ≤ Q.totalDegree := by
      rw [MvPolynomial.totalDegree]
      exact Finset.le_sup (f := fun β : Fin N →₀ ℕ => ∑ j ∈ β.support, β j) hα
    exact_mod_cast le_trans h1 h2
  have hbound : ∑ i : Fin N, (α i : ℝ) * |x i - y i| ≤
      (Q.totalDegree : ℝ) * ∑ i : Fin N, |x i - y i| := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hα_le i) (abs_nonneg _)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hprod.trans hbound) (abs_nonneg _)

private lemma poly_taylor_second (P : Polynomial ℝ) (x₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |x| ≤ 1 → |x₀| ≤ 1 →
      |P.eval x - P.eval x₀ - P.derivative.eval x₀ * (x - x₀)| ≤ C * (x - x₀) ^ 2 := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨Cp, hCp, hp⟩ := ihp
    obtain ⟨Cq, hCq, hq⟩ := ihq
    refine ⟨Cp + Cq, by linarith, fun x hx hx₀ => ?_⟩
    have heq : (p + q).eval x - (p + q).eval x₀ - (p + q).derivative.eval x₀ * (x - x₀) =
        (p.eval x - p.eval x₀ - p.derivative.eval x₀ * (x - x₀)) +
        (q.eval x - q.eval x₀ - q.derivative.eval x₀ * (x - x₀)) := by
      simp [Polynomial.eval_add, Polynomial.derivative_add]; ring
    rw [heq]
    calc _ ≤ _ + _ := abs_add_le _ _
      _ ≤ Cp * (x - x₀) ^ 2 + Cq * (x - x₀) ^ 2 := add_le_add (hp x hx hx₀) (hq x hx hx₀)
      _ = (Cp + Cq) * (x - x₀) ^ 2 := by ring
  | monomial n a =>
    refine ⟨|a| * (n * n : ℝ), by positivity, fun x hx hx₀ => ?_⟩
    simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
    have hpow : ∀ m : ℕ, |x ^ m - x₀ ^ m - (m : ℝ) * x₀ ^ (m - 1) * (x - x₀)| ≤
        (m * m : ℝ) * (x - x₀) ^ 2 := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        cases m with
        | zero => simp; positivity
        | succ m =>
          have h1 : x ^ (m + 2) - x₀ ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * x₀ ^ (m + 1) * (x - x₀) =
              x₀ * (x ^ (m + 1) - x₀ ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * x₀ ^ m * (x - x₀)) +
              (x - x₀) * (x ^ (m + 1) - x₀ ^ (m + 1)) := by
            push_cast; ring
          rw [show (m + 1 + 1 - 1 : ℕ) = m + 1 by omega]
          rw [h1]
          have hadd := abs_add_le
            (x₀ * (x ^ (m + 1) - x₀ ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * x₀ ^ m * (x - x₀)))
            ((x - x₀) * (x ^ (m + 1) - x₀ ^ (m + 1)))
          have ht1 : |x₀ * (x ^ (m + 1) - x₀ ^ (m + 1) - ((m + 1 : ℕ) : ℝ) * x₀ ^ m * (x - x₀))| ≤
              ((m + 1 : ℕ) * (m + 1 : ℕ) : ℝ) * (x - x₀) ^ 2 := by
            rw [abs_mul]
            calc |x₀| * _ ≤ 1 * (((m + 1 : ℕ) * (m + 1 : ℕ) : ℝ) * (x - x₀) ^ 2) :=
                  mul_le_mul hx₀ ihm (abs_nonneg _) (by norm_num)
              _ = _ := one_mul _
          have ht2 : |(x - x₀) * (x ^ (m + 1) - x₀ ^ (m + 1))| ≤
              ((m + 1 : ℕ) : ℝ) * (x - x₀) ^ 2 := by
            rw [abs_mul]
            have hlip := abs_pow_sub_pow_le x x₀ hx hx₀ (m + 1)
            calc |x - x₀| * |x ^ (m + 1) - x₀ ^ (m + 1)|
                ≤ |x - x₀| * (((m + 1 : ℕ) : ℝ) * |x - x₀|) :=
                  mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
              _ = ((m + 1 : ℕ) : ℝ) * (|x - x₀| ^ 2) := by ring
              _ = ((m + 1 : ℕ) : ℝ) * (x - x₀) ^ 2 := by rw [sq_abs]
          have hcast : ((m + 1 : ℕ) * (m + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) ≤
              ((m + 2 : ℕ) * (m + 2 : ℕ) : ℝ) := by push_cast; nlinarith
          nlinarith [sq_nonneg (x - x₀)]
    have hfac : a * x ^ n - a * x₀ ^ n - a * (n : ℝ) * x₀ ^ (n - 1) * (x - x₀) =
        a * (x ^ n - x₀ ^ n - (n : ℝ) * x₀ ^ (n - 1) * (x - x₀)) := by ring
    rw [hfac, abs_mul, mul_assoc |a|]
    exact mul_le_mul_of_nonneg_left (hpow n) (abs_nonneg a)

/-! ### Section 3: Algebraic independence of `beta 0, ..., beta (N - 1)` over `ℚ` -/

/-- Viewing `MvPolynomial (Fin (N + 1)) ℤ` as a univariate polynomial in the last variable
after evaluating the first `N` variables at `v : Fin N → ℝ`. -/
private noncomputable def evalInitPoly {N : ℕ} (v : Fin N → ℝ)
    (Q : MvPolynomial (Fin (N + 1)) ℤ) : Polynomial ℝ :=
  MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial ℝ))
    (Fin.snoc (fun i : Fin N => Polynomial.C (v i)) Polynomial.X) Q

private lemma eval_evalInitPoly {N : ℕ} (v : Fin N → ℝ)
    (Q : MvPolynomial (Fin (N + 1)) ℤ) (x : ℝ) :
    (evalInitPoly v Q).eval x = MvPolynomial.aeval (Fin.snoc v x) Q := by
  dsimp only [evalInitPoly]
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp only [map_add, Polynomial.eval_add, ihp, ihq]
  | mul_X p j ih =>
    simp only [map_mul, Polynomial.eval_mul, ih, MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X]
    congr 1
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp

private lemma derivative_evalInitPoly {N : ℕ} (v : Fin N → ℝ)
    (Q : MvPolynomial (Fin (N + 1)) ℤ) :
    (evalInitPoly v Q).derivative = evalInitPoly v (MvPolynomial.pderiv (Fin.last N) Q) := by
  dsimp only [evalInitPoly]
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp only [map_add, Polynomial.derivative_add, ihp, ihq]
  | mul_X p j ih =>
    simp only [map_mul, Polynomial.derivative_mul, ih, MvPolynomial.eval₂Hom_X']
    rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul,
      map_mul, MvPolynomial.eval₂Hom_X']
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [add_comm, mul_comm]
    · have hne : (i.castSucc : Fin (N + 1)) ≠ Fin.last N := (Fin.castSucc_lt_last i).ne
      simp [Pi.single_apply, if_neg hne, mul_comm]

private lemma pderiv_ne_zero_of_degreeOf_pos {N : ℕ} {Q : MvPolynomial (Fin (N + 1)) ℤ}
    (hdeg : 0 < Q.degreeOf (Fin.last N)) :
    MvPolynomial.pderiv (Fin.last N) Q ≠ 0 ∧
      (MvPolynomial.pderiv (Fin.last N) Q).degreeOf (Fin.last N) < Q.degreeOf (Fin.last N) := by
  set j := Fin.last N
  have hmem : ∃ α ∈ Q.support, α j = Q.degreeOf j := by
    have hne : Q.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hQ0 : Q = 0 := MvPolynomial.support_eq_empty.mp hempty
      rw [hQ0] at hdeg
      simp at hdeg
    have hsup := Finset.exists_mem_eq_sup Q.support hne (fun α => α j)
    rcases hsup with ⟨α, hα, heq⟩
    refine ⟨α, hα, ?_⟩
    rw [MvPolynomial.degreeOf_eq_sup]
    exact heq.symm
  obtain ⟨α₀, hα₀, hα₀_deg⟩ := hmem
  have hne0 : MvPolynomial.pderiv j Q ≠ 0 := by
    intro h0
    have hcoeff := congrArg (MvPolynomial.coeff (α₀ - Finsupp.single j 1)) h0
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_pderiv] at hcoeff
    have hadd : α₀ - Finsupp.single j 1 + Finsupp.single j 1 = α₀ := by
      ext i
      by_cases hi : i = j
      · subst hi; simp; omega
      · simp [hi]
    rw [hadd] at hcoeff
    have hα₀_pos : (0 : ℤ) < (α₀ j : ℤ) := by omega
    have hQ_ne : Q.coeff α₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hα₀
    have hmul_ne : Q.coeff α₀ * (((α₀ - Finsupp.single j (1 : ℕ) : Fin (N + 1) →₀ ℕ) j + 1 : ℕ) : ℤ) ≠ 0 := by
      have : (α₀ - Finsupp.single j (1 : ℕ) : Fin (N + 1) →₀ ℕ) j + 1 = α₀ j := by simp; omega
      rw [this]
      exact mul_ne_zero hQ_ne (by omega)
    exact hmul_ne hcoeff
  refine ⟨hne0, ?_⟩
  rw [MvPolynomial.degreeOf_eq_sup]
  refine (Finset.sup_lt_iff hdeg).mpr fun β hβ => ?_
  have hβ_ne : (MvPolynomial.pderiv j Q).coeff β ≠ 0 := MvPolynomial.mem_support_iff.mp hβ
  rw [MvPolynomial.coeff_pderiv] at hβ_ne
  have hQ_ne : Q.coeff (β + Finsupp.single j 1) ≠ 0 := left_ne_zero_of_mul hβ_ne
  have hmem' : β + Finsupp.single j 1 ∈ Q.support := MvPolynomial.mem_support_iff.mpr hQ_ne
  have hle : (β + Finsupp.single j (1 : ℕ) : Fin (N + 1) →₀ ℕ) j ≤ Q.degreeOf j := by
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun α : Fin (N + 1) →₀ ℕ => α j) hmem'
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hle
  omega

private lemma aeval_beta_int_ne_zero (N : ℕ) :
    ∀ Q : MvPolynomial (Fin N) ℤ, Q ≠ 0 →
      MvPolynomial.aeval (fun i : Fin N => beta i) Q ≠ 0 := by
  induction N with
  | zero =>
    intro Q hQ h0
    have hQc : Q = MvPolynomial.C (Q.coeff 0) := by
      ext α
      have hα0 : α = 0 := Subsingleton.elim α 0
      subst hα0
      rw [MvPolynomial.coeff_C, if_pos rfl]
    rw [hQc, MvPolynomial.aeval_C, eq_intCast, Int.cast_eq_zero] at h0
    rw [h0, map_zero] at hQc
    exact hQ hQc
  | succ N ih =>
    by_contra hbad
    push_neg at hbad
    have hex : ∃ D : ℕ, ∃ Q : MvPolynomial (Fin (N + 1)) ℤ,
        Q ≠ 0 ∧ MvPolynomial.aeval (fun i : Fin (N + 1) => beta i) Q = 0 ∧
        Q.degreeOf (Fin.last N) = D := by
      rcases hbad with ⟨Q, hQ, h0⟩
      exact ⟨Q.degreeOf (Fin.last N), Q, hQ, h0, rfl⟩
    classical
    set D := Nat.find hex
    obtain ⟨Q, hQ, hQ0, hQD⟩ := Nat.find_spec hex
    have hD_pos : 0 < D := by
      by_contra hD0
      have hdeg0 : Q.degreeOf (Fin.last N) = 0 := by omega
      -- `Q` does not depend on `Fin.last N`; lift to `MvPolynomial (Fin N) ℤ`.
      let Q' : MvPolynomial (Fin N) ℤ :=
        MvPolynomial.eval₂Hom MvPolynomial.C
          (Fin.snoc (fun i : Fin N => MvPolynomial.X i) 0) Q
      have hrename : MvPolynomial.rename Fin.castSucc Q' = Q := by
        dsimp only [Q']
        conv_rhs => rw [Q.as_sum]
        conv_lhs => rw [Q.as_sum]
        simp only [map_sum]
        refine Finset.sum_congr rfl fun α hα => ?_
        have hlast0 : α (Fin.last N) = 0 := by
          have hle : α (Fin.last N) ≤ Q.degreeOf (Fin.last N) := by
            rw [MvPolynomial.degreeOf_eq_sup]
            exact Finset.le_sup (f := fun β : Fin (N + 1) →₀ ℕ => β (Fin.last N)) hα
          omega
        conv_rhs => rw [MvPolynomial.monomial_eq]
        simp only [MvPolynomial.eval₂Hom_monomial, map_mul, MvPolynomial.rename_C, Finsupp.prod]
        congr 1
        rw [map_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [hlast0, pow_zero, map_one, pow_zero]
        · simp
      have hQ'ne : Q' ≠ 0 := by
        intro h; rw [h, map_zero] at hrename; exact hQ hrename.symm
      have hQ'0 : MvPolynomial.aeval (fun i : Fin N => beta i) Q' = 0 := by
        have : MvPolynomial.aeval (fun i : Fin N => beta i) Q' =
            MvPolynomial.aeval (fun i : Fin (N + 1) => beta i) (MvPolynomial.rename Fin.castSucc Q') := by
          rw [MvPolynomial.aeval_rename]; rfl
        rw [this, hrename, hQ0]
      exact ih Q' hQ'ne hQ'0
    -- Take the partial derivative with respect to the last variable.
    set Q' := MvPolynomial.pderiv (Fin.last N) Q
    obtain ⟨hQ'ne, hQ'deg⟩ := pderiv_ne_zero_of_degreeOf_pos (N := N) (Q := Q) (by rw [hQD]; exact hD_pos)
    have hQ'val_ne : MvPolynomial.aeval (fun i : Fin (N + 1) => beta i) Q' ≠ 0 := by
      intro h0
      exact Nat.find_min hex (by rw [← hQD]; exact hQ'deg) ⟨Q', hQ'ne, h0, rfl⟩
    set v : Fin N → ℝ := fun i => beta i.val
    have hv_snoc : Fin.snoc v (beta N) = (fun i : Fin (N + 1) => beta i.val) := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [v]
    set P : Polynomial ℝ := evalInitPoly v Q
    have hP0 : P.eval (beta N) = 0 := by
      rw [eval_evalInitPoly, hv_snoc]; exact hQ0
    set c₀ : ℝ := P.derivative.eval (beta N)
    have hc₀_ne : c₀ ≠ 0 := by
      dsimp only [c₀, P]
      rw [derivative_evalInitPoly, eval_evalInitPoly, hv_snoc]
      exact hQ'val_ne
    have hc₀_pos : 0 < |c₀| := abs_pos.mpr hc₀_ne
    obtain ⟨L, hL_nonneg, hLip⟩ := mvpoly_lipschitz Q
    obtain ⟨C, hC_nonneg, hTay⟩ := poly_taylor_second P (beta N)
    set d : ℕ := Q.totalDegree
    -- Choose `k` sufficiently large so all asymptotic bounds hold simultaneously.
    have hexists_k : ∃ k : ℕ,
        N + 2 ≤ k ∧
        2 * C * (1 / 2 : ℝ) ^ expAt N k ≤ |c₀| / 4 ∧
        (2 * L * (N : ℝ) + 1) * (1 / 2 : ℝ) ^ (expAt 0 (k + 1) - expAt N k) ≤ |c₀| / 4 ∧
        (3 * |c₀| + 1) * (1 / 2 : ℝ) ^ (expAt N k - d * (if N = 0 then expAt 0 (k - 1) else expAt (N - 1) k)) < 1 := by
      -- Prove each exponent gap grows to infinity with `k`.
      have hgap1 : ∀ k ≥ N + 2, expAt N k + 2 ^ k ≤ expAt 0 (k + 1) := by
        intro k hk
        dsimp only [expAt]
        rw [radix_succ, zero_add, pow_one]
        have hle1 : radix k ^ (N + 1) * 2 ≤ radix k ^ (k + 2) := by
          have hr : 2 ≤ radix k := two_le_radix k
          calc radix k ^ (N + 1) * 2 ≤ radix k ^ (N + 1) * radix k := Nat.mul_le_mul_left _ hr
            _ = radix k ^ (N + 2) := (pow_succ _ _).symm
            _ ≤ radix k ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        have hle2 : 2 ^ k ≤ radix k := by
          dsimp only [radix]
          exact Nat.pow_le_pow_right (by norm_num) (by
            have := Nat.self_le_factorial (k + 1); omega)
        have hle3 : 2 ^ k ≤ radix k ^ (N + 1) := by
          calc 2 ^ k ≤ radix k := hle2
            _ = radix k ^ 1 := (pow_one _).symm
            _ ≤ radix k ^ (N + 1) := Nat.pow_le_pow_right (radix_pos k) (by omega)
        omega
      have hgap2 : ∀ k ≥ max (N + 2) (d + 2),
          d * (if N = 0 then expAt 0 (k - 1) else expAt (N - 1) k) + 2 ^ k ≤ expAt N k := by
        intro k hk
        have hkN : N + 2 ≤ k := le_trans (le_max_left _ _) hk
        have hkd : d + 2 ≤ k := le_trans (le_max_right _ _) hk
        split_ifs with hN0
        · subst hN0
          dsimp only [expAt]
          simp only [zero_add, pow_one]
          have hkr : radix k = radix (k - 1) ^ (k + 1) := by
            have := radix_succ (k - 1)
            rwa [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega] at this
          rw [hkr]
          have hr : 2 ≤ radix (k - 1) := two_le_radix (k - 1)
          have h2k : 2 ^ k ≤ radix (k - 1) ^ k := Nat.pow_le_pow_left hr k
          have hprev : radix (k - 1) ^ k = radix (k - 1) ^ (k - 1) * radix (k - 1) := by
            rw [← pow_succ, show k - 1 + 1 = k by omega]
          have hpow_ge : radix (k - 1) ^ (k - 1) * 2 ≤ radix (k - 1) ^ k := by
            rw [hprev]; exact Nat.mul_le_mul_left _ hr
          have hge : 2 ^ (k - 1) ≤ radix (k - 1) ^ (k - 1) := Nat.pow_le_pow_left hr _
          have hd2 : d ≤ 2 ^ (k - 1) := by
            have := Nat.lt_two_pow_self (n := k - 1); omega
          have hsum_le : d + radix (k - 1) ^ (k - 1) ≤ radix (k - 1) ^ k := by omega
          have hmul : d * radix (k - 1) + radix (k - 1) ^ k ≤ radix (k - 1) ^ (k + 1) := by
            calc d * radix (k - 1) + radix (k - 1) ^ k
                = d * radix (k - 1) + radix (k - 1) ^ (k - 1) * radix (k - 1) := by rw [hprev]
              _ = (d + radix (k - 1) ^ (k - 1)) * radix (k - 1) := (add_mul _ _ _).symm
              _ ≤ radix (k - 1) ^ k * radix (k - 1) := Nat.mul_le_mul_right _ hsum_le
              _ = radix (k - 1) ^ (k + 1) := (pow_succ _ _).symm
          omega
        · dsimp only [expAt]
          have hN1 : 1 ≤ N := by omega
          have hrew : radix k ^ (N + 1) = radix k ^ (N - 1 + 1) * radix k := by
            rw [show N - 1 + 1 = N by omega, pow_succ]
          rw [hrew]
          have h2k : 2 ^ k ≤ radix k := by
            dsimp only [radix]
            exact Nat.pow_le_pow_right (by norm_num) (by
              have := Nat.self_le_factorial (k + 1); omega)
          have h2k_le : 2 ^ k ≤ radix k ^ (N - 1 + 1) := by
            calc 2 ^ k ≤ radix k := h2k
              _ = radix k ^ 1 := (pow_one _).symm
              _ ≤ radix k ^ (N - 1 + 1) := Nat.pow_le_pow_right (radix_pos k) (by omega)
          have hd1 : d + 1 ≤ radix k := by
            have := Nat.lt_two_pow_self (n := k); omega
          have hmul : (d + 1) * radix k ^ (N - 1 + 1) ≤ radix k * radix k ^ (N - 1 + 1) :=
            Nat.mul_le_mul_right _ hd1
          rw [mul_comm (radix k), add_mul, one_mul] at hmul
          omega
      -- Now pick `k` big enough so `(1/2)^(2^k)` beats all three constants.
      set B : ℝ := max (2 * C / (|c₀| / 4)) (max ((2 * L * (N : ℝ) + 1) / (|c₀| / 4)) (3 * |c₀| + 1)) + 2
      obtain ⟨k0, hk0⟩ := exists_nat_gt B
      set k := max (max (N + 2) (d + 2)) k0
      have hkN : N + 2 ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
      have hkd : max (N + 2) (d + 2) ≤ k := le_max_left _ _
      have hkk0 : k0 ≤ k := le_max_right _ _
      have hpow_small : ∀ E : ℕ, 2 ^ k ≤ E → (1 / 2 : ℝ) ^ E < 1 / B := by
        intro E hE
        have hBpos : 0 < B := by
          dsimp only [B]
          have : 0 ≤ max (2 * C / (|c₀| / 4)) (max ((2 * L * (N : ℝ) + 1) / (|c₀| / 4)) (3 * |c₀| + 1)) :=
            le_max_of_le_right (le_max_of_le_right (by positivity))
          linarith
        have h2E : (B : ℝ) < (2 : ℝ) ^ E := by
          have h1 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
          have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ E := by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) (le_trans (le_of_lt (Nat.lt_two_pow_self)) hE)
          have h3 : (k0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkk0
          linarith
        rw [one_div, inv_pow, one_div]
        exact inv_strictAnti₀ hBpos h2E
      have hB1 : 2 * C / (|c₀| / 4) < B := by
        dsimp only [B]
        linarith only [le_max_left (2 * C / (|c₀| / 4))
          (max ((2 * L * (N : ℝ) + 1) / (|c₀| / 4)) (3 * |c₀| + 1))]
      have hB2 : (2 * L * (N : ℝ) + 1) / (|c₀| / 4) < B := by
        dsimp only [B]
        linarith only [le_max_right (2 * C / (|c₀| / 4))
            (max ((2 * L * (N : ℝ) + 1) / (|c₀| / 4)) (3 * |c₀| + 1)),
          le_max_left ((2 * L * (N : ℝ) + 1) / (|c₀| / 4)) (3 * |c₀| + 1)]
      have hB3 : 3 * |c₀| + 1 < B := by
        dsimp only [B]
        linarith only [le_max_right (2 * C / (|c₀| / 4))
            (max ((2 * L * (N : ℝ) + 1) / (|c₀| / 4)) (3 * |c₀| + 1)),
          le_max_right ((2 * L * (N : ℝ) + 1) / (|c₀| / 4)) (3 * |c₀| + 1)]
      have hBpos : 0 < B := by linarith [abs_nonneg c₀]
      refine ⟨k, hkN, ?_, ?_, ?_⟩
      · have hE : 2 ^ k ≤ expAt N k := by
          have := hgap2 k hkd; omega
        have hs := hpow_small (expAt N k) hE
        have hmul : 2 * C * (1 / B) ≤ |c₀| / 4 := by
          rw [mul_one_div, div_le_iff₀ hBpos]
          have := (div_lt_iff₀ (by positivity : 0 < |c₀| / 4)).mp hB1
          linarith
        nlinarith only [hC_nonneg, hs, hmul]
      · have hE : 2 ^ k ≤ expAt 0 (k + 1) - expAt N k := by
          have := hgap1 k hkN; omega
        have hs := hpow_small _ hE
        have hmul : (2 * L * (N : ℝ) + 1) * (1 / B) ≤ |c₀| / 4 := by
          rw [mul_one_div, div_le_iff₀ hBpos]
          have := (div_lt_iff₀ (by positivity : 0 < |c₀| / 4)).mp hB2
          linarith only [this]
        have hnn : 0 ≤ 2 * L * (N : ℝ) + 1 := by positivity
        nlinarith only [hnn, hs, hmul]
      · have hE : 2 ^ k ≤ expAt N k - d * (if N = 0 then expAt 0 (k - 1) else expAt (N - 1) k) := by
          have := hgap2 k hkd; omega
        have hs := hpow_small _ hE
        have hnn : 0 < 3 * |c₀| + 1 := by positivity
        have h1 : (3 * |c₀| + 1) * (1 / B) < 1 := by
          rw [mul_one_div, div_lt_one hBpos]; exact hB3
        nlinarith only [hnn, hs, h1]
    obtain ⟨k, hkN, hbd_tay, hbd_lip, hbd_final⟩ := hexists_k
    -- Define the truncated point `a : Fin (N + 1) → ℝ`.
    let aInit : Fin N → ℝ := fun i => betaTrunc i.val (k + 1)
    let aLast : ℝ := betaTrunc N k
    let a : Fin (N + 1) → ℝ := Fin.snoc aInit aLast
    let xMid : Fin (N + 1) → ℝ := Fin.snoc v aLast
    -- 1. Bound `|aeval xMid Q - aeval a Q|` via Lipschitz.
    have hdiff_lip : |MvPolynomial.aeval xMid Q - MvPolynomial.aeval a Q| ≤
        (|c₀| / 4) * (1 / 2 : ℝ) ^ expAt N k := by
      have hxMid_le : ∀ i : Fin (N + 1), |xMid i| ≤ 1 := by
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [xMid, Fin.snoc_last, aLast, abs_of_nonneg (betaTrunc_nonneg N k)]
          exact betaTrunc_le_one N k
        · simp only [xMid, Fin.snoc_castSucc, v, abs_of_pos (beta_pos j.val)]
          exact beta_le_one j.val
      have ha_le : ∀ i : Fin (N + 1), |a i| ≤ 1 := by
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [a, Fin.snoc_last, aLast, abs_of_nonneg (betaTrunc_nonneg N k)]
          exact betaTrunc_le_one N k
        · simp only [a, Fin.snoc_castSucc, aInit, abs_of_nonneg (betaTrunc_nonneg j.val (k + 1))]
          exact betaTrunc_le_one j.val (k + 1)
      have hsum_le : ∑ i : Fin (N + 1), |xMid i - a i| ≤
          2 * (N : ℝ) * (1 / 2 : ℝ) ^ expAt 0 (k + 1) := by
        rw [Fin.sum_univ_castSucc]
        simp only [xMid, a, Fin.snoc_last, sub_self, abs_zero, add_zero]
        have hterm : ∀ j : Fin N, |xMid j.castSucc - a j.castSucc| ≤
            2 * (1 / 2 : ℝ) ^ expAt 0 (k + 1) := by
          intro j
          simp only [xMid, a, Fin.snoc_castSucc, v, aInit]
          have hpos : 0 ≤ beta j.val - betaTrunc j.val (k + 1) := by
            linarith [beta_sub_trunc_lower j.val (k + 1),
              show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ expAt j.val (k + 1) by positivity]
          rw [abs_of_nonneg hpos]
          calc beta j.val - betaTrunc j.val (k + 1)
              ≤ 2 * (1 / 2 : ℝ) ^ expAt j.val (k + 1) := beta_sub_trunc_upper j.val (k + 1)
            _ ≤ 2 * (1 / 2 : ℝ) ^ expAt 0 (k + 1) :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_of_le_one (by norm_num) (by norm_num) (expAt_mono_i (Nat.zero_le _) _))
                  (by norm_num)
        calc ∑ j : Fin N, |xMid j.castSucc - a j.castSucc|
            ≤ ∑ _j : Fin N, 2 * (1 / 2 : ℝ) ^ expAt 0 (k + 1) := Finset.sum_le_sum fun j _ => hterm j
          _ = 2 * (N : ℝ) * (1 / 2 : ℝ) ^ expAt 0 (k + 1) := by simp; ring
      have hgap : expAt N k ≤ expAt 0 (k + 1) := by
        dsimp only [expAt]; rw [radix_succ, pow_one]
        exact Nat.pow_le_pow_right (radix_pos k) (by omega)
      have hpow_split : (1 / 2 : ℝ) ^ expAt 0 (k + 1) =
          (1 / 2 : ℝ) ^ (expAt 0 (k + 1) - expAt N k) * (1 / 2 : ℝ) ^ expAt N k := by
        rw [← pow_add, show expAt 0 (k + 1) - expAt N k + expAt N k = expAt 0 (k + 1) by omega]
      calc |MvPolynomial.aeval xMid Q - MvPolynomial.aeval a Q|
          ≤ L * ∑ i : Fin (N + 1), |xMid i - a i| := hLip xMid a hxMid_le ha_le
        _ ≤ L * (2 * (N : ℝ) * (1 / 2 : ℝ) ^ expAt 0 (k + 1)) :=
            mul_le_mul_of_nonneg_left hsum_le hL_nonneg
        _ ≤ (2 * L * (N : ℝ) + 1) * (1 / 2 : ℝ) ^ (expAt 0 (k + 1) - expAt N k) *
              (1 / 2 : ℝ) ^ expAt N k := by
            rw [hpow_split]; nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (expAt 0 (k + 1) - expAt N k) *
              (1 / 2 : ℝ) ^ expAt N k by positivity]
        _ ≤ (|c₀| / 4) * (1 / 2 : ℝ) ^ expAt N k :=
            mul_le_mul_of_nonneg_right hbd_lip (by positivity)
    -- 2. Estimate `aeval xMid Q = P.eval aLast` via Taylor expansion around `beta N`.
    set δ := beta N - aLast
    have hδ_lo : (1 / 2 : ℝ) ^ expAt N k ≤ δ := beta_sub_trunc_lower N k
    have hδ_hi : δ ≤ 2 * (1 / 2 : ℝ) ^ expAt N k := beta_sub_trunc_upper N k
    have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
    have hP_tay : |MvPolynomial.aeval xMid Q + c₀ * δ| ≤ (|c₀| / 4) * δ := by
      have h1 : MvPolynomial.aeval xMid Q = P.eval aLast := (eval_evalInitPoly v Q aLast).symm
      rw [h1]
      have h2 := hTay aLast
        (by rw [abs_of_nonneg (betaTrunc_nonneg N k)]; exact betaTrunc_le_one N k)
        (by rw [abs_of_pos (beta_pos N)]; exact beta_le_one N)
      have hrew : P.eval aLast - P.eval (beta N) - P.derivative.eval (beta N) * (aLast - beta N) =
          P.eval aLast + c₀ * δ := by
        rw [hP0]; dsimp only [c₀, δ]; ring
      rw [hrew] at h2
      have hsq : (aLast - beta N) ^ 2 = δ * δ := by dsimp only [δ]; ring
      rw [hsq] at h2
      calc |P.eval aLast + c₀ * δ| ≤ C * (δ * δ) := h2
        _ ≤ C * (2 * (1 / 2 : ℝ) ^ expAt N k * δ) := by
            gcongr
        _ = (2 * C * (1 / 2 : ℝ) ^ expAt N k) * δ := by ring
        _ ≤ (|c₀| / 4) * δ := mul_le_mul_of_nonneg_right hbd_tay (le_of_lt hδ_pos)
    -- 3. Combine to get both `aeval a Q ≠ 0` and an upper bound on `|aeval a Q|`.
    have ha_ne0 : MvPolynomial.aeval a Q ≠ 0 := by
      have htri : |MvPolynomial.aeval a Q + c₀ * δ| ≤ (|c₀| / 2) * δ := by
        have hsplit : MvPolynomial.aeval a Q + c₀ * δ =
            (MvPolynomial.aeval xMid Q + c₀ * δ) - (MvPolynomial.aeval xMid Q - MvPolynomial.aeval a Q) := by
          ring
        rw [hsplit]
        have h1 := abs_sub (MvPolynomial.aeval xMid Q + c₀ * δ)
          (MvPolynomial.aeval xMid Q - MvPolynomial.aeval a Q)
        nlinarith only [h1, hP_tay, hdiff_lip, hδ_lo, hc₀_pos]
      intro h0
      rw [h0, zero_add, abs_mul, abs_of_pos hδ_pos] at htri
      nlinarith only [htri, hc₀_pos, hδ_pos]
    have ha_upper : |MvPolynomial.aeval a Q| ≤ (3 * |c₀| + 1) * (1 / 2 : ℝ) ^ expAt N k := by
      have hsplit : MvPolynomial.aeval a Q =
          (MvPolynomial.aeval xMid Q + c₀ * δ) - (MvPolynomial.aeval xMid Q - MvPolynomial.aeval a Q) - c₀ * δ := by
        ring
      rw [hsplit]
      have h1 := abs_sub ((MvPolynomial.aeval xMid Q + c₀ * δ) -
        (MvPolynomial.aeval xMid Q - MvPolynomial.aeval a Q)) (c₀ * δ)
      have h2 := abs_sub (MvPolynomial.aeval xMid Q + c₀ * δ)
        (MvPolynomial.aeval xMid Q - MvPolynomial.aeval a Q)
      rw [abs_mul, abs_of_pos hδ_pos] at h1
      have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ expAt N k := by positivity
      nlinarith only [h1, h2, hP_tay, hdiff_lip, hδ_hi, hc₀_pos, hpow_nn]
    -- 4. Integrality: `2 ^ (d * E_denom) * aeval a Q` is a nonzero integer!
    set E_denom : ℕ := if N = 0 then expAt 0 (k - 1) else expAt (N - 1) k
    have ha_int : ∀ i : Fin (N + 1), ∃ z : ℤ, (2 : ℝ) ^ E_denom * a i = (z : ℝ) := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [a, Fin.snoc_last, aLast]
        refine betaTrunc_dyadic_int fun m hm => ?_
        have hle1 : expAt N m ≤ expAt N (k - 1) := expAt_mono_k N (by omega)
        dsimp only [E_denom]
        split_ifs with hN0
        · subst hN0; exact hle1
        · refine le_trans hle1 ?_
          dsimp only [expAt]
          have hkr : radix k = radix (k - 1) ^ (k + 1) := by
            have := radix_succ (k - 1)
            rwa [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega] at this
          rw [hkr, ← pow_mul]
          refine Nat.pow_le_pow_right (radix_pos (k - 1)) ?_
          have hN1 : 1 ≤ N := by omega
          have hk1 : 1 ≤ k := by omega
          rw [show N - 1 + 1 = N by omega]
          calc N + 1 ≤ N + N := by omega
            _ = 2 * N := by omega
            _ ≤ (k + 1) * N := Nat.mul_le_mul_right N (by omega)
      · simp only [a, Fin.snoc_castSucc, aInit]
        refine betaTrunc_dyadic_int fun m hm => ?_
        have hjlt := j.isLt
        have hN_ne : N ≠ 0 := by omega
        dsimp only [E_denom]
        rw [if_neg hN_ne]
        exact le_trans (expAt_mono_k j.val (by omega)) (expAt_mono_i (by omega) k)
    have hQ_int : ∃ z : ℤ, (2 : ℝ) ^ (d * E_denom) * MvPolynomial.aeval a Q = (z : ℝ) := by
      choose zf hzf using ha_int
      have hsum : MvPolynomial.aeval a Q =
          ∑ α ∈ Q.support, ((Q.coeff α : ℤ) : ℝ) * ∏ i : Fin (N + 1), a i ^ α i := by
        conv_lhs => rw [Q.as_sum]
        simp only [map_sum, MvPolynomial.aeval_monomial, eq_intCast, Finsupp.prod]
        refine Finset.sum_congr rfl fun α _ => ?_
        congr 1
        rw [Finset.prod_subset (Finset.subset_univ _)]
        intro i _ hi; rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
      rw [hsum, Finset.mul_sum]
      refine ⟨∑ α ∈ Q.support, Q.coeff α *
          ((2 ^ ((d - ∑ i : Fin (N + 1), α i) * E_denom) : ℕ) : ℤ) *
          ∏ i : Fin (N + 1), zf i ^ α i, ?_⟩
      push_cast
      refine Finset.sum_congr rfl fun α hα => ?_
      have hdeg_le : ∑ i : Fin (N + 1), α i ≤ d := by
        have h1 : ∑ i : Fin (N + 1), α i = ∑ i ∈ α.support, α i := by
          symm
          exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
            Finsupp.notMem_support_iff.mp hi
        rw [h1]
        exact Finset.le_sup (f := fun β : Fin (N + 1) →₀ ℕ => ∑ i ∈ β.support, β i) hα
      have hprod_eq : (2 : ℝ) ^ ((∑ i : Fin (N + 1), α i) * E_denom) *
          ∏ i : Fin (N + 1), a i ^ α i = ∏ i : Fin (N + 1), (zf i : ℝ) ^ α i := by
        rw [Finset.sum_mul, ← Finset.prod_pow_eq_pow_sum]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [mul_comm (α i) E_denom, pow_mul, ← mul_pow, hzf i]
      have hexp : (2 : ℝ) ^ (d * E_denom) =
          (2 : ℝ) ^ ((d - ∑ i : Fin (N + 1), α i) * E_denom) *
          (2 : ℝ) ^ ((∑ i : Fin (N + 1), α i) * E_denom) := by
        rw [← pow_add, ← add_mul, Nat.sub_add_cancel hdeg_le]
      calc (2 : ℝ) ^ (d * E_denom) * (((Q.coeff α : ℤ) : ℝ) * ∏ i : Fin (N + 1), a i ^ α i)
          = ((Q.coeff α : ℤ) : ℝ) * (2 : ℝ) ^ ((d - ∑ i : Fin (N + 1), α i) * E_denom) *
              ((2 : ℝ) ^ ((∑ i : Fin (N + 1), α i) * E_denom) * ∏ i : Fin (N + 1), a i ^ α i) := by
            rw [hexp]; ring
        _ = ((Q.coeff α : ℤ) : ℝ) * (2 : ℝ) ^ ((d - ∑ i : Fin (N + 1), α i) * E_denom) *
              ∏ i : Fin (N + 1), (zf i : ℝ) ^ α i := by rw [hprod_eq]
    obtain ⟨z, hz⟩ := hQ_int
    have hz_ne : z ≠ 0 := by
      intro hz0
      rw [hz0, Int.cast_zero] at hz
      have := mul_eq_zero.mp hz
      rcases this with h1 | h2
      · exact (by positivity : (0 : ℝ) < (2 : ℝ) ^ (d * E_denom)).ne' h1
      · exact ha_ne0 h2
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (d * E_denom) * |MvPolynomial.aeval a Q| := by
      have : (1 : ℝ) ≤ |(z : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hz_ne
        exact_mod_cast h1
      rw [← hz, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (d * E_denom))] at this
      exact this
    have hE_le : d * E_denom ≤ expAt N k := by
      by_contra hlt
      have h0 : expAt N k - d * E_denom = 0 := by omega
      rw [h0, pow_zero, mul_one] at hbd_final
      linarith [abs_nonneg c₀]
    have hlt1 : (2 : ℝ) ^ (d * E_denom) * |MvPolynomial.aeval a Q| < 1 := by
      have hpow : (2 : ℝ) ^ (d * E_denom) * (1 / 2 : ℝ) ^ expAt N k =
          (1 / 2 : ℝ) ^ (expAt N k - d * E_denom) := by
        have h1 : (1 / 2 : ℝ) ^ expAt N k =
            (1 / 2 : ℝ) ^ (d * E_denom) * (1 / 2 : ℝ) ^ (expAt N k - d * E_denom) := by
          rw [← pow_add, Nat.add_sub_of_le hE_le]
        rw [h1, ← mul_assoc, ← mul_pow]
        norm_num
      calc (2 : ℝ) ^ (d * E_denom) * |MvPolynomial.aeval a Q|
          ≤ (2 : ℝ) ^ (d * E_denom) * ((3 * |c₀| + 1) * (1 / 2 : ℝ) ^ expAt N k) :=
            mul_le_mul_of_nonneg_left ha_upper (by positivity)
        _ = (3 * |c₀| + 1) * ((2 : ℝ) ^ (d * E_denom) * (1 / 2 : ℝ) ^ expAt N k) := by ring
        _ = (3 * |c₀| + 1) * (1 / 2 : ℝ) ^ (expAt N k - d * E_denom) := by rw [hpow]
        _ < 1 := hbd_final
    linarith

private lemma beta_algIndep_complex (N : ℕ) :
    AlgebraicIndependent ℚ (fun i : Fin N => (beta i : ℂ)) := by
  rw [algebraicIndependent_iff]
  intro Q hQ
  by_contra hQne
  -- Clear denominators of `Q : MvPolynomial (Fin N) ℚ`.
  set D : ℕ := ∏ α ∈ Q.support, (Q.coeff α).den
  have hD_pos : 0 < D := Finset.prod_pos fun α _ => (Q.coeff α).den_pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_pos)
  let Qz : MvPolynomial (Fin N) ℤ :=
    ∑ α ∈ Q.support, MvPolynomial.monomial α
      ((Q.coeff α).num * ((D / (Q.coeff α).den : ℕ) : ℤ))
  have hmap : MvPolynomial.map (Int.castRingHom ℚ) Qz = MvPolynomial.C (D : ℚ) * Q := by
    ext α
    simp only [Qz, map_sum, MvPolynomial.map_monomial, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_C_mul]
    rw [Finset.sum_ite_eq']
    split_ifs with hα
    · have hdvd : (Q.coeff α).den ∣ D := Finset.dvd_prod_of_mem _ hα
      have hmul : ((D / (Q.coeff α).den : ℕ) : ℚ) * ((Q.coeff α).den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hden_ne : ((Q.coeff α).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Q.coeff α).den_nz
      simp only [eq_intCast, Int.cast_mul, Int.cast_natCast]
      have hq : Q.coeff α = ((Q.coeff α).num : ℚ) / ((Q.coeff α).den : ℚ) := (Rat.num_div_den _).symm
      calc ((Q.coeff α).num : ℚ) * ((D / (Q.coeff α).den : ℕ) : ℚ)
          = ((Q.coeff α).num : ℚ) / ((Q.coeff α).den : ℚ) *
              (((D / (Q.coeff α).den : ℕ) : ℚ) * ((Q.coeff α).den : ℚ)) := by field_simp
        _ = Q.coeff α * (D : ℚ) := by rw [← hq, hmul]
        _ = (D : ℚ) * Q.coeff α := mul_comm _ _
    · rw [MvPolynomial.notMem_support_iff.mp hα, mul_zero]
  have hQz_ne : Qz ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hmap
    have : MvPolynomial.C (D : ℚ) = 0 ∨ Q = 0 := mul_eq_zero.mp hmap.symm
    rcases this with hC | hQ0
    · exact hD_ne (MvPolynomial.C_eq_zero.mp hC)
    · exact hQne hQ0
  have hQz_zero : MvPolynomial.aeval (fun i : Fin N => beta i) Qz = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero]
    have h1 : ∀ r : MvPolynomial (Fin N) ℤ,
        ((MvPolynomial.aeval (fun i : Fin N => beta i) r : ℝ) : ℂ) =
          MvPolynomial.aeval (fun i : Fin N => (beta i : ℂ)) (MvPolynomial.map (Int.castRingHom ℚ) r) := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C a => simp
      | add p q ihp ihq => simp [ihp, ihq]
      | mul_X p j ih => simp [ih]
    rw [h1 Qz, hmap, map_mul, hQ, mul_zero]
  exact aeval_beta_int_ne_zero N Qz hQz_ne hQz_zero

/-! ### Section 4: Krull height argument (`∃ j, I ∩ ℂ[X_j] = {0}`) -/

private lemma exists_linear_mem_prime_of_univ_poly {n : ℕ} {j : Fin n}
    {𝔭 : Ideal (MvPolynomial (Fin n) ℂ)} [h𝔭 : 𝔭.IsPrime]
    {q : Polynomial ℂ} (hq : q ≠ 0) (hmem : Polynomial.aeval (MvPolynomial.X j) q ∈ 𝔭) :
    ∃ a : ℂ, MvPolynomial.X j - MvPolynomial.C a ∈ 𝔭 := by
  induction hd : q.natDegree using Nat.strong_induction_on generalizing q with
  | h d ih =>
    by_cases hd0 : d = 0
    · exfalso
      have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (hd.trans hd0)
      have hcoeff : q.coeff 0 ≠ 0 := by
        intro hc; rw [hc, map_zero] at hqC; exact hq hqC
      rw [hqC, Polynomial.aeval_C] at hmem
      have hunit : IsUnit (MvPolynomial.C (q.coeff 0) : MvPolynomial (Fin n) ℂ) :=
        (IsUnit.mk0 _ hcoeff).map MvPolynomial.C
      exact h𝔭.ne_top (Ideal.eq_top_of_isUnit_mem 𝔭 hmem hunit)
    · have hdeg_ne : q.degree ≠ 0 := by
        intro h0
        have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
        omega
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q hdeg_ne
      obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hq₁_ne : q₁ ≠ 0 := by rintro rfl; simp at hq₁; exact hq hq₁
      have hdeg₁ : q₁.natDegree < d := by
        have hmul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq₁_ne
        rw [← hq₁, Polynomial.natDegree_X_sub_C] at hmul
        omega
      rw [hq₁, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hmem
      rcases h𝔭.mem_or_mem hmem with hlin | hrest
      · exact ⟨r, hlin⟩
      · exact ih q₁.natDegree hdeg₁ hq₁_ne hrest rfl

private lemma exists_var_disjoint_ideal {n : ℕ} (hn : 0 < n)
    {T : Finset (MvPolynomial (Fin n) ℂ)} (hT : T.card ≤ n - 1)
    (hI_ne : Ideal.span (T : Set (MvPolynomial (Fin n) ℂ)) ≠ ⊤) :
    ∃ j : Fin n, ∀ q : Polynomial ℂ, q ≠ 0 →
      Polynomial.aeval (MvPolynomial.X j) q ∉ Ideal.span (T : Set (MvPolynomial (Fin n) ℂ)) := by
  set I := Ideal.span (T : Set (MvPolynomial (Fin n) ℂ))
  by_contra hbad
  push_neg at hbad
  choose q hq_ne hq_mem using hbad
  obtain ⟨𝔪, h𝔪_max, hI𝔪⟩ := Ideal.exists_le_maximal I hI_ne
  have h𝔪_prime : 𝔪.IsPrime := h𝔪_max.isPrime
  -- Every prime `𝔭` with `I ≤ 𝔭` is maximal (of the form `ker (aeval a)`).
  have hprime_eq_ker : ∀ (𝔭 : Ideal (MvPolynomial (Fin n) ℂ)) [𝔭.IsPrime], I ≤ 𝔭 →
      ∃ a : Fin n → ℂ, 𝔭 = RingHom.ker (MvPolynomial.aeval a) ∧ 𝔭.IsMaximal := by
    intro 𝔭 h𝔭 hI𝔭
    have hlin : ∀ j : Fin n, ∃ a : ℂ, MvPolynomial.X j - MvPolynomial.C a ∈ 𝔭 := fun j =>
      exists_linear_mem_prime_of_univ_poly (hq_ne j) (hI𝔭 (hq_mem j))
    choose a ha using hlin
    have hker_le : RingHom.ker (MvPolynomial.aeval a) ≤ 𝔭 := by
      intro p hp
      rw [RingHom.mem_ker] at hp
      -- Write `p` in terms of `X j - C (a j)` via `p = p(X) - p(a)`.
      have hshift : ∀ r : MvPolynomial (Fin n) ℂ, r - MvPolynomial.C (MvPolynomial.aeval a r) ∈ 𝔭 := by
        intro r
        induction r using MvPolynomial.induction_on with
        | C c => simp
        | add p₁ p₂ ih₁ ih₂ =>
          have : p₁ + p₂ - MvPolynomial.C (MvPolynomial.aeval a (p₁ + p₂)) =
              (p₁ - MvPolynomial.C (MvPolynomial.aeval a p₁)) +
              (p₂ - MvPolynomial.C (MvPolynomial.aeval a p₂)) := by simp; ring
          rw [this]; exact 𝔭.add_mem ih₁ ih₂
        | mul_X p₁ j ih =>
          have : p₁ * MvPolynomial.X j - MvPolynomial.C (MvPolynomial.aeval a (p₁ * MvPolynomial.X j)) =
              (p₁ - MvPolynomial.C (MvPolynomial.aeval a p₁)) * MvPolynomial.X j +
              MvPolynomial.C (MvPolynomial.aeval a p₁) * (MvPolynomial.X j - MvPolynomial.C (a j)) := by
            simp; ring
          rw [this]
          exact 𝔭.add_mem (𝔭.mul_mem_right _ ih) (𝔭.mul_mem_left _ (ha j))
      have hp' := hshift p
      rw [hp, map_zero, sub_zero] at hp'
      exact hp'
    have hker_max : (RingHom.ker (MvPolynomial.aeval a : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ).toRingHom).IsMaximal := by
      apply RingHom.ker_isMaximal_of_surjective
      intro c; exact ⟨MvPolynomial.C c, by simp⟩
    have heq : RingHom.ker (MvPolynomial.aeval a : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ).toRingHom = 𝔭 :=
      (hker_max.eq_of_le h𝔭.ne_top hker_le)
    exact ⟨a, heq.symm, heq ▸ hker_max⟩
  obtain ⟨a, h𝔪_ker, _⟩ := hprime_eq_ker 𝔪 hI𝔪
  -- Hence `𝔪` is a minimal prime over `I`.
  have h𝔪_min : 𝔪 ∈ I.minimalPrimes := by
    refine ⟨⟨h𝔪_prime, hI𝔪⟩, ?_⟩
    intro 𝔭 ⟨h𝔭_prime, hI𝔭⟩ h𝔭𝔪
    have := h𝔭_prime
    obtain ⟨_, _, h𝔭_max⟩ := hprime_eq_ker 𝔭 hI𝔭
    exact le_of_eq (h𝔭_max.eq_of_le h𝔪_prime.ne_top h𝔭𝔪).symm
  -- Upper bound on `𝔪.height` via Krull's height theorem.
  have hheight_le : 𝔪.height ≤ (n - 1 : ℕ) := by
    have h1 := Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes I 𝔪 h𝔪_min
    have h3 : I.spanRank.toENat ≤ (T.card : ℕ∞) := by
      rw [I.spanRank_toENat_eq_iInf_finset_card]
      exact iInf_le_of_le ⟨T, rfl⟩ le_rfl
    have h4 : (T.card : ℕ∞) ≤ ((n - 1 : ℕ) : ℕ∞) := by exact_mod_cast hT
    exact h1.trans (h3.trans h4)
  -- Lower bound on `𝔪.height` via explicit chain of `n + 1` prime ideals.
  let ev : Fin (n + 1) → MvPolynomial (Fin n) ℂ →+* MvPolynomial (Fin n) ℂ := fun k =>
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun j : Fin n => if j.val < k.val then MvPolynomial.C (a j) else MvPolynomial.X j)
  let Pchain : Fin (n + 1) → PrimeSpectrum (MvPolynomial (Fin n) ℂ) := fun k =>
    ⟨RingHom.ker (ev k), RingHom.ker_isPrime (ev k)⟩
  have hstrict : StrictMono Pchain := by
    intro k₁ k₂ hlt
    change RingHom.ker (ev k₁) < RingHom.ker (ev k₂)
    have hcomp : (ev k₂).comp (ev k₁) = ev k₂ := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [ev]
      · intro j
        simp only [RingHom.comp_apply, ev, MvPolynomial.eval₂Hom_X']
        split_ifs with h1 h2 h2
        · simp
        · omega
        · simp [h2]
        · simp [h2]
    refine lt_of_le_of_ne ?_ ?_
    · intro p hp
      rw [RingHom.mem_ker] at hp ⊢
      have := RingHom.congr_fun hcomp p
      rw [RingHom.comp_apply, hp, map_zero] at this
      exact this.symm
    · intro heq
      let j₀ : Fin n := ⟨k₁.val, by omega⟩
      have hmem2 : MvPolynomial.X j₀ - MvPolynomial.C (a j₀) ∈ RingHom.ker (ev k₂) := by
        rw [RingHom.mem_ker]
        dsimp only [ev]
        simp [j₀, show k₁.val < k₂.val from hlt]
      rw [← heq, RingHom.mem_ker] at hmem2
      dsimp only [ev] at hmem2
      simp only [map_sub, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, j₀, lt_irrefl,
        ↓reduceIte] at hmem2
      have hne0 : (MvPolynomial.X j₀ - MvPolynomial.C (a j₀) : MvPolynomial (Fin n) ℂ) ≠ 0 := by
        intro h0
        have := congrArg (MvPolynomial.coeff (Finsupp.single j₀ 1)) h0
        simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C,
          (Finsupp.single_ne_zero.mpr one_ne_zero).symm] at this
      exact hne0 hmem2
  let ser : LTSeries (PrimeSpectrum (MvPolynomial (Fin n) ℂ)) :=
    { length := n, toFun := Pchain, step := fun i => hstrict (by
        rw [Fin.lt_iff_val_lt_val]; simp) }
  have hlast_le : ser.last ≤ (⟨𝔪, h𝔪_prime⟩ : PrimeSpectrum (MvPolynomial (Fin n) ℂ)) := by
    change RingHom.ker (ev (Fin.last n)) ≤ 𝔪
    rw [h𝔪_ker]
    intro p hp
    rw [RingHom.mem_ker] at hp ⊢
    have hevn_hom : ev (Fin.last n) = MvPolynomial.C.comp (MvPolynomial.aeval a : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [ev]
      · intro j; simp [ev, j.isLt]
    have hevn := RingHom.congr_fun hevn_hom p
    rw [hevn, RingHom.comp_apply] at hp
    exact MvPolynomial.C_eq_zero.mp hp
  have hheight_ge : (n : ℕ∞) ≤ 𝔪.height := by
    have heq : 𝔪.height = Order.height (⟨𝔪, h𝔪_prime⟩ : PrimeSpectrum (MvPolynomial (Fin n) ℂ)) :=
      PrimeSpectrum.height_eq_orderHeight ⟨𝔪, h𝔪_prime⟩
    rw [heq, Order.height]
    exact le_iSup₂_of_le ser hlast_le le_rfl
  have hcontra : (n : ℕ∞) ≤ ((n - 1 : ℕ) : ℕ∞) := hheight_ge.trans hheight_le
  have hnat : n ≤ n - 1 := by exact_mod_cast hcontra
  omega

/-! ### Section 5: Transcendence degree contradiction for `mo-198304` -/

private lemma isAlgebraic_adjoin_intermediateField (s : Set ℂ) :
    let E := IntermediateField.adjoin ℚ s
    let sE : Set E := Subtype.val ⁻¹' s
    Algebra.IsAlgebraic (Algebra.adjoin ℚ sE) E := by
  intro E sE
  -- Show `{x : E | ∃ p q : Algebra.adjoin ℚ sE, q ≠ 0 ∧ (q : E) * x = (p : E)}` is a subfield containing `sE`.
  let A := Algebra.adjoin ℚ sE
  let F : IntermediateField ℚ E :=
    { carrier := {x : E | ∃ p q : A, q ≠ 0 ∧ (q : E) * x = (p : E)}
      mul_mem' := by
        rintro x y ⟨px, qx, hqx, hx⟩ ⟨py, qy, hqy, hy⟩
        refine ⟨px * py, qx * qy, mul_ne_zero hqx hqy, ?_⟩
        push_cast
        calc (qx : E) * (qy : E) * (x * y) = ((qx : E) * x) * ((qy : E) * y) := by ring
          _ = (px : E) * (py : E) := by rw [hx, hy]
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro x y ⟨px, qx, hqx, hx⟩ ⟨py, qy, hqy, hy⟩
        refine ⟨px * qy + py * qx, qx * qy, mul_ne_zero hqx hqy, ?_⟩
        push_cast
        calc (qx : E) * (qy : E) * (x + y) =
              ((qx : E) * x) * (qy : E) + ((qy : E) * y) * (qx : E) := by ring
          _ = (px : E) * (qy : E) + (py : E) * (qx : E) := by rw [hx, hy]
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      inv_mem' := by
        rintro x ⟨px, qx, hqx, hx⟩
        by_cases hx0 : x = 0
        · rw [hx0, inv_zero]; exact ⟨0, 1, one_ne_zero, by simp⟩
        · have hpx : px ≠ 0 := by
            intro h0
            rw [h0, ZeroMemClass.coe_zero] at hx
            have hqxE : (qx : E) ≠ 0 := by exact_mod_cast hqx
            exact hx0 ((mul_eq_zero.mp hx).resolve_left hqxE)
          refine ⟨qx, px, hpx, ?_⟩
          have hpxE : (px : E) ≠ 0 := by exact_mod_cast hpx
          rw [← hx, mul_assoc, mul_inv_cancel₀ hx0, mul_one]
      algebraMap_mem' := fun r => ⟨algebraMap ℚ A r, 1, one_ne_zero, by simp⟩ }
  have hF_top : F = ⊤ := by
    -- Map `F` into `IntermediateField ℚ ℂ` via `E.val`.
    have hle : E ≤ F.map E.val := by
      rw [IntermediateField.adjoin_le_iff]
      intro c hc
      have hcE : c ∈ E := IntermediateField.subset_adjoin ℚ s hc
      refine ⟨⟨c, hcE⟩, ?_, rfl⟩
      refine ⟨⟨⟨c, hcE⟩, Algebra.subset_adjoin hc⟩, 1, one_ne_zero, by simp⟩
    ext x
    simp only [IntermediateField.mem_top, iff_true]
    obtain ⟨y, hyF, hyx⟩ := hle x.2
    have : y = x := Subtype.ext hyx
    exact this ▸ hyF
  refine ⟨fun x => ?_⟩
  have hxF : x ∈ F := hF_top.symm ▸ trivial
  rcases hxF with ⟨p, q, hq, hqx⟩
  refine ⟨Polynomial.C q * Polynomial.X - Polynomial.C p, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun r => r.coeff 1) h0
    simp at h1
    exact hq h1
  · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    exact sub_eq_zero.mpr hqx

private lemma trdeg_intermediateField_le_finset (s : Finset ℂ) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (s : Set ℂ)) ≤ (s.card : Cardinal) := by
  let E := IntermediateField.adjoin ℚ (s : Set ℂ)
  let sE : Set E := Subtype.val ⁻¹' (s : Set ℂ)
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ sE) E := isAlgebraic_adjoin_intermediateField (s : Set ℂ)
  have h1 : Algebra.trdeg ℚ E ≤ #sE := Algebra.IsAlgebraic.trdeg_le_cardinalMk ℚ sE
  have h2 : #sE ≤ #(s : Type) :=
    Cardinal.mk_le_of_injective (f := fun x : sE => (⟨(x.1 : ℂ), Finset.mem_coe.mp x.2⟩ : s))
      (fun x y h => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h)))
  rw [Cardinal.mk_coe_finset] at h2
  exact h1.trans h2

private lemma examplePolynomial_ne_C {n : ℕ} (hn : 0 < n) (c : ℂ) :
    examplePolynomial n ≠ MvPolynomial.C c := by
  intro heq
  let j0 : Fin n := ⟨0, hn⟩
  let k0 : Fin (degreeBound n) := ⟨0, by dsimp only [degreeBound]; positivity⟩
  have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single j0 1)) heq
  rw [MvPolynomial.coeff_C, if_neg (Finsupp.single_ne_zero.mpr one_ne_zero).symm] at hcoeff
  dsimp only [examplePolynomial] at hcoeff
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul] at hcoeff
  have hterm : ∀ (j : Fin n) (k : Fin (degreeBound n)),
      MvPolynomial.coeff (Finsupp.single j0 1) ((MvPolynomial.X j : MvPolynomial (Fin n) ℂ) ^ (k.val + 1)) =
      if j = j0 ∧ k = k0 then 1 else 0 := by
    intro j k
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso
      have h1' := Finsupp.ext_iff.mp h1 j
      simp only [Finsupp.single_eq_same] at h1'
      by_cases hj : j = j0
      · subst hj
        simp only [Finsupp.single_eq_same] at h1'
        apply h2; exact ⟨rfl, Fin.ext (by dsimp only [k0]; omega)⟩
      · simp only [Finsupp.single_apply, if_neg (Ne.symm hj)] at h1'
        omega
    · exfalso
      rcases h2 with ⟨rfl, rfl⟩
      exact h1 rfl
    · rfl
  simp_rw [hterm] at hcoeff
  simp only [mul_ite, mul_one, mul_zero] at hcoeff
  have hsum : (∑ j : Fin n, ∑ k : Fin (degreeBound n),
      if j = j0 ∧ k = k0 then (beta (j.val * degreeBound n + k.val) : ℂ) else 0) =
      (beta 0 : ℂ) := by
    rw [Finset.sum_eq_single j0]
    · rw [Finset.sum_eq_single k0]
      · simp [j0, k0]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum] at hcoeff
  have h0 : beta 0 = 0 := Complex.ofReal_eq_zero.mp hcoeff
  exact (beta_pos 0).ne' h0

private lemma support_card_le_of_totalDegree_le {n d : ℕ}
    (p : MvPolynomial (Fin n) ℂ) (hp : p.totalDegree ≤ d) :
    p.support.card ≤ (d + 1) ^ n := by
  let f : (Fin n →₀ ℕ) → (Fin n → Fin (d + 1)) := fun α j =>
    if h : α j < d + 1 then ⟨α j, h⟩ else ⟨0, Nat.succ_pos d⟩
  have hinj : Set.InjOn f (p.support : Set (Fin n →₀ ℕ)) := by
    intro α hα β hβ heq
    have hα_lt : ∀ j : Fin n, α j < d + 1 := by
      intro j
      have h1 : α j ≤ ∑ i ∈ α.support, α i := by
        by_cases hj : j ∈ α.support
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
        · rw [Finsupp.notMem_support_iff.mp hj]; exact Nat.zero_le _
      have h2 : ∑ i ∈ α.support, α i ≤ p.totalDegree := by
        rw [MvPolynomial.totalDegree]
        exact Finset.le_sup (f := fun γ : Fin n →₀ ℕ => ∑ i ∈ γ.support, γ i) hα
      omega
    have hβ_lt : ∀ j : Fin n, β j < d + 1 := by
      intro j
      have h1 : β j ≤ ∑ i ∈ β.support, β i := by
        by_cases hj : j ∈ β.support
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
        · rw [Finsupp.notMem_support_iff.mp hj]; exact Nat.zero_le _
      have h2 : ∑ i ∈ β.support, β i ≤ p.totalDegree := by
        rw [MvPolynomial.totalDegree]
        exact Finset.le_sup (f := fun γ : Fin n →₀ ℕ => ∑ i ∈ γ.support, γ i) hβ
      omega
    ext j
    have hj := congrFun heq j
    dsimp only [f] at hj
    rw [dif_pos (hα_lt j), dif_pos (hβ_lt j)] at hj
    exact congrArg Fin.val hj
  calc p.support.card = (p.support.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
    _ = (d + 1) ^ n := by simp [Fintype.card_pi]

/-- Given an ideal `IK` in `MvPolynomial (Fin n) K` containing no nonzero univariate polynomial in
`X j`, there exists a `K`-linear map `ψ : MvPolynomial (Fin n) K →ₗ[K] (Fin D → K)` vanishing on
`IK` and mapping `X j ^ (k + 1)` to `Pi.single k 1`. -/
private lemma exists_linear_proj_of_ideal_disjoint {K : Type*} [Field K] {n D : ℕ}
    (j : Fin n) (IK : Ideal (MvPolynomial (Fin n) K))
    (hdisj : ∀ q : Polynomial K, q ≠ 0 → Polynomial.aeval (MvPolynomial.X j) q ∉ IK) :
    ∃ ψ : MvPolynomial (Fin n) K →ₗ[K] (Fin D → K),
      (∀ p ∈ IK, ψ p = 0) ∧
      (∀ k k' : Fin D, ψ (MvPolynomial.X j ^ (k.val + 1)) k' = if k' = k then 1 else 0) := by
  classical
  let Q := MvPolynomial (Fin n) K ⧸ IK.restrictScalars K
  let mk : MvPolynomial (Fin n) K →ₗ[K] Q := Submodule.mkQ (IK.restrictScalars K)
  let v : Fin D → Q := fun k => mk (MvPolynomial.X j ^ (k.val + 1))
  have hv_li : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmk : mk (∑ k : Fin D, MvPolynomial.C (c k) * MvPolynomial.X j ^ (k.val + 1)) = 0 := by
      rw [map_sum]
      simpa only [v, ← LinearMap.map_smul, MvPolynomial.smul_eq_C_mul] using hc
    have hmem : (∑ k : Fin D, MvPolynomial.C (c k) * MvPolynomial.X j ^ (k.val + 1)) ∈ IK := by
      exact (Submodule.Quotient.mk_eq_zero (IK.restrictScalars K)).mp hmk
    let q : Polynomial K := ∑ k : Fin D, Polynomial.C (c k) * Polynomial.X ^ (k.val + 1)
    have hq_aeval : Polynomial.aeval (MvPolynomial.X j) q =
        ∑ k : Fin D, MvPolynomial.C (c k) * MvPolynomial.X j ^ (k.val + 1) := by
      simp [q, map_sum, map_mul, map_pow]
    rw [← hq_aeval] at hmem
    have hq0 : q = 0 := by
      by_contra hqne
      exact hdisj q hqne hmem
    intro k
    have hck := congrArg (fun r => r.coeff (k.val + 1)) hq0
    simp only [q, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hck
    rw [Finset.sum_eq_single k] at hck
    · simpa using hck
    · intro k' _ hk'; rw [if_neg (by intro h; exact hk' (Fin.ext (by omega)))]
    · intro h; exact absurd (Finset.mem_univ _) h
  let b := Module.Basis.span hv_li
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span K (Set.range v))
  let proj : Q →ₗ[K] Submodule.span K (Set.range v) := Submodule.linearProjOfIsCompl _ W hW
  let φ : Q →ₗ[K] (Fin D → K) :=
    (Finsupp.linearEquivFunOnFinite K K (Fin D)).toLinearMap.comp (b.repr.toLinearMap.comp proj)
  refine ⟨φ.comp mk, ?_, ?_⟩
  · intro p hp
    have h0 : mk p = 0 := (Submodule.Quotient.mk_eq_zero (IK.restrictScalars K)).mpr hp
    simp [h0]
  · intro k k'
    rw [LinearMap.comp_apply]
    change φ (v k) k' = _
    dsimp only [φ]
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    have hmem_span : v k ∈ Submodule.span K (Set.range v) := Submodule.subset_span ⟨k, rfl⟩
    have hproj : proj (v k) = ⟨v k, hmem_span⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hW ⟨v k, hmem_span⟩
    rw [hproj]
    have hbk : (⟨v k, hmem_span⟩ : Submodule.span K (Set.range v)) = b k := by simp [b]
    rw [hbk]
    change (Finsupp.linearEquivFunOnFinite K K (Fin D)) (b.repr (b k)) k' = _
    rw [b.repr_self]
    simp [Finsupp.single_apply, eq_comm]

end OMA.MO198304Proof

open MvPolynomial OMA.S_mo_198304 OMA.MO198304Proof in
open scoped Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_198304.main := by
  classical
  intro n hn
  refine ⟨examplePolynomial_ne_C hn, ?_⟩
  intro m f hdeg hI_ne hmem
  set I := Ideal.span (Set.range f)
  -- Filter out zero generators; every nonzero generator has `totalDegree ≥ 1`.
  let s_nz : Finset (Fin m) := Finset.univ.filter (fun i => f i ≠ 0)
  let T : Finset (MvPolynomial (Fin n) ℂ) := s_nz.image f
  have hI_eq : I = Ideal.span (T : Set (MvPolynomial (Fin n) ℂ)) := by
    dsimp only [I, T]
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases h0 : f i = 0
      · rw [h0]; exact Ideal.zero_mem _
      · exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩, rfl⟩))
    · rw [Ideal.span_le]
      rintro _ h
      rw [Finset.mem_coe, Finset.mem_image] at h
      rcases h with ⟨i, _, rfl⟩
      exact Ideal.subset_span ⟨i, rfl⟩
  have hdeg_pos : ∀ i ∈ s_nz, 1 ≤ (f i).totalDegree := by
    intro i hi
    have hne : f i ≠ 0 := (Finset.mem_filter.mp hi).2
    by_contra h0
    have hd0 : (f i).totalDegree = 0 := by omega
    have hfc : f i = MvPolynomial.C ((f i).coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
    have hc_ne : (f i).coeff 0 ≠ 0 := by
      intro hc; rw [hc, map_zero] at hfc; exact hne hfc
    have hunit : IsUnit (f i) := by rw [hfc]; exact (IsUnit.mk0 _ hc_ne).map MvPolynomial.C
    exact hI_ne (Ideal.eq_top_of_isUnit_mem I (Ideal.subset_span ⟨i, rfl⟩) hunit)
  have hT_card : T.card ≤ n - 1 := by
    calc T.card ≤ s_nz.card := Finset.card_image_le
      _ = ∑ _i ∈ s_nz, 1 := by simp
      _ ≤ ∑ i ∈ s_nz, (f i).totalDegree := Finset.sum_le_sum hdeg_pos
      _ ≤ ∑ i : Fin m, (f i).totalDegree := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = n - 1 := hdeg
  have hT_deg : ∀ g ∈ T, g.totalDegree ≤ n - 1 := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨i, _, rfl⟩
    calc (f i).totalDegree ≤ ∑ j : Fin m, (f j).totalDegree :=
          Finset.single_le_sum (f := fun j => (f j).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ = n - 1 := hdeg
  -- Find a variable `j : Fin n` with `I ∩ ℂ[X_j] = {0}`.
  rw [hI_eq] at hI_ne hmem
  obtain ⟨j, hj⟩ := exists_var_disjoint_ideal hn hT_card hI_ne
  -- Collect all coefficients of all generators `g ∈ T` into a finite set `S : Finset ℂ`.
  let S : Finset ℂ := T.biUnion fun g => g.support.image g.coeff
  set D := degreeBound n
  have hS_card : S.card < D := by
    have h1 : S.card ≤ ∑ g ∈ T, (g.support.image g.coeff).card := Finset.card_biUnion_le
    have h2 : ∀ g ∈ T, (g.support.image g.coeff).card ≤ (n + 1) ^ n := by
      intro g hg
      calc (g.support.image g.coeff).card ≤ g.support.card := Finset.card_image_le
        _ ≤ (n - 1 + 1) ^ n := support_card_le_of_totalDegree_le g (hT_deg g hg)
        _ ≤ (n + 1) ^ n := Nat.pow_le_pow_left (by omega) n
    have h3 : S.card ≤ T.card * (n + 1) ^ n := by
      calc S.card ≤ ∑ g ∈ T, (g.support.image g.coeff).card := h1
        _ ≤ ∑ _g ∈ T, (n + 1) ^ n := Finset.sum_le_sum h2
        _ = T.card * (n + 1) ^ n := by simp
    have h4 : T.card * (n + 1) ^ n ≤ n * (n + 1) ^ n := Nat.mul_le_mul_right _ (by omega)
    dsimp only [D, degreeBound]
    omega
  -- Build the coefficient subfield `K = ℚ(S)` and lift generators `T` to `MvPolynomial (Fin n) K`.
  let K := IntermediateField.adjoin ℚ (S : Set ℂ)
  have hg_mem_K : ∀ g ∈ T, ∀ α : Fin n →₀ ℕ, g.coeff α ∈ K := by
    intro g hg α
    by_cases hα : α ∈ g.support
    · exact IntermediateField.subset_adjoin ℚ (S : Set ℂ)
        (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image.mpr ⟨α, hα, rfl⟩⟩))
    · rw [MvPolynomial.notMem_support_iff.mp hα]; exact K.zero_mem
  let liftK : ∀ g ∈ T, MvPolynomial (Fin n) K := fun g hg =>
    ∑ α ∈ g.support, MvPolynomial.monomial α ⟨g.coeff α, hg_mem_K g hg α⟩
  have hmap_liftK : ∀ (g : MvPolynomial (Fin n) ℂ) (hg : g ∈ T),
      MvPolynomial.map (algebraMap K ℂ) (liftK g hg) = g := by
    intro g hg
    ext α
    simp only [liftK, map_sum, MvPolynomial.map_monomial, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hα
    · rfl
    · exact (MvPolynomial.notMem_support_iff.mp hα).symm
  let TK : Set (MvPolynomial (Fin n) K) := {p | ∃ (g : MvPolynomial (Fin n) ℂ) (hg : g ∈ T), p = liftK g hg}
  let IK : Ideal (MvPolynomial (Fin n) K) := Ideal.span TK
  -- Map `IK` to `I` lies inside `I`.
  have hIK_map : ∀ p ∈ IK, MvPolynomial.map (algebraMap K ℂ) p ∈ Ideal.span (T : Set (MvPolynomial (Fin n) ℂ)) := by
    intro p hp
    refine Submodule.span_induction (p := fun p _ => MvPolynomial.map (algebraMap K ℂ) p ∈
        Ideal.span (T : Set (MvPolynomial (Fin n) ℂ))) ?_ ?_ ?_ ?_ hp
    · rintro p ⟨g, hg, rfl⟩
      rw [hmap_liftK g hg]
      exact Ideal.subset_span (Finset.mem_coe.mpr hg)
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Ideal.add_mem _ hx hy
    · intro a x _ hx; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx
  -- In `MvPolynomial (Fin n) K`, `IK` contains no nonzero univariate polynomial in `X j`.
  have hIK_disj : ∀ q : Polynomial K, q ≠ 0 → Polynomial.aeval (MvPolynomial.X j) q ∉ IK := by
    intro q hq hqmem
    have hmap_mem := hIK_map _ hqmem
    have hqC_ne : q.map (algebraMap K ℂ) ≠ 0 := by
      intro h0
      apply hq
      ext d
      have hd := congrArg (fun r => r.coeff d) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hd
      simpa using hd
    have hqC_aeval : ∀ r : Polynomial K,
        Polynomial.aeval (MvPolynomial.X j) (r.map (algebraMap K ℂ)) =
          MvPolynomial.map (algebraMap K ℂ) (Polynomial.aeval (MvPolynomial.X j) r) := by
      intro r
      induction r using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | monomial d a => simp [map_pow]
    rw [← hqC_aeval q] at hmap_mem
    exact hj _ hqC_ne hmap_mem
  obtain ⟨ψ, hψ_IK, hψ_v⟩ := exists_linear_proj_of_ideal_disjoint (D := D) j IK hIK_disj
  -- Extend `ψ` to a `ℂ`-linear map `ψC : MvPolynomial (Fin n) ℂ → (Fin D → ℂ)` vanishing on `I`.
  let ψC : MvPolynomial (Fin n) ℂ → Fin D → ℂ := fun p k =>
    ∑ α ∈ p.support, p.coeff α * ((ψ (MvPolynomial.monomial α 1) k : K) : ℂ)
  have hψC_add : ∀ p₁ p₂ k, ψC (p₁ + p₂) k = ψC p₁ k + ψC p₂ k := by
    intro p₁ p₂ k
    dsimp only [ψC]
    have hsub1 : p₁.support ⊆ (p₁.support ∪ p₂.support) := Finset.subset_union_left
    have hsub2 : p₂.support ⊆ (p₁.support ∪ p₂.support) := Finset.subset_union_right
    have hsub12 : (p₁ + p₂).support ⊆ (p₁.support ∪ p₂.support) := MvPolynomial.support_add
    rw [Finset.sum_subset hsub12 (fun α _ hα => by rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul])]
    rw [Finset.sum_subset hsub1 (fun α _ hα => by rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul])]
    rw [Finset.sum_subset hsub2 (fun α _ hα => by rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul])]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => by simp [add_mul]
  have hψC_C_mul : ∀ (c : ℂ) (p : MvPolynomial (Fin n) ℂ) (k : Fin D),
      ψC (MvPolynomial.C c * p) k = c * ψC p k := by
    intro c p k
    dsimp only [ψC]
    rw [Finset.mul_sum]
    have hsub : (MvPolynomial.C c * p).support ⊆ p.support := by
      intro α hα
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hα
      exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hα)
    rw [Finset.sum_subset hsub (fun α _ hα => by rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul])]
    refine Finset.sum_congr rfl fun α _ => by simp [mul_assoc]
  have hψC_map : ∀ (p : MvPolynomial (Fin n) K) (k : Fin D),
      ψC (MvPolynomial.map (algebraMap K ℂ) p) k = ((ψ p k : K) : ℂ) := by
    intro p k
    dsimp only [ψC]
    have hsup : (MvPolynomial.map (algebraMap K ℂ) p).support = p.support := by
      ext α
      simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    rw [hsup]
    conv_rhs => rw [p.as_sum]
    simp only [map_sum, Finset.sum_apply, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hmon : MvPolynomial.monomial α (p.coeff α) = p.coeff α • MvPolynomial.monomial α (1 : K) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [MvPolynomial.coeff_map, hmon, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
    rfl
  have hψC_zero : ∀ k : Fin D, ψC 0 k = 0 := fun k => by simp [ψC]
  have hψC_sum : ∀ {ι : Type} (s : Finset ι) (F : ι → MvPolynomial (Fin n) ℂ) (k : Fin D),
      ψC (∑ i ∈ s, F i) k = ∑ i ∈ s, ψC (F i) k := by
    intro ι s F k
    induction s using Finset.induction_on with
    | empty => simp [hψC_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hψC_add, ih]
  have hψC_I : ∀ p ∈ Ideal.span (T : Set (MvPolynomial (Fin n) ℂ)), ∀ k : Fin D, ψC p k = 0 := by
    intro p hp k
    rw [Submodule.mem_span_finset] at hp
    rcases hp with ⟨h, _, rfl⟩
    rw [hψC_sum]
    refine Finset.sum_eq_zero fun g hg => ?_
    rw [smul_eq_mul]
    have hmul : h g * g = ∑ α ∈ (h g).support,
        MvPolynomial.C ((h g).coeff α) *
          MvPolynomial.map (algebraMap K ℂ) (MvPolynomial.monomial α 1 * liftK g hg) := by
      conv_lhs =>
        arg 1
        rw [(h g).as_sum]
      conv_lhs =>
        arg 2
        rw [← hmap_liftK g hg]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_mul, MvPolynomial.map_monomial, map_one, ← mul_assoc,
        MvPolynomial.C_mul_monomial, mul_one]
    rw [hmul, hψC_sum]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [hψC_C_mul, hψC_map]
    have hmemIK : MvPolynomial.monomial α 1 * liftK g hg ∈ IK :=
      IK.mul_mem_left _ (Ideal.subset_span ⟨g, hg, rfl⟩)
    rw [hψ_IK _ hmemIK]
    simp
  -- Evaluate `ψC (examplePolynomial n) k = 0` for every `k : Fin D`.
  have hrel : ∀ k : Fin D,
      (beta (j.val * D + k.val) : ℂ) =
        - ∑ j' ∈ Finset.univ.erase j, ∑ k' : Fin D,
          (beta (j'.val * D + k'.val) : ℂ) *
            ((ψ (MvPolynomial.X j' ^ (k'.val + 1)) k : K) : ℂ) := by
    intro k
    have h0 := hψC_I (examplePolynomial n) hmem k
    change ψC (∑ j' : Fin n, ∑ k' : Fin D,
      MvPolynomial.C (beta (j'.val * D + k'.val) : ℂ) * MvPolynomial.X j' ^ (k'.val + 1)) k = 0 at h0
    rw [hψC_sum] at h0
    have hinner : ∀ j' : Fin n,
        ψC (∑ k' : Fin D, MvPolynomial.C (beta (j'.val * D + k'.val) : ℂ) *
          MvPolynomial.X j' ^ (k'.val + 1)) k =
        ∑ k' : Fin D, (beta (j'.val * D + k'.val) : ℂ) *
          ((ψ (MvPolynomial.X j' ^ (k'.val + 1)) k : K) : ℂ) := by
      intro j'
      rw [hψC_sum]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [hψC_C_mul]
      have hXmap : (MvPolynomial.X j' ^ (k'.val + 1) : MvPolynomial (Fin n) ℂ) =
          MvPolynomial.map (algebraMap K ℂ) (MvPolynomial.X j' ^ (k'.val + 1)) := by
        simp [map_pow]
      rw [hXmap, hψC_map]
    simp_rw [hinner] at h0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h0
    have hj_sum : (∑ k' : Fin D, (beta (j.val * D + k'.val) : ℂ) *
        ((ψ (MvPolynomial.X j ^ (k'.val + 1)) k : K) : ℂ)) =
        (beta (j.val * D + k.val) : ℂ) := by
      rw [Finset.sum_eq_single k]
      · rw [hψ_v k k, if_pos rfl]; simp
      · intro k' _ hk'; rw [hψ_v k' k, if_neg (Ne.symm hk')]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hj_sum] at h0
    exact eq_neg_of_add_eq_zero_left h0
  -- Collect `S` together with all `beta (j' * D + k')` for `j' ≠ j`.
  let Bother : Finset ℂ :=
    ((Finset.univ.erase j) ×ˢ (Finset.univ : Finset (Fin D))).image
      (fun p => (beta (p.1.val * D + p.2.val) : ℂ))
  let Sall : Finset ℂ := S ∪ Bother
  have hSall_card : Sall.card < n * D := by
    have hB : Bother.card ≤ (n - 1) * D := by
      calc Bother.card ≤ ((Finset.univ.erase j) ×ˢ (Finset.univ : Finset (Fin D))).card :=
            Finset.card_image_le
        _ = (Finset.univ.erase j).card * (Finset.univ : Finset (Fin D)).card := Finset.card_product _ _
        _ = (n - 1) * D := by simp [Finset.card_erase_of_mem]
    have hU : Sall.card ≤ S.card + Bother.card := Finset.card_union_le _ _
    have hsplit : D + (n - 1) * D = n * D := by
      calc D + (n - 1) * D = (1 + (n - 1)) * D := by ring
        _ = n * D := by rw [show 1 + (n - 1) = n by omega]
    omega
  -- Every `beta i` for `i < n * D` lies in `E := ℚ(Sall)`.
  let E := IntermediateField.adjoin ℚ (Sall : Set ℂ)
  have hK_le_E : K ≤ E := IntermediateField.adjoin_le_iff.mpr (by
    intro x hx
    exact IntermediateField.subset_adjoin ℚ (Sall : Set ℂ)
      (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hx))))
  have hbeta_mem_E : ∀ i : Fin (n * D), (beta i.val : ℂ) ∈ E := by
    intro i
    have hD_pos : 0 < D := by dsimp only [D, degreeBound]; positivity
    let j' : Fin n := ⟨i.val / D, Nat.div_lt_of_lt_mul (by linarith [i.isLt])⟩
    let k' : Fin D := ⟨i.val % D, Nat.mod_lt i.val hD_pos⟩
    have hi_eq : i.val = j'.val * D + k'.val := by
      dsimp only [j', k']
      have hdm := Nat.div_add_mod i.val D
      linarith
    rw [hi_eq]
    by_cases hj' : j' = j
    · subst hj'
      rw [hrel k']
      refine E.neg_mem (E.sum_mem fun j'' hj'' => E.sum_mem fun k'' _ => E.mul_mem ?_ ?_)
      · exact IntermediateField.subset_adjoin ℚ (Sall : Set ℂ)
          (Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(j'', k''),
              Finset.mem_product.mpr ⟨hj'', Finset.mem_univ _⟩, rfl⟩)))
      · exact hK_le_E (ψ (MvPolynomial.X j'' ^ (k''.val + 1)) k' : K).2
    · exact IntermediateField.subset_adjoin ℚ (Sall : Set ℂ)
        (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(j', k'),
            Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hj', Finset.mem_univ _⟩,
              Finset.mem_univ _⟩, rfl⟩)))
  -- Lift `beta` to `E` and compare transcendence degrees.
  let bE : Fin (n * D) → E := fun i => ⟨(beta i.val : ℂ), hbeta_mem_E i⟩
  have hbE_indep : AlgebraicIndependent ℚ bE := by
    have hC := beta_algIndep_complex (n * D)
    have hcomp : (fun i : Fin (n * D) => (beta i.val : ℂ)) = E.val ∘ bE := rfl
    rw [hcomp] at hC
    exact AlgebraicIndependent.of_comp E.val hC
  have hle1 : ((n * D : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ E := by
    have := hbE_indep.cardinalMk_le_trdeg
    simpa using this
  have hle2 : Algebra.trdeg ℚ E ≤ (Sall.card : Cardinal) := trdeg_intermediateField_le_finset Sall
  have hle3 : ((n * D : ℕ) : Cardinal) ≤ (Sall.card : Cardinal) := hle1.trans hle2
  have hnat : n * D ≤ Sall.card := by exact_mod_cast hle3
  omega
