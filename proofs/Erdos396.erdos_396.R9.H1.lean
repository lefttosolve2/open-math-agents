import OMAReductions.R_Erdos396_erdos_396_R9

/-!
# Proof of `Erdos396.erdos_396.R9.H1` (Binary Popcount Separation for `C(2n, n)`)

Proves `(Nat.centralBinom n).factorization 2 = (Nat.digits 2 n).sum` via Legendre's formula in
base 2 and derives the exact equivalence between `Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n`
and the binary popcount + odd-prime valuation conditions.
-/

open Finset

private lemma digits_two_succ_add_padicVal :
    ∀ n : ℕ, (Nat.digits 2 (n + 1)).sum + padicValNat 2 (n + 1) = (Nat.digits 2 n).sum + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hmod : n % 2 = 0
    · have hndvd : ¬ 2 ∣ n + 1 := by omega
      have hv0 : padicValNat 2 (n + 1) = 0 := padicValNat.eq_zero_of_not_dvd hndvd
      rw [hv0, add_zero]
      have hdiv : (n + 1) / 2 = n / 2 := by omega
      have hrem : (n + 1) % 2 = 1 := by omega
      by_cases hn0 : n = 0
      · subst hn0; simp
      · rw [Nat.digits_def' (by norm_num) (Nat.succ_pos n), Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hn0)]
        change ((n + 1) % 2 :: Nat.digits 2 ((n + 1) / 2)).sum = (n % 2 :: Nat.digits 2 (n / 2)).sum + 1
        simp only [List.sum_cons, hdiv, hrem, hmod]
        omega
    · have hrem_eq : n % 2 = 1 := by omega
      have hmul : n + 1 = 2 * (n / 2 + 1) := by omega
      have hn_pos : 0 < n := by omega
      have hdiv_lt : n / 2 < n := Nat.div_lt_self hn_pos (by norm_num)
      have hv : padicValNat 2 (n + 1) = 1 + padicValNat 2 (n / 2 + 1) := by
        rw [hmul, padicValNat.mul (by norm_num) (Nat.succ_ne_zero _), padicValNat.self (by norm_num)]
      have hdig_succ : (Nat.digits 2 (n + 1)).sum = (Nat.digits 2 (n / 2 + 1)).sum := by
        rw [Nat.digits_def' (by norm_num) (Nat.succ_pos n)]
        change ((n + 1) % 2 :: Nat.digits 2 ((n + 1) / 2)).sum = (Nat.digits 2 (n / 2 + 1)).sum
        rw [hmul, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by norm_num)]
        simp
      have hdig_n : (Nat.digits 2 n).sum = 1 + (Nat.digits 2 (n / 2)).sum := by
        rw [Nat.digits_def' (by norm_num) hn_pos, hrem_eq]
        simp
      have hih := ih (n / 2) hdiv_lt
      rw [hdig_succ, hv, hdig_n]
      omega

private lemma legendre_two (n : ℕ) :
    (Nat.factorial n).factorization 2 + (Nat.digits 2 n).sum = n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m),
      Finsupp.add_apply, Nat.factorization_def (m + 1) Nat.prime_two]
    have hstep := digits_two_succ_add_padicVal m
    omega

private lemma digits_two_double (n : ℕ) : (Nat.digits 2 (2 * n)).sum = (Nat.digits 2 n).sum := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [Nat.digits_def' (by norm_num) (by omega : 0 < 2 * n), Nat.mul_mod_right,
      Nat.mul_div_cancel_left n (by norm_num)]
    simp

private lemma centralBinom_factorization_two (n : ℕ) :
    (Nat.centralBinom n).factorization 2 = (Nat.digits 2 n).sum := by
  have hcb : Nat.centralBinom n * (Nat.factorial n * Nat.factorial n) = Nat.factorial (2 * n) := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at h
    linarith
  have hfac := congrArg (fun m => m.factorization 2) hcb
  rw [Nat.factorization_mul (Nat.ne_of_gt (Nat.centralBinom_pos n))
        (mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)),
      Nat.factorization_mul (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n),
      Finsupp.add_apply, Finsupp.add_apply] at hfac
  have h1 := legendre_two n
  have h2 := legendre_two (2 * n)
  rw [digits_two_double n] at h2
  omega

private lemma descFactorial_eq_prod_range (n m : ℕ) :
    Nat.descFactorial n m = ∏ i ∈ Finset.range m, (n - i) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, mul_comm]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R9.H1 := by
  intro k n hkn
  have hdesc_ne : Nat.descFactorial n (k + 1) ≠ 0 := by
    rw [descFactorial_eq_prod_range]
    exact Finset.prod_ne_zero_iff.mpr fun i hi => by
      have := Finset.mem_range.mp hi
      omega
  have hcb_ne : Nat.centralBinom n ≠ 0 := (Nat.centralBinom_pos n).ne'
  have hfac2_desc : (Nat.descFactorial n (k + 1)).factorization 2 =
      ∑ i ∈ Finset.range (k + 1), padicValNat 2 (n - i) := by
    rw [descFactorial_eq_prod_range,
      Nat.factorization_prod (fun i hi => by have := Finset.mem_range.mp hi; omega),
      Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ => Nat.factorization_def (n - i) Nat.prime_two
  have hfac2_cb : (Nat.centralBinom n).factorization 2 = (Nat.digits 2 n).sum :=
    centralBinom_factorization_two n
  rw [← Nat.factorization_le_iff_dvd hdesc_ne hcb_ne]
  constructor
  · rintro ⟨htwo, hodd⟩ p
    by_cases hp : p.Prime
    · by_cases hp2 : p = 2
      · subst hp2
        rw [hfac2_desc, hfac2_cb]
        exact htwo
      · exact hodd p hp hp2
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  · intro hle
    refine ⟨?_, fun p _ _ => hle p⟩
    have h2 := hle 2
    rwa [hfac2_desc, hfac2_cb] at h2
