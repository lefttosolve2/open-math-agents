import OMAStatements.S_mo_472150
import Mathlib

open ArithmeticFunction

/-- The Jordan totient function as an arithmetic function. -/
def OMA.J472150F (k : ℕ) : ArithmeticFunction ℚ :=
  ((ArithmeticFunction.pow k : ArithmeticFunction ℕ) : ArithmeticFunction ℚ).pmul
    (prodPrimeFactors fun p => (1 - 1 / (p : ℚ) ^ k))

theorem OMA.J472150_apply (k n : ℕ) (hn : n ≠ 0) :
    OMA.J472150F k n = OMA.S_mo_472150.jordan k n := by
  simp [OMA.J472150F, pmul_apply, natCoe_apply, pow_apply, prodPrimeFactors_apply hn,
    OMA.S_mo_472150.jordan, hn]

theorem OMA.J472150_mult (k : ℕ) : (OMA.J472150F k).IsMultiplicative :=
  isMultiplicative_pow.natCast.pmul (IsMultiplicative.prodPrimeFactors _)

theorem OMA.J472150_succ (k p j : ℕ) (hp : p.Prime) :
    OMA.S_mo_472150.jordan k (p ^ (j + 1)) = ((p : ℚ) ^ k) ^ (j + 1) - ((p : ℚ) ^ k) ^ j := by
  unfold OMA.S_mo_472150.jordan
  rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero j) hp, Finset.prod_singleton]
  have hx : ((p : ℚ) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  push_cast
  rw [← pow_mul, mul_comm, pow_mul]
  field_simp
  ring

theorem OMA.J472150_zero (k p : ℕ) :
    OMA.S_mo_472150.jordan k (p ^ 0) = 1 := by
  simp [OMA.S_mo_472150.jordan]

theorem OMA.J472150_sum (k p : ℕ) (hp : p.Prime) : ∀ i : ℕ,
    ∑ j ∈ Finset.range (i + 1), OMA.S_mo_472150.jordan k (p ^ j) = ((p : ℚ) ^ k) ^ i := by
  intro i
  induction i with
  | zero => simp [OMA.S_mo_472150.jordan]
  | succ i ih =>
    rw [Finset.sum_range_succ, ih, OMA.J472150_succ k p i hp]
    ring

theorem OMA.J472150_key (k : ℕ) :
    ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℚ) * OMA.J472150F k
      = ((ArithmeticFunction.pow k : ArithmeticFunction ℕ) : ArithmeticFunction ℚ) := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ (isMultiplicative_zeta.natCast.mul (OMA.J472150_mult k)) _
    isMultiplicative_pow.natCast]
  intro p i hp
  rw [coe_zeta_mul_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hpi : p ^ i ≠ 0 := pow_ne_zero _ hp.ne_zero
  rw [Finset.sum_congr rfl (fun j _ => OMA.J472150_apply k (p ^ j) (pow_ne_zero _ hp.ne_zero)),
    OMA.J472150_sum k p hp i, natCoe_apply, pow_apply, if_neg (by tauto)]
  push_cast
  rw [← pow_mul, ← pow_mul, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_472150.main := by
  intro k n hn
  have h := congrArg (fun f : ArithmeticFunction ℚ => f n) (OMA.J472150_key k)
  simp only [coe_zeta_mul_apply] at h
  rw [natCoe_apply, pow_apply, if_neg (by omega)] at h
  push_cast at h
  rw [← h]
  exact Finset.sum_congr rfl fun d hd =>
    (OMA.J472150_apply k d (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))).symm
