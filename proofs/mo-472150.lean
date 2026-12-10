import OMAStatements.S_mo_472150
import Mathlib

open ArithmeticFunction Finset OMA.S_mo_472150
open scoped ArithmeticFunction.zeta

namespace OMA.P_mo_472150

def J (k : ℕ) : ArithmeticFunction ℚ := ⟨fun n => if n = 0 then 0 else jordan k n, by simp⟩

def G (k : ℕ) : ArithmeticFunction ℚ := ⟨fun n => if n = 0 then 0 else (n : ℚ) ^ k, by simp⟩

lemma J_apply (k : ℕ) {n : ℕ} (hn : n ≠ 0) : J k n = jordan k n := by simp [J, hn]

lemma G_apply (k : ℕ) {n : ℕ} (hn : n ≠ 0) : G k n = (n : ℚ) ^ k := by simp [G, hn]

lemma J_mult (k : ℕ) : (J k).IsMultiplicative := by
  refine ⟨by simp [J, jordan], fun {m n} hmn => ?_⟩
  by_cases hm : m = 0
  · subst hm; simp [J]
  by_cases hn : n = 0
  · subst hn; simp [J]
  rw [J_apply _ (mul_ne_zero hm hn), J_apply _ hm, J_apply _ hn]
  unfold jordan
  rw [hmn.primeFactors_mul, prod_union hmn.disjoint_primeFactors]
  push_cast
  ring

lemma G_mult (k : ℕ) : (G k).IsMultiplicative := by
  refine ⟨by simp [G], fun {m n} hmn => ?_⟩
  by_cases hm : m = 0
  · subst hm; simp [G]
  by_cases hn : n = 0
  · subst hn; simp [G]
  rw [G_apply _ (mul_ne_zero hm hn), G_apply _ hm, G_apply _ hn]
  push_cast
  ring

lemma J_prime_pow (k p i : ℕ) (hp : p.Prime) :
    J k (p ^ (i + 1)) = (p : ℚ) ^ ((i + 1) * k) - (p : ℚ) ^ (i * k) := by
  rw [J_apply _ (pow_ne_zero _ hp.ne_zero)]
  unfold jordan
  rw [Nat.primeFactors_prime_pow (by omega) hp, prod_singleton]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  push_cast
  rw [mul_sub, mul_one, mul_one_div]
  have e : ((p : ℚ) ^ (i + 1)) ^ k = (p : ℚ) ^ (i * k) * (p : ℚ) ^ k := by
    rw [← pow_mul, ← pow_add]; ring_nf
  rw [e, mul_div_cancel_right₀ _ (pow_ne_zero _ hp0), show (i + 1) * k = i * k + k by ring,
    pow_add]

end OMA.P_mo_472150

open OMA.P_mo_472150 in
theorem OMA.solution : type_of% @OMA.S_mo_472150.main := by
  intro k n hn
  have hmul : ((J k) * ζ).IsMultiplicative := (J_mult k).mul isMultiplicative_zeta.natCast
  have heq : (J k) * ζ = G k := by
    rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ hmul _ (G_mult k)]
    intro p i hp
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, G_apply _ (pow_ne_zero _ hp.ne_zero)]
    induction i with
    | zero => simp [J, jordan]
    | succ i ih =>
      rw [sum_range_succ, ih, J_prime_pow k p i hp]
      push_cast
      rw [← pow_mul, ← pow_mul, mul_comm i k, mul_comm (i + 1) k]
      ring
  have := congrArg (fun f => f n) heq
  rw [coe_mul_zeta_apply, G_apply _ hn.ne'] at this
  rw [← this]
  apply sum_congr rfl
  intro d hd
  rw [J_apply _ (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))]
