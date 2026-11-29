import OMAStatements.S_mo_377204
import Mathlib

-- Problem mo-377204: for a prime p, c ≥ 0 and 2k + 1 + c < p there are primes p_1 < ... < p_k
-- with p_i ≡ 2i + 1 + c (mod p).
-- Upstream: statements/mo-377204.lean (declaration OMA.S_mo_377204.main)
--
-- Each residue 2i + 1 + c lies strictly between 0 and p, so it is coprime to p, and Dirichlet's
-- theorem gives a prime in that class beyond any bound. Choose the primes one after another,
-- each larger than the previous one.

namespace OMA.P_mo_377204

/-- A prime larger than `n` that is congruent to `a` modulo `p`, when `a` is coprime to `p`. -/
noncomputable def nextPrime (p a n : ℕ) : ℕ :=
  if h : p ≠ 0 ∧ a.Coprime p then Classical.choose (Nat.forall_exists_prime_gt_and_modEq n h.1 h.2)
  else n + 1

theorem nextPrime_spec {p a n : ℕ} (hp : p ≠ 0) (ha : a.Coprime p) :
    n < nextPrime p a n ∧ (nextPrime p a n).Prime ∧ nextPrime p a n ≡ a [MOD p] := by
  have h : p ≠ 0 ∧ a.Coprime p := ⟨hp, ha⟩
  unfold nextPrime
  rw [dif_pos h]
  exact Classical.choose_spec (Nat.forall_exists_prime_gt_and_modEq n h.1 h.2)

theorem nextPrime_gt (p a n : ℕ) : n < nextPrime p a n := by
  unfold nextPrime
  split_ifs with h
  · exact (Classical.choose_spec (Nat.forall_exists_prime_gt_and_modEq n h.1 h.2)).1
  · omega

/-- The chosen sequence: the `j`-th prime is in the class `2 (j + 1) + 1 + c`. -/
noncomputable def seq (p c : ℕ) : ℕ → ℕ
  | 0 => nextPrime p (2 * (0 + 1) + 1 + c) 0
  | j + 1 => nextPrime p (2 * (j + 1 + 1) + 1 + c) (seq p c j)

theorem seq_strictMono (p c : ℕ) : StrictMono (seq p c) :=
  strictMono_nat_of_lt_succ fun j => nextPrime_gt _ _ _

theorem seq_spec {p c j : ℕ} (hp : p.Prime) (hj : 2 * (j + 1) + 1 + c < p) :
    (seq p c j).Prime ∧ seq p c j ≡ 2 * (j + 1) + 1 + c [MOD p] := by
  have hcop : (2 * (j + 1) + 1 + c).Coprime p :=
    (Nat.coprime_of_lt_prime (by omega) hj hp).symm
  cases j with
  | zero => exact (nextPrime_spec hp.ne_zero hcop).2
  | succ _ => exact (nextPrime_spec hp.ne_zero hcop).2

end OMA.P_mo_377204

open OMA.P_mo_377204 in
theorem OMA.solution : type_of% @OMA.S_mo_377204.main := by
  intro p c k hp hk
  refine ⟨fun i => seq p c i, fun a b hab => seq_strictMono p c hab, fun i => ?_⟩
  exact seq_spec hp (by have := i.isLt; omega)
