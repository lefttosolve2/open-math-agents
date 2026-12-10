import OMAStatements.S_mo_392985
import Mathlib

namespace OMA.Helpers

theorem mo392985_mod_descent (k d M : ℕ) (hM : 0 < M) :
    (k + d) % M < k % M ↔ M ≤ k % M + d % M := by
  have h1 := Nat.mod_lt k hM
  have h2 := Nat.mod_lt d hM
  rw [Nat.add_mod]
  by_cases h : M ≤ k % M + d % M
  · have e : (k % M + d % M) % M = k % M + d % M - M := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [e]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem mo392985_term (q n k B : ℕ) [Fact q.Prime] (hkn : k ≤ n) (hB : Nat.log q n < B) :
    (∑ m ∈ Finset.Ico 1 B, if n % (q ^ m) < k % (q ^ m) then 1 else 0) =
      padicValNat q (Nat.choose n k) := by
  rw [padicValNat_choose hkn hB, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro m _
  have hq : 0 < q ^ m := pow_pos (Fact.out : q.Prime).pos m
  have e : n = k + (n - k) := by omega
  have key := mo392985_mod_descent k (n - k) (q ^ m) hq
  rw [← e] at key
  simp only [key]

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_392985.main := by
  intro q n B hq hlog
  have : Fact q.Prime := ⟨hq⟩
  unfold OMA.S_mo_392985.totalDescents OMA.S_mo_392985.totalValuations
  apply Finset.sum_congr rfl
  intro i hi
  have hmono : OMA.S_mo_392985.primeAt i < OMA.S_mo_392985.primeAt (i + 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
  exact mo392985_term q _ _ B (by omega) (hlog i (Finset.mem_range.mp hi))
