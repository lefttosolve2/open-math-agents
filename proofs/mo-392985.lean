import OMAStatements.S_mo_392985
import Mathlib

/-!
# MO 392985: consecutive-prime descent sum equals a sum of binomial valuations

AI-assisted (Claude). Credit: @timlantin.
Source: https://mathoverflow.net/questions/392985

Proof: termwise Kummer. For k ≤ n and N > 0 the remainder of n mod N drops strictly below
that of k iff adding k and n - k carries at N, i.e. N ≤ k % N + (n - k) % N. Mathlib's
padicValNat_choose counts exactly those carry positions.
-/

namespace OMA.P392985

theorem mod_lt_iff_carry {k n N : ℕ} (hkn : k ≤ n) (hN : 0 < N) :
    n % N < k % N ↔ N ≤ k % N + (n - k) % N := by
  have hn : n % N = (k % N + (n - k) % N) % N := by
    rw [← Nat.add_mod, Nat.add_sub_cancel' hkn]
  have ha : k % N < N := Nat.mod_lt _ hN
  have hb : (n - k) % N < N := Nat.mod_lt _ hN
  rw [hn]
  generalize k % N = a at *
  generalize (n - k) % N = b at *
  rcases lt_or_ge (a + b) N with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega

theorem term {q k n B : ℕ} (hq : Nat.Prime q) (hkn : k ≤ n) (hB : Nat.log q n < B) :
    (∑ m ∈ Finset.Ico 1 B, if n % (q ^ m) < k % (q ^ m) then 1 else 0)
      = padicValNat q (Nat.choose n k) := by
  have : Fact q.Prime := ⟨hq⟩
  rw [padicValNat_choose hkn hB, Finset.card_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h := mod_lt_iff_carry (N := q ^ m) hkn (pos_of_ne_zero (pow_ne_zero m hq.ne_zero))
  by_cases hc : n % q ^ m < k % q ^ m
  · rw [if_pos hc, if_pos (h.mp hc)]
  · rw [if_neg hc, if_neg (fun h' => hc (h.mpr h'))]

end OMA.P392985

theorem OMA.solution : type_of% @OMA.S_mo_392985.main := by
  intro q n B hq hB
  unfold OMA.S_mo_392985.totalDescents OMA.S_mo_392985.totalValuations
  refine Finset.sum_congr rfl fun i hi => ?_
  refine OMA.P392985.term hq ?_ (hB i (Finset.mem_range.mp hi))
  unfold OMA.S_mo_392985.primeAt
  exact Nat.sub_le_sub_right
    ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.le_succ i)) 1
