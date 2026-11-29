import OMAStatements.S_mo_251442
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Divisibility of Binomial Coefficients via Kummer's Theorem (`mo-251442`)

We prove that for all natural numbers `k`, `m`, `n`, `n.choose k ∣ m.choose k` holds if and only if
either `m < k` (in which case `m.choose k = 0`), or `k ≤ n` and for every prime `p`, the number of
base-`p` carries when adding `k` and `n - k` is at most the number of base-`p` carries when adding
`k` and `m - k`.

The proof first establishes Kummer's theorem (`padicValNat_choose_eq_carries`) by applying
Legendre's formula (`padicValNat_factorial`) to `r.choose k * k ! * (r - k) ! = r !` and
decomposing each quotient `r / p ^ i` via `Nat.add_div`. The main equivalence then follows from
prime factorization (`Nat.factorization_le_iff_dvd`) for positive binomial coefficients, with the
degenerate cases `m < k` and `n < k` handled directly.
-/

open scoped Nat

private lemma padicValNat_choose_eq_carries {p r k : ℕ} (hp : p.Prime) (hkr : k ≤ r) :
    padicValNat p (r.choose k) = OMA.S_mo_251442.carries p r k := by
  have : Fact p.Prime := ⟨hp⟩
  have hchoose : r.choose k * k ! * (r - k) ! = r ! :=
    Nat.choose_mul_factorial_mul_factorial hkr
  have hpos_choose : r.choose k ≠ 0 := (Nat.choose_pos hkr).ne'
  have hpos_k : k ! ≠ 0 := Nat.factorial_ne_zero k
  have hpos_rk : (r - k) ! ≠ 0 := Nat.factorial_ne_zero (r - k)
  have hval :
      padicValNat p (r.choose k) + padicValNat p k ! + padicValNat p (r - k) ! =
        padicValNat p r ! := by
    rw [← hchoose, padicValNat.mul (mul_ne_zero hpos_choose hpos_k) hpos_rk,
      padicValNat.mul hpos_choose hpos_k]
  have hlog_r : Nat.log p r < Nat.log p r + 1 := Nat.lt_succ_self _
  have hlog_k : Nat.log p k < Nat.log p r + 1 :=
    Nat.lt_succ_of_le (Nat.log_mono_right hkr)
  have hlog_rk : Nat.log p (r - k) < Nat.log p r + 1 :=
    Nat.lt_succ_of_le (Nat.log_mono_right (Nat.sub_le r k))
  rw [padicValNat_factorial hlog_r, padicValNat_factorial hlog_k,
    padicValNat_factorial hlog_rk] at hval
  have hsum :
      ∑ i ∈ Finset.Ico 1 (Nat.log p r + 1), r / p ^ i =
        (∑ i ∈ Finset.Ico 1 (Nat.log p r + 1), k / p ^ i) +
        (∑ i ∈ Finset.Ico 1 (Nat.log p r + 1), (r - k) / p ^ i) +
        OMA.S_mo_251442.carries p r k := by
    rw [OMA.S_mo_251442.carries, Finset.card_filter, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpow : 0 < p ^ i := pow_pos hp.pos i
    have hr : r = k + (r - k) := (Nat.add_sub_of_le hkr).symm
    conv_lhs => rw [hr]
    exact Nat.add_div hpow
  omega

theorem OMA.solution : type_of% @OMA.S_mo_251442.main := by
  intro k m n
  by_cases hmk : m < k
  · simp [Nat.choose_eq_zero_of_lt hmk, hmk]
  · have hmk : k ≤ m := Nat.le_of_not_lt hmk
    have hm_pos : 0 < m.choose k := Nat.choose_pos hmk
    by_cases hnk : n < k
    · simp [Nat.choose_eq_zero_of_lt hnk, hm_pos.ne', hmk.not_gt, hnk.not_ge]
    · have hnk : k ≤ n := Nat.le_of_not_lt hnk
      have hn_pos : 0 < n.choose k := Nat.choose_pos hnk
      simp only [hmk.not_gt, false_or, hnk, true_and]
      rw [← Nat.factorization_le_iff_dvd hn_pos.ne' hm_pos.ne']
      constructor
      · intro h p hp
        rw [← padicValNat_choose_eq_carries hp hnk, ← padicValNat_choose_eq_carries hp hmk]
        have := h p
        rwa [Nat.factorization_def _ hp, Nat.factorization_def _ hp] at this
      · intro h p
        by_cases hp : p.Prime
        · rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp,
            padicValNat_choose_eq_carries hp hnk, padicValNat_choose_eq_carries hp hmk]
          exact h p hp
        · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
