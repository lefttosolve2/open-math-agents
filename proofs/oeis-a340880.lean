import OMAStatements.S_oeis_a340880
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

open OMA.S_oeis_a340880

/-- The triangular exponent grows by `n + 1` from `n` to `n + 1`. -/
private theorem tri_succ (n : ℕ) :
    (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
  have h : (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) * 2 := by ring
  rw [h]
  exact Nat.add_mul_div_right _ _ (by decide)

/-- Split off the last summand and take the last factor out of every earlier product. -/
private theorem R_succ (q : ℤ) (n : ℕ) :
    R q (n + 1) = ((1 + q) ^ n - 1) * R q n + (1 + q) ^ (n * (n + 1) / 2) := by
  unfold R
  rw [Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, mul_one, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
  rw [Finset.prod_Ico_succ_top hkn]
  ring

/-- A sequence in a finite set moved by a fixed map is eventually periodic. -/
private theorem finite_eventually_periodic {S : Type*} [Finite S]
    (state : ℕ → S) (step : S → S)
    (hstep : ∀ n, state (n + 1) = step (state n)) :
    ∃ a p : ℕ, 0 < p ∧ ∀ n, a ≤ n → state (n + p) = state n := by
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite state
  have ordered : ∃ a b : ℕ, a < b ∧ state a = state b := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, heq⟩
    · exact ⟨j, i, h, heq.symm⟩
  obtain ⟨a, b, hab, hab'⟩ := ordered
  refine ⟨a, b - a, by omega, ?_⟩
  have repeat_at (k : ℕ) : state (a + k + (b - a)) = state (a + k) := by
    induction k with
    | zero => simpa only [Nat.add_zero, show a + (b - a) = b by omega] using hab'.symm
    | succ k ih =>
      rw [show a + (k + 1) + (b - a) = (a + k + (b - a)) + 1 by omega,
        show a + (k + 1) = (a + k) + 1 by omega, hstep, hstep, ih]
  intro n hn
  simpa only [show a + (n - a) = n by omega] using repeat_at (n - a)

/-- The claim for a positive natural modulus. -/
private theorem eventually_periodic_nat (q : ℤ) (N : ℕ) (hN : 0 < N) :
    ∃ a p : ℕ, 1 ≤ a ∧ 0 < p ∧
      ∀ n : ℕ, a ≤ n → R q (n + p) % (N : ℤ) = R q n % (N : ℤ) := by
  have : NeZero N := ⟨by omega⟩
  let x : ZMod N := ((1 + q : ℤ) : ZMod N)
  let state (n : ℕ) : ZMod N × ZMod N × ZMod N :=
    ((R q n : ZMod N), x ^ n, x ^ (n * (n + 1) / 2))
  let step (s : ZMod N × ZMod N × ZMod N) : ZMod N × ZMod N × ZMod N :=
    ((s.2.1 - 1) * s.1 + s.2.2, x * s.2.1, s.2.2 * x * s.2.1)
  have hstate (n : ℕ) : state (n + 1) = step (state n) := by
    have hR : (R q (n + 1) : ZMod N) =
        (x ^ n - 1) * (R q n : ZMod N) + x ^ (n * (n + 1) / 2) := by
      simp only [x, R_succ, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_pow,
        Int.cast_one]
    have hv : x ^ ((n + 1) * (n + 1 + 1) / 2) = x ^ (n * (n + 1) / 2) * x * x ^ n := by
      rw [tri_succ, pow_add, pow_succ', mul_assoc]
    simp only [state, step, hR, hv, pow_succ']
  obtain ⟨a, p, hp, hperiod⟩ := finite_eventually_periodic state step hstate
  refine ⟨a + 1, p, by omega, hp, ?_⟩
  intro n hn
  apply (ZMod.intCast_eq_intCast_iff' _ _ N).mp
  exact congrArg Prod.fst (hperiod n (by omega))

/-- The claim for every nonzero integer modulus: reduce to its absolute value. -/
private theorem eventually_periodic_int (q N : ℤ) (hN : N ≠ 0) :
    ∃ a p : ℕ, 1 ≤ a ∧ 0 < p ∧
      ∀ n : ℕ, a ≤ n → R q (n + p) % N = R q n % N := by
  obtain ⟨a, p, ha, hp, h⟩ := eventually_periodic_nat q N.natAbs (Int.natAbs_pos.mpr hN)
  refine ⟨a, p, ha, hp, fun n hn => ?_⟩
  rcases Int.natAbs_eq N with hN' | hN'
  · rw [hN']
    exact h n hn
  · rw [hN', Int.emod_neg, Int.emod_neg]
    exact h n hn

theorem OMA.solution : type_of% @OMA.S_oeis_a340880.main := by
  intro q N hN
  obtain ⟨a, p, ha, hp, h⟩ := eventually_periodic_int q N hN
  exact ⟨a, p, ha, hp, fun n hn => h n hn⟩
