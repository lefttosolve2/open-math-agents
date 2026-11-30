import OMAReductions.R_oeis_a212210_R1
import Mathlib

-- Step oeis-a212210.R1.H1. Credit: OEIS A212210; proof by claude-code (agent S4b).

/-!
Write `P' k :↔ k.primeFactorsList = [k]`, which is equivalent to primality and is evaluated by
the kernel. Then `π n = count P' (n + 1)`, and by `Nat.count_add`,
`π (x + y) = π x + #{k < y : x + 1 + k prime}`.

For `x ≥ 7` every prime `x + 1 + k` exceeds `7`, so it is not divisible by `2, 3, 5, 7` (predicate
`g`). The predicate `g` depends only on the residue mod `210`. So the window count is at most
`#{k < y : g (r + k)}` with `r = (x + 1) % 210`. The table (`decide +kernel` over all `r < 210`
and `2 ≤ y ≤ 60`) bounds this by `count P' (y + 1) = π y`. For `x < 7` (hence `y ≤ 6`) the
inequality is checked directly.
-/

namespace OMA.S4bA212210

/-- Kernel-friendly primality. -/
def P' (k : ℕ) : Prop := k.primeFactorsList = [k]

instance : DecidablePred P' := fun k => inferInstanceAs (Decidable (k.primeFactorsList = [k]))

/-- Not divisible by `2, 3, 5, 7`. -/
def g (n : ℕ) : Prop := n % 2 ≠ 0 ∧ n % 3 ≠ 0 ∧ n % 5 ≠ 0 ∧ n % 7 ≠ 0

instance : DecidablePred g := fun n =>
  inferInstanceAs (Decidable (n % 2 ≠ 0 ∧ n % 3 ≠ 0 ∧ n % 5 ≠ 0 ∧ n % 7 ≠ 0))

theorem prime_iff (k : ℕ) : k.Prime ↔ P' k := by
  constructor
  · exact Nat.primeFactorsList_prime
  · intro h
    have hk : k ∈ k.primeFactorsList := by
      unfold P' at h
      rw [h]
      exact List.mem_singleton_self k
    exact Nat.prime_of_mem_primeFactorsList hk

theorem count_le_of_imp {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ k, p k → q k) : ∀ n, Nat.count p n ≤ Nat.count q n
  | 0 => by simp
  | n + 1 => by
    rw [Nat.count_succ, Nat.count_succ]
    have ih := count_le_of_imp h n
    by_cases hp : p n
    · rw [if_pos hp, if_pos (h n hp)]
      omega
    · rw [if_neg hp]
      split_ifs <;> omega

theorem count_eq_of_iff {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ k, p k ↔ q k) (n : ℕ) : Nat.count p n = Nat.count q n :=
  le_antisymm (count_le_of_imp (fun k hk => (h k).mp hk) n)
    (count_le_of_imp (fun k hk => (h k).mpr hk) n)

theorem pc (n : ℕ) : Nat.primeCounting n = Nat.count P' (n + 1) := by
  rw [Nat.primeCounting, Nat.primeCounting']
  exact count_eq_of_iff prime_iff (n + 1)

theorem table1 : ∀ r ∈ List.range 210, ∀ y ∈ List.range' 2 9,
    Nat.count (fun k => g (r + k)) y ≤ Nat.count P' (y + 1) := by
  decide +kernel

theorem table2 : ∀ r ∈ List.range 210, ∀ y ∈ List.range' 11 10,
    Nat.count (fun k => g (r + k)) y ≤ Nat.count P' (y + 1) := by
  decide +kernel

theorem table3 : ∀ r ∈ List.range 210, ∀ y ∈ List.range' 21 10,
    Nat.count (fun k => g (r + k)) y ≤ Nat.count P' (y + 1) := by
  decide +kernel

theorem table4 : ∀ r ∈ List.range 210, ∀ y ∈ List.range' 31 10,
    Nat.count (fun k => g (r + k)) y ≤ Nat.count P' (y + 1) := by
  decide +kernel

theorem table5 : ∀ r ∈ List.range 210, ∀ y ∈ List.range' 41 10,
    Nat.count (fun k => g (r + k)) y ≤ Nat.count P' (y + 1) := by
  decide +kernel

theorem table6 : ∀ r ∈ List.range 210, ∀ y ∈ List.range' 51 10,
    Nat.count (fun k => g (r + k)) y ≤ Nat.count P' (y + 1) := by
  decide +kernel

theorem table : ∀ r ∈ List.range 210, ∀ y ∈ List.range 61, 2 ≤ y →
    Nat.count (fun k => g (r + k)) y ≤ Nat.count P' (y + 1) := by
  intro r hr y hy h2
  have hy' := List.mem_range.mp hy
  rcases (by omega : y < 11 ∨ (11 ≤ y ∧ y < 21) ∨ (21 ≤ y ∧ y < 31) ∨ (31 ≤ y ∧ y < 41) ∨
      (41 ≤ y ∧ y < 51) ∨ (51 ≤ y ∧ y < 61)) with h | h | h | h | h | h
  · exact table1 r hr y (List.mem_range'_1.mpr (by omega))
  · exact table2 r hr y (List.mem_range'_1.mpr (by omega))
  · exact table3 r hr y (List.mem_range'_1.mpr (by omega))
  · exact table4 r hr y (List.mem_range'_1.mpr (by omega))
  · exact table5 r hr y (List.mem_range'_1.mpr (by omega))
  · exact table6 r hr y (List.mem_range'_1.mpr (by omega))

theorem small : ∀ x ∈ List.range 7, ∀ y ∈ List.range 7, 2 ≤ y → y ≤ x →
    Nat.count P' (x + y + 1) ≤ Nat.count P' (x + 1) + Nat.count P' (y + 1) := by
  decide +kernel

theorem g_of_prime (q : ℕ) (hq : q.Prime) (h7 : 7 < q) : g q := by
  have hd : ∀ d, d.Prime → d ≤ 7 → q % d ≠ 0 := by
    intro d hd hd7 h0
    rcases hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h
    · exact hd.one_lt.ne' h
    · omega
  exact ⟨hd 2 Nat.prime_two (by norm_num), hd 3 Nat.prime_three (by norm_num),
    hd 5 Nat.prime_five (by norm_num), hd 7 (by norm_num) (le_refl 7)⟩

end OMA.S4bA212210

open OMA.S4bA212210 in
theorem OMA.solution : OMA.R_oeis_a212210_R1.H1 := by
  intro x y hy hy60 hyx
  by_cases hx : x < 7
  · rw [pc, pc, pc]
    exact small x (List.mem_range.mpr hx) y (List.mem_range.mpr (by omega)) hy hyx
  · push Not at hx
    rw [pc (x + y), pc x, pc y, show x + y + 1 = (x + 1) + y by omega, Nat.count_add]
    have hwin : Nat.count (fun k => P' (x + 1 + k)) y ≤
        Nat.count (fun k => g ((x + 1) % 210 + k)) y := by
      apply count_le_of_imp
      intro k hk
      have hpr : (x + 1 + k).Prime := (prime_iff _).mpr hk
      have hg := g_of_prime _ hpr (by omega)
      unfold g at hg ⊢
      omega
    have ht := table ((x + 1) % 210) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num))) y
      (List.mem_range.mpr (by omega)) hy
    omega

