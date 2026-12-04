import OMAStatements.S_mo_484571
import Mathlib

def opus43S (p : ℕ) : ℕ := ∑ n ∈ Finset.Icc 1 24, n ^ (2 * p)

theorem opus43_pow422 : ∀ n < 25, n ^ 422 % 4900 = n ^ 2 % 4900 := by decide +kernel

theorem opus43_period_gen (s : Finset ℕ) (hs : ∀ n ∈ s, n < 25) (p : ℕ) (hp : 1 ≤ p) :
    (∑ n ∈ s, n ^ (2 * (p + 210))) % 4900 = (∑ n ∈ s, n ^ (2 * p)) % 4900 := by
  have key : ∀ n ∈ s, n ^ (2 * (p + 210)) % 4900 = n ^ (2 * p) % 4900 := by
    intro n hn
    have hn' := hs n hn
    have e1 : 2 * (p + 210) = (2 * p - 2) + 422 := by omega
    have e2 : 2 * p = (2 * p - 2) + 2 := by omega
    rw [e1, pow_add, Nat.mul_mod, opus43_pow422 n hn', ← Nat.mul_mod, ← pow_add, ← e2]
  rw [Finset.sum_nat_mod, Finset.sum_congr rfl key, ← Finset.sum_nat_mod]

theorem opus43_period (p : ℕ) (hp : 1 ≤ p) : opus43S (p + 210) % 4900 = opus43S p % 4900 :=
  opus43_period_gen (Finset.Icc 1 24) (fun n hn => by simp only [Finset.mem_Icc] at hn; omega) p hp

theorem opus43_reduce : ∀ p, 1 ≤ p → opus43S p % 4900 = opus43S ((p - 1) % 210 + 1) % 4900 := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hp
    rcases Nat.lt_or_ge p 211 with h | h
    · have : (p - 1) % 210 + 1 = p := by omega
      rw [this]
    · obtain ⟨q, rfl⟩ : ∃ q, p = q + 210 := ⟨p - 210, by omega⟩
      rw [opus43_period q (by omega), ih q (by omega) (by omega)]
      congr 3
      omega

theorem opus43_check : ∀ r < 211, r % 2 = 1 → r % 3 ≠ 0 → opus43S r % 4900 = 0 := by
  unfold opus43S
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_484571.main := by
  refine ⟨by decide +kernel, ?_⟩
  intro p hp h3
  have h2 : p % 2 = 1 := by
    by_contra h
    have hd : 2 ∣ p := by omega
    rcases hp.eq_one_or_self_of_dvd 2 hd with h' | h' <;> omega
  have h3' : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have := opus43_reduce p (by omega)
  have hc := opus43_check ((p - 1) % 210 + 1) (by omega) (by omega) (by omega)
  apply Nat.dvd_of_mod_eq_zero
  show opus43S p % 4900 = 0
  rw [this, hc]
