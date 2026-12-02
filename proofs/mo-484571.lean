import OMAStatements.S_mo_484571
import Mathlib

theorem OMA.base484571 : ∀ n : Fin 25, (n.val ^ 422) % 4900 = (n.val ^ 2) % 4900 := by
  decide +kernel

theorem OMA.fin484571 : ∀ r : Fin 210, (r.val % 6 = 1 ∨ r.val % 6 = 5) →
    (∑ n ∈ Finset.Icc 1 24, n ^ (2 * r.val)) % 4900 = 0 := by
  decide +kernel

theorem OMA.per484571 (n : ℕ) (hn : n < 25) (r : ℕ) (hr : 1 ≤ r) :
    ∀ q : ℕ, n ^ (2 * r + 420 * q) ≡ n ^ (2 * r) [MOD 4900] := by
  intro q
  induction q with
  | zero => exact Nat.ModEq.refl _
  | succ q ih =>
    have e : 2 * r + 420 * (q + 1) = (2 * r + 420 * q - 2) + 422 := by omega
    have e2 : (2 * r + 420 * q - 2) + 2 = 2 * r + 420 * q := by omega
    have hb : n ^ 422 ≡ n ^ 2 [MOD 4900] := OMA.base484571 ⟨n, hn⟩
    have h1 : n ^ (2 * r + 420 * (q + 1)) ≡ n ^ (2 * r + 420 * q) [MOD 4900] := by
      rw [e, pow_add, ← e2, pow_add (n) (2 * r + 420 * q - 2) 2]
      exact Nat.ModEq.mul_left _ hb
    exact h1.trans ih

theorem OMA.solution : type_of% @OMA.S_mo_484571.main := by
  refine ⟨by decide +kernel, ?_⟩
  intro p hp hp3
  have h2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have h3 : p % 3 ≠ 0 := by
    intro h
    have h4 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hr6 : (p % 210) % 6 = 1 ∨ (p % 210) % 6 = 5 := by omega
  have hr1 : 1 ≤ p % 210 := by omega
  have hsum : (∑ n ∈ Finset.Icc 1 24, n ^ (2 * p)) % 4900
      = (∑ n ∈ Finset.Icc 1 24, n ^ (2 * (p % 210))) % 4900 := by
    rw [Finset.sum_nat_mod, Finset.sum_nat_mod (f := fun n => n ^ (2 * (p % 210)))]
    refine congrArg (fun t => t % 4900) (Finset.sum_congr rfl fun n hn => ?_)
    have hn25 : n < 25 := by
      have := (Finset.mem_Icc.1 hn).2
      omega
    have e : 2 * p = 2 * (p % 210) + 420 * (p / 210) := by omega
    rw [e]
    exact OMA.per484571 n hn25 (p % 210) hr1 (p / 210)
  rw [show (70 : ℕ) ^ 2 = 4900 by norm_num]
  apply Nat.dvd_of_mod_eq_zero
  rw [hsum]
  exact OMA.fin484571 ⟨p % 210, Nat.mod_lt _ (by norm_num)⟩ hr6
