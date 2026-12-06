import OMAStatements.S_mo_70307
import Mathlib

/-!
# Jacobsthal function and its restriction to squares (MathOverflow 70307)

Proves `OMA.S_mo_70307.main`:
1. `jacSq n ≤ jac n` for all `n > 0` (restricting `a` to `s^2` and witnessing `n` via `a + i ≡ 1 (mod n)`).
2. `jac 42 = 6`: upper bound `6` via `decide` on `Fin 42`; lower bound via `a = 5` (`6, 7, 8, 9, 10`).
3. `jacSq 42 = 4`: upper bound `4` via `decide` on `Fin 42`; lower bound via `s = 5` (`26, 27, 28`).
-/

namespace OMA.P_mo_70307

private lemma coprime_mod_left (x i n : ℕ) :
    Nat.Coprime (x + i) n ↔ Nat.Coprime ((x % n) + i) n := by
  have h1 : (x + i) % n = ((x % n) + i) % n := by simp [Nat.add_mod]
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one]
  rw [Nat.gcd_comm (x + i) n, Nat.gcd_rec n (x + i), h1, ← Nat.gcd_rec n ((x % n) + i),
    Nat.gcd_comm]

private lemma jac_upper_42 : ∀ a : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ 6 ∧ Nat.Coprime (a + i) 42 := by
  have hdec : ∀ r : Fin 42, ∃ i : Fin 7, 1 ≤ i.val ∧ Nat.Coprime (r.val + i.val) 42 := by decide
  intro a
  rcases hdec ⟨a % 42, Nat.mod_lt a (by norm_num)⟩ with ⟨i, hi1, hicop⟩
  refine ⟨i.val, hi1, by omega, ?_⟩
  rw [coprime_mod_left a i.val 42]
  exact hicop

private lemma jacSq_upper_42 : ∀ s : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ 4 ∧ Nat.Coprime (s ^ 2 + i) 42 := by
  have hdec : ∀ r : Fin 42, ∃ i : Fin 5, 1 ≤ i.val ∧ Nat.Coprime (r.val ^ 2 + i.val) 42 := by
    decide
  intro s
  have hmod : s ^ 2 % 42 = (s % 42) ^ 2 % 42 := by simp [sq, Nat.mul_mod]
  rcases hdec ⟨s % 42, Nat.mod_lt s (by norm_num)⟩ with ⟨i, hi1, hicop⟩
  refine ⟨i.val, hi1, by omega, ?_⟩
  rw [coprime_mod_left (s ^ 2) i.val 42, hmod, ← coprime_mod_left ((s % 42) ^ 2) i.val 42]
  exact hicop

end OMA.P_mo_70307

theorem OMA.solution : type_of% @OMA.S_mo_70307.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hne : ({m : ℕ | 0 < m ∧ ∀ a : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ Nat.Coprime (a + i) n}).Nonempty := by
      refine ⟨n, hn, fun a => ?_⟩
      by_cases h1 : n = 1
      · subst h1
        exact ⟨1, le_rfl, le_rfl, by simp⟩
      · have hn1 : 1 < n := lt_of_le_of_ne hn (Ne.symm h1)
        by_cases h0 : a % n = 0
        · refine ⟨1, le_rfl, hn, ?_⟩
          have hmod : (a + 1) % n = 1 := by
            rw [Nat.add_mod, h0, zero_add]
            simp [Nat.mod_eq_of_lt hn1]
          rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod]
          simp
        · have hlt : a % n < n := Nat.mod_lt a hn
          refine ⟨n + 1 - a % n, by omega, by omega, ?_⟩
          have hdiv : a = n * (a / n) + a % n := (Nat.div_add_mod a n).symm
          have heq : a + (n + 1 - a % n) = 1 + n * (a / n + 1) := by
            rw [mul_add, mul_one]
            omega
          have hmod : (a + (n + 1 - a % n)) % n = 1 := by
            rw [heq, Nat.add_mul_mod_self_left]
            exact Nat.mod_eq_of_lt hn1
          rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod]
          simp
    have hmem := Nat.sInf_mem hne
    exact Nat.sInf_le ⟨hmem.1, fun s => hmem.2 (s ^ 2)⟩
  · apply le_antisymm
    · exact Nat.sInf_le ⟨by norm_num, OMA.P_mo_70307.jac_upper_42⟩
    · have hne : ({m : ℕ | 0 < m ∧ ∀ a : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ Nat.Coprime (a + i) 42}).Nonempty :=
        ⟨6, by norm_num, OMA.P_mo_70307.jac_upper_42⟩
      have hmem := Nat.sInf_mem hne
      by_contra hlt
      have hle : OMA.S_mo_70307.jac 42 ≤ 5 := by omega
      rcases hmem.2 5 with ⟨i, hi1, him, hicop⟩
      have hi5 : i ≤ 5 := le_trans him hle
      have hbad : ∀ i : Fin 6, 1 ≤ i.val → ¬ Nat.Coprime (5 + i.val) 42 := by decide
      exact hbad ⟨i, by omega⟩ hi1 hicop
  · apply le_antisymm
    · exact Nat.sInf_le ⟨by norm_num, OMA.P_mo_70307.jacSq_upper_42⟩
    · have hne : ({m : ℕ | 0 < m ∧ ∀ s : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ Nat.Coprime (s ^ 2 + i) 42}).Nonempty :=
        ⟨4, by norm_num, OMA.P_mo_70307.jacSq_upper_42⟩
      have hmem := Nat.sInf_mem hne
      by_contra hlt
      have hle : OMA.S_mo_70307.jacSq 42 ≤ 3 := by omega
      rcases hmem.2 5 with ⟨i, hi1, him, hicop⟩
      have hi3 : i ≤ 3 := le_trans him hle
      have hbad : ∀ i : Fin 4, 1 ≤ i.val → ¬ Nat.Coprime (5 ^ 2 + i.val) 42 := by decide
      exact hbad ⟨i, by omega⟩ hi1 hicop
