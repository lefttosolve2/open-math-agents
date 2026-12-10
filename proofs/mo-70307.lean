import OMAStatements.S_mo_70307
import Mathlib

namespace MO70307

theorem cop_mod (x n : ℕ) : Nat.Coprime x n ↔ Nat.Coprime (x % n) n := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm, Nat.gcd_rec]

theorem copr_of_mod (x n : ℕ) (h : x % n = 1 % n) : Nat.Coprime x n := by
  rw [cop_mod, h, ← cop_mod]
  exact Nat.coprime_one_left n

theorem key6 : ∀ r < 42, ∃ i < 7, 1 ≤ i ∧ Nat.Coprime ((r + i) % 42) 42 := by decide +kernel

theorem key4 : ∀ r < 42, ∃ i < 5, 1 ≤ i ∧ Nat.Coprime ((r ^ 2 % 42 + i) % 42) 42 := by decide +kernel

end MO70307

open MO70307 OMA.S_mo_70307 in
theorem OMA.solution : type_of% @OMA.S_mo_70307.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hne : {m : ℕ | 0 < m ∧ ∀ a : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ Nat.Coprime (a + i) n}.Nonempty := by
      refine ⟨n, hn, fun a => ?_⟩
      by_cases hr0 : a % n = 0
      · refine ⟨1, le_refl _, hn, copr_of_mod _ _ ?_⟩
        rw [Nat.add_mod, hr0, zero_add, Nat.mod_mod]
      · have h1 := Nat.div_add_mod a n
        have h2 := Nat.mod_lt a hn
        refine ⟨n - a % n + 1, by omega, by omega, copr_of_mod _ _ ?_⟩
        have e : a + (n - a % n + 1) = 1 + n * (a / n + 1) := by
          rw [mul_add, mul_one]
          generalize n * (a / n) = t at h1 ⊢
          generalize a % n = r at h1 h2 hr0 ⊢
          omega
        rw [e, Nat.add_mul_mod_self_left]
    have hmem := Nat.sInf_mem hne
    exact Nat.sInf_le ⟨hmem.1, fun s => hmem.2 (s ^ 2)⟩
  · have mem6 : 6 ∈ {m : ℕ | 0 < m ∧ ∀ a : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ Nat.Coprime (a + i) 42} := by
      refine ⟨by norm_num, fun a => ?_⟩
      obtain ⟨i, hi7, hi1, hc⟩ := key6 (a % 42) (Nat.mod_lt a (by norm_num))
      refine ⟨i, hi1, by omega, ?_⟩
      rw [cop_mod, ← Nat.mod_add_mod]
      exact hc
    apply le_antisymm (Nat.sInf_le mem6)
    apply le_csInf ⟨6, mem6⟩
    rintro m ⟨hm0, hm⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨i, hi1, him, hc⟩ := hm 5
    have : i ≤ 5 := by omega
    interval_cases i <;> norm_num at hc
  · have mem4 : 4 ∈ {m : ℕ | 0 < m ∧ ∀ s : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ Nat.Coprime (s ^ 2 + i) 42} := by
      refine ⟨by norm_num, fun s => ?_⟩
      obtain ⟨i, hi5, hi1, hc⟩ := key4 (s % 42) (Nat.mod_lt s (by norm_num))
      refine ⟨i, hi1, by omega, ?_⟩
      rw [cop_mod, ← Nat.mod_add_mod, Nat.pow_mod]
      exact hc
    apply le_antisymm (Nat.sInf_le mem4)
    apply le_csInf ⟨4, mem4⟩
    rintro m ⟨hm0, hm⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨i, hi1, him, hc⟩ := hm 1
    have : i ≤ 3 := by omega
    interval_cases i <;> norm_num at hc
