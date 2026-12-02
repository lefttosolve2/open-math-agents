import OMAStatements.S_mo_504744
import Mathlib

open Finset

lemma geom_mod_aux (x : ℕ) (hx : x % 4 = 2) : ∀ n, (∑ i ∈ range (n + 2), x ^ i) % 4 = 3 := by
  intro n
  induction n with
  | zero => simp [Finset.sum_range_succ]; omega
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have h4 : 4 ∣ x ^ (n + 2) := by
      rw [pow_add]
      apply Dvd.dvd.mul_left
      obtain ⟨k, hk⟩ : ∃ k, x = 4 * k + 2 := ⟨x / 4, by omega⟩
      subst hk
      exact ⟨4 * k ^ 2 + 4 * k + 1, by ring⟩
    omega

theorem OMA.solution : type_of% @OMA.S_mo_504744.main := by
  intro x n y hx hn h
  have hx2 : 2 ≤ x := by omega
  rw [← Nat.geomSum_eq hx2] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h3 := geom_mod_aux x hx m
  rw [h] at h3
  have : y ^ 2 % 4 = 0 ∨ y ^ 2 % 4 = 1 := by
    rcases Nat.even_or_odd y with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> ring_nf <;> omega
  omega
