import OMAStatements.S_mo_351457
import Mathlib

namespace OMA.P351457

open OMA.S_mo_351457

def go (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => n % (k + 1) + go n k

theorem go_eq (n m : ℕ) : ∑ k ∈ Finset.Icc 1 m, n % k = go n m := by
  induction m with
  | zero => simp [go]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, go]
    ring

theorem S_eq (n : ℕ) : S n = go n n := go_eq n n

def small (p : ℕ) : Bool := (List.range 47).any (fun d => 2 ≤ d && d < p && p % d == 0)

def check (p : ℕ) : Bool :=
  p == 2 || p == 11 || p == 17 || p == 2161 || small p || decide (Nat.gcd p (go p p) ≤ 1)

theorem all_check : ∀ p ≤ 2161, check p = true := by
  decide +kernel

theorem g2 : 1 < Nat.gcd 2 (go 2 2) := by decide +kernel
theorem g11 : 1 < Nat.gcd 11 (go 11 11) := by decide +kernel
theorem g17 : 1 < Nat.gcd 17 (go 17 17) := by decide +kernel
theorem g2161 : 1 < Nat.gcd 2161 (go 2161 2161) := by decide +kernel

end OMA.P351457

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_351457.main := by
  intro p hp
  rw [OMA.P351457.S_eq]
  constructor
  · rintro ⟨hpr, hg⟩
    have hc := OMA.P351457.all_check p hp
    simp only [OMA.P351457.check, OMA.P351457.small, Bool.or_eq_true, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hc with ((((h | h) | h) | h) | ⟨d, _, ⟨h1, h2⟩, h3⟩) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exfalso
      have hd : d ∣ p := Nat.dvd_of_mod_eq_zero h3
      rcases hpr.eq_one_or_self_of_dvd d hd with h4 | h4 <;> omega
    · omega
  · intro hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, OMA.P351457.g2⟩
    · exact ⟨by norm_num, OMA.P351457.g11⟩
    · exact ⟨by norm_num, OMA.P351457.g17⟩
    · exact ⟨by norm_num, OMA.P351457.g2161⟩
