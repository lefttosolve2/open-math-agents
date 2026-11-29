import OMAStatements.S_mo_357473
import Mathlib

open OMA.S_mo_357473

namespace OMA.S_mo_357473.Aux

instance (r N : ℕ) : Decidable (OddSqfreeProd r N) := by unfold OddSqfreeProd; infer_instance

lemma none_of_le (N : ℕ) (h : ∀ n ≤ N, n + Nat.totient n ≠ N) : ∀ n : ℕ, n + Nat.totient n ≠ N := by
  intro n hn
  exact h n (by omega) hn

lemma bundle (r v : ℕ)
    (h1 : OddSqfreeProd r v) (h2 : ∀ n ≤ v, n + Nat.totient n ≠ v)
    (h3 : ∀ N < v, OddSqfreeProd r N → ∃ n ≤ N, n + Nat.totient n = N) :
    IsLeast {N | OddSqfreeProd r N ∧ ∀ n : ℕ, n + Nat.totient n ≠ N} v := by
  refine ⟨⟨h1, none_of_le v h2⟩, ?_⟩
  rintro N ⟨hN, hn⟩
  by_contra hlt
  push_neg at hlt
  obtain ⟨n, -, hn'⟩ := h3 N hlt hN
  exact hn n hn'

lemma chunk (lo N : ℕ) (hk : ∀ k < 64, lo + k + Nat.totient (lo + k) ≠ N) :
    ∀ n, lo ≤ n → n < lo + 64 → n + Nat.totient n ≠ N := by
  intro n h1 h2
  have := hk (n - lo) (by omega)
  rwa [show lo + (n - lo) = n by omega] at this

lemma upto (N : ℕ) (c : ℕ) (hc : N < 64 * c)
    (hs : ∀ j < c, ∀ k < 64, 64 * j + k + Nat.totient (64 * j + k) ≠ N) :
    ∀ n ≤ N, n + Nat.totient n ≠ N := by
  intro n hn
  have := chunk (64 * (n / 64)) N (hs (n / 64) (by omega)) n (by omega) (by omega)
  exact this


lemma h3_1 : ∀ N < 7, OddSqfreeProd 1 N → ∃ n ≤ N, n + Nat.totient n = N := by decide +kernel
lemma h3_2 : ∀ N < 35, OddSqfreeProd 2 N → ∃ n ≤ N, n + Nat.totient n = N := by decide +kernel
lemma h3_3 : ∀ N < 195, OddSqfreeProd 3 N → ∃ n ≤ N, n + Nat.totient n = N := by decide +kernel
lemma h2_1 : ∀ n ≤ 7, n + Nat.totient n ≠ 7 := by decide +kernel
lemma h2_2 : ∀ n ≤ 35, n + Nat.totient n ≠ 35 := by decide +kernel
lemma h2_3 : ∀ n ≤ 195, n + Nat.totient n ≠ 195 := by decide +kernel

end OMA.S_mo_357473.Aux

open OMA.S_mo_357473.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_357473.main := by
  refine ⟨bundle 1 7 (by decide +kernel) h2_1 h3_1, bundle 2 35 (by decide +kernel) h2_2 h3_2,
    bundle 3 195 (by decide +kernel) h2_3 h3_3⟩
