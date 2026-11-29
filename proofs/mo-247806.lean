import OMAStatements.S_mo_247806
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_247806.main := by
  intro s hs
  set f : ℕ → ℂ := fun n => 1 / (n : ℂ) ^ s with hfdef
  have hf : Summable f := Complex.summable_one_div_nat_cpow.mpr hs
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; simp at hs; linarith
  set C : Set ℕ := {n | 1 < n ∧ ¬ n.Prime} with hC
  set P : Set ℕ := {n | n.Prime} with hP
  have hsplit : f = fun n => ((if n = 1 then (1 : ℂ) else 0) + C.indicator f n) + P.indicator f n := by
    funext n
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · simp [hfdef, hC, hP, Complex.zero_cpow hs0, Nat.not_prime_zero]
      · simp [hfdef, hC, hP, Nat.not_prime_one]
    · have h1 : n ≠ 1 := by omega
      by_cases hp : n.Prime
      · simp [hC, hP, hp, h1]
      · simp [hC, hP, hp, h1, show 1 < n by omega]
  have hS1 : Summable (fun n : ℕ => if n = 1 then (1 : ℂ) else 0) :=
    summable_of_ne_finset_zero (s := {1}) (fun n hn => by simp at hn; simp [hn])
  have hSC : Summable (C.indicator f) := hf.indicator C
  have hSP : Summable (P.indicator f) := hf.indicator P
  rw [zeta_eq_tsum_one_div_nat_cpow hs]
  change _ = ∑' n : ℕ, f n
  rw [hsplit, (hS1.add hSC).tsum_add hSP, hS1.tsum_add hSC, tsum_ite_eq]
  rw [← tsum_subtype C f, ← tsum_subtype P f]
  rfl
