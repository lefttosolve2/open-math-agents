import OMAReductions.R_Green59_green_59_R1
import Mathlib

-- READY step Green59.green_59.R1.H1 | PR 115128 | by LB1 (claude-code, claude-opus-5-5)


namespace LB1g59ns
def IsSmooth (y : ℝ) (m : ℕ) : Prop := ∀ p ∈ m.primeFactors, (p : ℝ) ≤ y
end LB1g59ns

theorem LB1g59_aux (p N j : ℕ) (hj : 0 < j) (hN : 1 ≤ N) (ε : ℝ) (hε : 1 / (j : ℝ) ≤ ε)
    (h : p ^ j ≤ N) : (p : ℝ) ≤ (N : ℝ) ^ ε := by
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have h1 : ((p : ℝ) ^ j) ≤ (N : ℝ) := by exact_mod_cast h
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : (p : ℝ) ≤ (N : ℝ) ^ (1 / (j : ℝ)) := by
    have := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / (j : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at this
    rwa [mul_one_div_cancel hjpos.ne', Real.rpow_one] at this
  exact h2.trans (Real.rpow_le_rpow_of_exponent_le hN1 hε)

open Filter in
theorem LB1g59 (IsSm : ℝ → ℕ → Prop) (hdef : ∀ y m, IsSm y m ↔ ∀ p ∈ m.primeFactors, (p : ℝ) ≤ y) :
    (∀ j : ℕ, 0 < j → ∀ᶠ N : ℕ in atTop, ∀ n ∈ Finset.Icc 2 N, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
        a + b = n ∧ (∀ p ∈ a.primeFactors, p ^ j ≤ N) ∧ (∀ p ∈ b.primeFactors, p ^ j ≤ N)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ n ∈ Finset.Icc 2 N, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
        a + b = n ∧ IsSm ((N : ℝ) ^ ε) a ∧ IsSm ((N : ℝ) ^ ε) b := by
  intro H ε hε
  set j : ℕ := ⌈1 / ε⌉₊ + 1 with hjdef
  have hj : 0 < j := Nat.succ_pos _
  have hε' : 1 / (j : ℝ) ≤ ε := by
    have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
    have h1 : 1 / ε ≤ (j : ℝ) := by
      have := Nat.le_ceil (1 / ε)
      have h2 : (j : ℝ) = (⌈1 / ε⌉₊ : ℝ) + 1 := by rw [hjdef]; push_cast; ring
      linarith
    rw [div_le_iff₀ hjpos]
    rw [div_le_iff₀ hε] at h1
    linarith
  filter_upwards [H j hj, eventually_ge_atTop 1] with N hN hN1 n hn
  obtain ⟨a, b, ha, hb, hab, hpa, hpb⟩ := hN n hn
  refine ⟨a, b, ha, hb, hab, ?_, ?_⟩
  · rw [hdef]; intro p hp; exact LB1g59_aux p N j hj hN1 ε hε' (hpa p hp)
  · rw [hdef]; intro p hp; exact LB1g59_aux p N j hj hN1 ε hε' (hpb p hp)


theorem OMA.solution : OMA.R_Green59_green_59_R1.H1 := LB1g59 Green59.IsSmooth (fun _ _ => Iff.rfl)
