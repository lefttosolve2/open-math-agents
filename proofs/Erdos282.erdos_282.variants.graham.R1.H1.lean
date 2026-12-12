import OMAReductions.R_Erdos282_erdos_282_variants_graham_R1
import Mathlib

-- Proof of Erdos282.erdos_282.variants.graham.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos282.erdos_282.variants.graham.R1.H1`

1. Proves by induction on `t` that `greedyUnitFractionRem A x t ≤ 0` forces
   `greedyUnitFractionRem A x (t + 1 + k) = 0` for every `k : ℕ`, giving the equivalence
   `greedyUnitFractionRem A x =ᶠ[atTop] 0 ↔ ∃ t, greedyUnitFractionRem A x t ≤ 0`.
2. Uses `{n | n ≡ a [MOD d]} = {n | n ≡ a % d [MOD d]}` and `(a % d).gcd d = a.gcd d` to
   normalize `a` into `0 ≤ a < d`.
-/

namespace OMA.P_Erdos282_erdos_282_variants_graham_R1_H1

open Filter Erdos282

private lemma greedy_eq_zero_of_le_zero {A : Set ℕ} {x : ℚ} (hx : x ≤ 0) (t : ℕ) :
    greedyUnitFractionRem A x t = 0 := by
  unfold greedyUnitFractionRem
  rw [if_pos hx]

private lemma greedy_absorbing {t : ℕ} :
    ∀ (A : Set ℕ) (x : ℚ), greedyUnitFractionRem A x t ≤ 0 →
      ∀ k : ℕ, greedyUnitFractionRem A x (t + 1 + k) = 0 := by
  induction t with
  | zero =>
    intro A x h0 k
    by_cases hx : x ≤ 0
    · exact greedy_eq_zero_of_le_zero hx (1 + k)
    · set m : ℕ := sInf {n : ℕ | n ∈ A ∧ 1 / x ≤ (n : ℚ)}
      have hrem : x - 1 / (m : ℚ) ≤ 0 := by
        unfold greedyUnitFractionRem at h0
        rwa [if_neg hx] at h0
      have hidx : 0 + 1 + k = k + 1 := by omega
      rw [hidx]
      conv_lhs => unfold greedyUnitFractionRem
      rw [if_neg hx]
      exact greedy_eq_zero_of_le_zero hrem k
  | succ t ih =>
    intro A x hle k
    by_cases hx : x ≤ 0
    · exact greedy_eq_zero_of_le_zero hx (t + 1 + 1 + k)
    · set m : ℕ := sInf {n : ℕ | n ∈ A ∧ 1 / x ≤ (n : ℚ)}
      have hprev : greedyUnitFractionRem (A \ {m}) (x - 1 / (m : ℚ)) t ≤ 0 := by
        unfold greedyUnitFractionRem at hle
        rwa [if_neg hx] at hle
      have hidx : t + 1 + 1 + k = (t + 1 + k) + 1 := by omega
      rw [hidx]
      conv_lhs => unfold greedyUnitFractionRem
      rw [if_neg hx]
      exact ih (A \ {m}) (x - 1 / (m : ℚ)) hprev k

private lemma eventually_zero_iff_exists_le_zero (A : Set ℕ) (x : ℚ) :
    greedyUnitFractionRem A x =ᶠ[atTop] 0 ↔ ∃ t : ℕ, greedyUnitFractionRem A x t ≤ 0 := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := eventually_atTop.mp h
    refine ⟨t, ?_⟩
    have h0 : greedyUnitFractionRem A x t = 0 := ht t le_rfl
    linarith
  · rintro ⟨t, ht⟩
    rw [Filter.EventuallyEq, eventually_atTop]
    refine ⟨t + 1, fun s hs => ?_⟩
    have hs' : s = t + 1 + (s - (t + 1)) := by omega
    rw [hs']
    exact greedy_absorbing A x ht (s - (t + 1))

theorem proof : OMA.R_Erdos282_erdos_282_variants_graham_R1.H1 := by
  constructor
  · intro h x hx d hd a _ hgcd
    exact (eventually_zero_iff_exists_le_zero _ x).mp (h x hx a d hd hgcd)
  · intro h x hx a d hd hgcd
    have hset : {n : ℕ | n ≡ a [MOD d]} = {n : ℕ | n ≡ a % d [MOD d]} := by
      ext n
      simp only [Set.mem_setOf_eq, Nat.ModEq, Nat.mod_mod]
    have hgcd_mod : (a % d).gcd d = a.gcd d := by
      rw [← Nat.gcd_rec, Nat.gcd_comm]
    rw [hset, eventually_zero_iff_exists_le_zero]
    exact h x hx d hd (a % d) (Nat.mod_lt a (by omega)) (by rwa [hgcd_mod])

end OMA.P_Erdos282_erdos_282_variants_graham_R1_H1

theorem OMA.solution : OMA.R_Erdos282_erdos_282_variants_graham_R1.H1 :=
  OMA.P_Erdos282_erdos_282_variants_graham_R1_H1.proof
