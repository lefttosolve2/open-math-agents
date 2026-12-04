import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R1
import Mathlib

-- Step Goormaghtigh.goormaghtigh_conjecture.R1.H1.R1.H1: hypothesis H1 of reduction
-- Goormaghtigh.goormaghtigh_conjecture.R1.H1.R1
-- Credit: @MBimrose
--
-- Content: the cubic branch of Yuan's theorem (J. Number Theory 112 (2005) 20-25) reduced to the
-- closed-form polynomial-exponential equation, i.e. the implication from
--   (x^2 + x + 1) * (y - 1) + 1 = y^(2k+5)  =>  x = 5 or x = 90
-- to the repunit statement `repunit x 3 = 31 or repunit x 3 = 8191`.

/-!
# The cubic branch of Goormaghtigh, from the closed-form equation back to repunits

A Goormaghtigh number is a number with repunit representations of at least three digits in two
distinct bases, `N = Goormaghtigh.repunit x 3 = Goormaghtigh.repunit y n` with `x ≠ y`.  The merged
reduction `Goormaghtigh.goormaghtigh_conjecture.R1.H1.R1` isolates the case of an odd number `n` of
digits in the other base (Yuan 2005: then `N = 31` or `N = 8191`) and rewrites it as a statement
about a single polynomial-exponential equation, with no repunits in it.  This file proves that the
rewriting loses nothing: the closed-form equation implies the repunit conclusion.

The mathematical content is the following.

* `repunit_three`: three digits are the quadratic `x ↦ x ^ 2 + x + 1`, so the hypothesis of the
  closed-form step is `repunit x 3 = repunit y n` with the right-hand side expanded.
* `three_digit_inj`: `t ↦ t ^ 2 + t + 1` is injective on `ℕ` (it is strictly monotone), so the case
  `n = 3` of the repunit equality forces `x = y` and is excluded by `x ≠ y`.  Since `n` is odd,
  `n ≥ 5` from then on.
* `repunit_lt_digits`: `repunit b d < repunit b d'` for `d < d'` and `1 ≤ b` — the extra digits are
  positive.  With `repunit_mono_base` (`repunit` is monotone in the base) this gives `y < x`: if
  `x ≤ y` then `repunit x 3 ≤ repunit y 3 < repunit y n`, contradicting the equality.  The base
  comparison is exactly the hypothesis `2 ≤ y < x` that the closed-form step needs.
* `repunit_cast_geom`: `(y - 1) * repunit y n = y ^ n - 1`, the geometric-sum identity, proved over
  `ℤ` (`geom_sum_mul`) so that the truncated subtraction of `ℕ` never appears; multiplication of the
  repunit equality by `y - 1` then turns it into `(x ^ 2 + x + 1) * (y - 1) + 1 = y ^ n` with
  `n = 2 * k + 5` (`Odd n` and `3 ≤ n` give the index `k`), which is the antecedent of the
  closed-form step after casting back to `ℕ`.
* Finally `x = 5` gives `repunit 5 3 = 31` and `x = 90` gives `repunit 90 3 = 8191`.
-/

namespace OMA.GoormaghtighBridge

open Finset

/-- Three digits in base `b` are the quadratic `b ^ 2 + b + 1`. -/
lemma repunit_three (b : ℕ) : Goormaghtigh.repunit b 3 = b ^ 2 + b + 1 := by
  simp [Goormaghtigh.repunit, Finset.sum_range_succ]
  ring

/-- `t ↦ t ^ 2 + t + 1` is injective on `ℕ`. -/
lemma three_digit_inj {a b : ℕ} (h : a ^ 2 + a + 1 = b ^ 2 + b + 1) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · nlinarith
  · exact hab
  · nlinarith

/-- `repunit` is monotone in its base. -/
lemma repunit_mono_base {a b d : ℕ} (h : a ≤ b) :
    Goormaghtigh.repunit a d ≤ Goormaghtigh.repunit b d := by
  unfold Goormaghtigh.repunit
  exact Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left h i

/-- More digits give a strictly larger repunit, as soon as the base is at least `1`. -/
lemma repunit_lt_digits {b d d' : ℕ} (hb : 1 ≤ b) (h : d < d') :
    Goormaghtigh.repunit b d < Goormaghtigh.repunit b d' := by
  unfold Goormaghtigh.repunit
  have h1 : ∑ i ∈ Finset.range d, b ^ i < ∑ i ∈ Finset.range (d + 1), b ^ i := by
    rw [Finset.sum_range_succ]
    have hpos : 0 < b ^ d := pow_pos (by omega) d
    omega
  have h2 : ∑ i ∈ Finset.range (d + 1), b ^ i ≤ ∑ i ∈ Finset.range d', b ^ i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      (fun _ _ _ => Nat.zero_le _)
  omega

/-- The geometric-sum identity `(b - 1) * repunit b n = b ^ n - 1`, over `ℤ` so that no truncated
subtraction appears. -/
lemma repunit_cast_geom (b n : ℕ) :
    ((Goormaghtigh.repunit b n : ℕ) : ℤ) * ((b : ℤ) - 1) = (b : ℤ) ^ n - 1 := by
  have h : ((Goormaghtigh.repunit b n : ℕ) : ℤ) = ∑ i ∈ Finset.range n, (b : ℤ) ^ i := by
    unfold Goormaghtigh.repunit
    push_cast
    rfl
  rw [h, geom_sum_mul]

end OMA.GoormaghtighBridge

theorem OMA.solution : OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R1.H1 := by
  intro h x y n hx hy hxy hn hodd heq
  obtain ⟨m, hm⟩ := hodd
  -- `n = 3` would force `x = y`, so the odd number of digits is at least `5`
  have hm2 : 2 ≤ m := by
    rcases Nat.lt_or_ge m 2 with hm' | hm'
    · have hn3 : n = 3 := by omega
      rw [hn3] at heq
      exact absurd (OMA.GoormaghtighBridge.three_digit_inj (by
        rw [← OMA.GoormaghtighBridge.repunit_three x,
          ← OMA.GoormaghtighBridge.repunit_three y]
        exact heq)) hxy
    · exact hm'
  obtain ⟨k, hk⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hnk : n = 2 * k + 5 := by omega
  have hyn : 3 < n := by omega
  -- the base `y` is smaller than `x`: otherwise five or more digits in the larger base exceed
  -- the three digits in the smaller one
  have hyx : y < x := by
    rcases lt_or_ge y x with h' | h'
    · exact h'
    · exfalso
      have h1 : Goormaghtigh.repunit x 3 ≤ Goormaghtigh.repunit y 3 :=
        OMA.GoormaghtighBridge.repunit_mono_base h'
      have h2 : Goormaghtigh.repunit y 3 < Goormaghtigh.repunit y n :=
        OMA.GoormaghtighBridge.repunit_lt_digits (by omega) hyn
      omega
  -- multiply the repunit equality by `y - 1` in `ℤ`
  have hZ : ((x ^ 2 + x + 1 : ℕ) : ℤ) * ((y : ℤ) - 1) + 1 = (y : ℤ) ^ (2 * k + 5) := by
    have heqZ : ((Goormaghtigh.repunit x 3 : ℕ) : ℤ) =
        ((Goormaghtigh.repunit y n : ℕ) : ℤ) := by rw [heq]
    rw [OMA.GoormaghtighBridge.repunit_three] at heqZ
    push_cast at heqZ
    have hgeom := OMA.GoormaghtighBridge.repunit_cast_geom y n
    have hmul : ((x ^ 2 + x + 1 : ℕ) : ℤ) * ((y : ℤ) - 1) = (y : ℤ) ^ n - 1 := by
      rw [← heqZ] at hgeom
      exact hgeom
    have hEq : (y : ℤ) ^ n = (y : ℤ) ^ (2 * k + 5) := by rw [hnk]
    omega
  -- back to `ℕ`, and apply the closed-form hypothesis
  have hNat : (x ^ 2 + x + 1) * (y - 1) + 1 = y ^ (2 * k + 5) := by
    refine Nat.cast_injective (R := ℤ) ?_
    push_cast [Nat.cast_sub (by omega : 1 ≤ y)]
    exact hZ
  obtain h5 | h90 := h x y k (by omega) hyx hNat
  · left
    rw [h5, OMA.GoormaghtighBridge.repunit_three]
    norm_num
  · right
    rw [h90, OMA.GoormaghtighBridge.repunit_three]
    norm_num
