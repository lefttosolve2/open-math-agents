import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2
import Mathlib

/-!
# Even Prime-Gap Parametrization (`R3`) for `Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R2.H2`

Writing the larger prime factor as `r = p + 2 * d` (`1 ≤ d`), we decouple the 18-form
balanced semiprime problem into:
1. (`H1`) Additive prime-gap sector reduction: if `p` and `p + 2 * d` are primes with
   `1 ≤ d`, `p ≤ 4 * c * d`, and `(4 * c - 2) * d ≤ p`, then `(p, p + 2 * d)` satisfies
   all four balanced-semiprime sector inequalities.
2. (`H2`) Coprimality and parity invariant: every prime divisor `p` of
   `(2431 * 18!) / (i + 1) * (t + 1) - 1` (`i < 18`) satisfies `i < p` and `Odd p`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R3

open Finset

/-- Even prime-gap sector condition: for `r = p + 2 * d` with `p, r` prime and `1 ≤ d`,
the bounds `(4 * c - 2) * d ≤ p ≤ 4 * c * d` imply all four sector inequalities. -/
def H1 : Prop :=
  ∀ c p d : ℕ, 0 < c → 1 ≤ d → p.Prime → (p + 2 * d).Prime →
    p ≤ 4 * c * d → (4 * c - 2) * d ≤ p →
    let r := p + 2 * d
    p < r ∧ c * (r - p) < p ∧ p ≤ 2 * (c * (r - p)) ∧ 2 * (c * (r - p)) ≤ r

/-- Small-prime exclusion with parity: every prime divisor of the `i`-th linear form
(`i < 18`) exceeds `i` and is odd. -/
def H2 : Prop :=
  ∀ i t p : ℕ, i < 18 → p.Prime →
    p ∣ (2431 * Nat.factorial 18) / (i + 1) * (t + 1) - 1 → i < p ∧ Odd p

/-- Open core: simultaneous even-gap prime pairs `p, p + 2 * d` factoring all 18 forms. -/
def H3 : Prop :=
  ∃ t : ℕ, ∀ i ∈ range 18, ∃ p d : ℕ,
    p.Prime ∧ (p + 2 * d).Prime ∧ 1 ≤ d ∧
    p ≤ 4 * (i + 1) * d ∧ (4 * (i + 1) - 2) * d ≤ p ∧
    (2431 * Nat.factorial 18) / (i + 1) * (t + 1) - 1 = p * (p + 2 * d)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 h3
  obtain ⟨t, ht⟩ := h3
  refine ⟨t, fun i hi => ?_⟩
  have hi18 : i < 18 := mem_range.mp hi
  obtain ⟨p, d, hp, hr, hd, hle1, hle2, hfac⟩ := ht i hi
  have hpdvd : p ∣ (2431 * Nat.factorial 18) / (i + 1) * (t + 1) - 1 := by
    rw [hfac]
    exact dvd_mul_right p (p + 2 * d)
  have hip := (h2 i t p hi18 hp hpdvd).1
  have hsec := h1 (i + 1) p d (Nat.succ_pos i) hd hp hr hle1 hle2
  exact ⟨p, p + 2 * d, hp, hr, hip, hsec, hfac⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R3
