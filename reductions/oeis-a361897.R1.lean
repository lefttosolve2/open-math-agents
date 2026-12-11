import OMAStatements.S_oeis_a361897

/-!
It suffices to control the first `2^k` entries of row `2^k`. A binary
segment remains binary under successive absolute differences and covers the
leading terms through row `2^(k+1) - 1`. At these checkpoints the parity is
determined by just two entries of the original divisor-count row.
-/

namespace OMA.R_oeis_a361897_R1

open OMA.S_oeis_a361897

/-- Uniform bound at the dyadic checkpoints, allowing the value two. -/
def H1 : Prop := ∀ k i : ℕ, i < 2^k → G (2^k) i ≤ 2

/-- Exclude two at checkpoints whose original endpoints have equal parity. -/
def H2 : Prop :=
  ∀ k i : ℕ, i < 2^k → G 0 i % 2 = G 0 (i + 2^k) % 2 → G (2^k) i ≠ 2

private theorem dyadic_parity (e r i : ℕ) :
    G (r + 2^e) i % 2 = (G r i + G r (i + 2^e)) % 2 := by
  induction e generalizing r i with
  | zero =>
      simp only [pow_zero, G]
      omega
  | succ e ih =>
      let d : ℕ := 2^e
      have hd : (2 : ℕ)^(e + 1) = d + d := by simp [d, pow_succ, Nat.mul_two]
      have hl : G (r + d) i % 2 = (G r i + G r (i + d)) % 2 := ih r i
      have hr : G (r + d) (i + d) % 2 = (G r (i + d) + G r ((i + d) + d)) % 2 :=
        ih r (i + d)
      rw [hd, ← Nat.add_assoc r, ← Nat.add_assoc i, ih (r + d) i]
      change (G (r + d) i + G (r + d) (i + d)) % 2 =
        (G r i + G r ((i + d) + d)) % 2
      omega

private theorem binary_triangle (r w : ℕ) (h : ∀ i < w, G r i ≤ 1) :
    ∀ t i : ℕ, t + i < w → G (r + t) i ≤ 1 := by
  intro t
  induction t with
  | zero => simpa using h
  | succ t ih =>
      intro i hi
      have hl := ih i (by omega)
      have hr := ih (i + 1) (by omega)
      rw [Nat.add_succ, G]
      omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361897.main := by
  intro h₁ h₂ n hn
  change G (n - 1) 0 = 0 ∨ G (n - 1) 0 = 1
  by_cases hzero : n - 1 = 0
  · simp [hzero, G]
  let k := Nat.log 2 (n - 1)
  let r : ℕ := 2^k
  have hlo : r ≤ n - 1 := Nat.pow_log_le_self 2 hzero
  have hhi : n - 1 < r + r := by
    simpa only [r, k, pow_succ, Nat.mul_two] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n - 1)
  have hsegment : ∀ i < r, G r i ≤ 1 := by
    intro i hi
    have hbound : G r i ≤ 2 := h₁ k i hi
    have hpar := dyadic_parity k 0 i
    rw [Nat.zero_add] at hpar
    change G r i % 2 = (G 0 i + G 0 (i + 2^k)) % 2 at hpar
    by_contra! hlarge
    have htwo : G r i = 2 := by omega
    exact h₂ k i hi (by omega) htwo
  have hlast := binary_triangle r r hsegment (n - 1 - r) 0 (by omega)
  have heq : r + (n - 1 - r) = n - 1 := by omega
  rw [heq] at hlast
  omega

end OMA.R_oeis_a361897_R1
