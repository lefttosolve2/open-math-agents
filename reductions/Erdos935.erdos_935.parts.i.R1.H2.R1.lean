import OMAReductions.R_Erdos935_erdos_935_parts_i_R1

-- Reduction Erdos935.erdos_935.parts.i.R1.H2.R1 of step Erdos935.erdos_935.parts.i.R1.H2
-- Credit: @shunendo181-boop

/-!
# Erdős 935 (i), product of `2`-full parts: the case `ℓ = 1` proved, the rest split at `ℓ = 3`

`H2` of `Erdos935.erdos_935.parts.i.R1` asks, for every `ε > 0` and `ℓ ≥ 1`, that
`∏_{m = n}^{n + ℓ} B₂(m) < n ^ (2 + ε)` for all large `n`.

* `ℓ = 1` is proved here (`ell_one`): `B₂(m)` divides `m`, so `B₂(n) B₂(n + 1) ≤ n (n + 1)`,
  and `n (n + 1) < 2 n² ≤ n² · n ^ ε` once `n ^ ε ≥ 2`.
* `H1` (`ℓ = 2`, three consecutive integers): open; the first case not settled by `B₂(m) ≤ m`.
* `H2` (`ℓ ≥ 3`): open.
-/

open Filter

namespace OMA.R_Erdos935_erdos_935_parts_i_R1_H2_R1

/-- Three consecutive integers (`ℓ = 2`). -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ((∏ m ∈ Finset.Icc n (n + 2), Erdos367.B 2 m : ℕ) : ℝ) < (n : ℝ) ^ (2 + ε)

/-- Four or more consecutive integers (`ℓ ≥ 3`). -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ, 3 ≤ ℓ → ∀ᶠ n : ℕ in atTop,
    ((∏ m ∈ Finset.Icc n (n + ℓ), Erdos367.B 2 m : ℕ) : ℝ) < (n : ℝ) ^ (2 + ε)

/-- The `2`-full part of `m ≥ 1` divides `m`, so it is at most `m`. -/
lemma B_le (m : ℕ) (hm : 1 ≤ m) : Erdos367.B 2 m ≤ m := by
  apply Nat.le_of_dvd (by omega)
  unfold Erdos367.B
  calc ∏ i ∈ m.factorization.support with 2 ≤ m.factorization i, i ^ m.factorization i
      ∣ ∏ i ∈ m.factorization.support, i ^ m.factorization i :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    _ = m := Nat.prod_factorization_pow_eq_self (by omega)

/-- The case `ℓ = 1`: `B₂(n) B₂(n + 1) ≤ n (n + 1) < n ^ (2 + ε)` for large `n`. -/
theorem ell_one (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ((∏ m ∈ Finset.Icc n (n + 1), Erdos367.B 2 m : ℕ) : ℝ) < (n : ℝ) ^ (2 + ε) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 2), eventually_ge_atTop 2] with n hn hn2
  have hI : Finset.Icc n (n + 1) = {n, n + 1} := by
    ext a; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hI, Finset.prod_pair (by omega)]
  have h1 : Erdos367.B 2 n * Erdos367.B 2 (n + 1) ≤ n * (n + 1) :=
    Nat.mul_le_mul (B_le n (by omega)) (B_le (n + 1) (by omega))
  have h1r : ((Erdos367.B 2 n * Erdos367.B 2 (n + 1) : ℕ) : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1) := by
    exact_mod_cast h1
  have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hpos : (0 : ℝ) < n := by linarith
  have hsplit : (n : ℝ) ^ (2 + ε) = (n : ℝ) ^ 2 * (n : ℝ) ^ ε := by
    rw [Real.rpow_add hpos, Real.rpow_two]
  rw [hsplit]
  have : (n : ℝ) ^ 2 * 2 ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ ε :=
    mul_le_mul_of_nonneg_left hn (by positivity)
  nlinarith

/-- Main: `ℓ = 1` is proved, `ℓ = 2` is `H1`, `ℓ ≥ 3` is `H2`. -/
theorem main : H1 → H2 → OMA.R_Erdos935_erdos_935_parts_i_R1.H2 := by
  intro h1 h2 ε hε ℓ hℓ
  rcases (show ℓ = 1 ∨ ℓ = 2 ∨ 3 ≤ ℓ by omega) with rfl | rfl | h3
  · exact ell_one ε hε
  · exact h1 ε hε
  · exact h2 ε hε ℓ h3

end OMA.R_Erdos935_erdos_935_parts_i_R1_H2_R1
