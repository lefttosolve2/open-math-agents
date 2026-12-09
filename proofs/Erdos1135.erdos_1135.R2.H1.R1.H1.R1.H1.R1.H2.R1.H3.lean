import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H2_R1

/-! Step Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H1.R1.H2.R1.H3: every listed class modulo 16384 descends in 13 accelerated steps,
because its class modulo `2 ^ 13` does (`residue_affine` from the reduction gives the affine form). -/

open Function

/-- The accelerated Collatz map of the reduction. -/
def collatzT (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- A residue class `r = n % 2 ^ k` settles every `n` in it: by `residue_affine`,
`T^[k] (2 ^ k * x + r) = a * x + T^[k] r`, and the second condition bounds the slope `a` by `2 ^ k`. -/
theorem descent (k n : ℕ) (h : collatzT^[k] (n % 2 ^ k) < n % 2 ^ k ∧
    collatzT^[k] (2 ^ k + n % 2 ^ k) ≤ 2 ^ k + collatzT^[k] (n % 2 ^ k)) : collatzT^[k] n < n := by
  obtain ⟨a, ha⟩ := OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1.residue_affine
    collatzT (fun _ => rfl) k (n % 2 ^ k)
  have h1 := ha 1
  have h2 := ha (n / 2 ^ k)
  rw [mul_one, mul_one] at h1
  rw [Nat.div_add_mod] at h2
  have := Nat.mul_le_mul_right (n / 2 ^ k) (show a ≤ 2 ^ k by omega)
  have := Nat.div_add_mod n (2 ^ k)
  omega

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro n _ h
  refine ⟨13, descent 13 n ?_⟩
  rw [← Nat.mod_mod_of_dvd n (show 2 ^ 13 ∣ 16384 by norm_num)]
  revert h; generalize n % 16384 = r; revert r; decide +kernel
