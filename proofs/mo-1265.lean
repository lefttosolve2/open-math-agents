import OMAStatements.S_mo_1265

/-!
Proof of `OMA.S_mo_1265.main`:
For any `k ≥ 1`, `2k(2k + 3) = 4k² + 6k` lies strictly between the consecutive squares
`(2k + 1)² = 4k² + 4k + 1` and `(2k + 2)² = 4k² + 8k + 4`, hence cannot equal `m²`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_1265.main := by
  rintro k hk ⟨m, hm⟩
  have hcomm2 : k * 2 = 2 * k := Nat.mul_comm k 2
  have hcomm3 : k * 3 = 3 * k := Nat.mul_comm k 3
  have h4kk : 2 * k * (2 * k) = 4 * (k * k) := by
    calc
      2 * k * (2 * k) = 2 * (k * 2 * k) := by rw [Nat.mul_assoc, Nat.mul_assoc]
      _ = 2 * (2 * k * k) := by rw [hcomm2]
      _ = 2 * (2 * (k * k)) := by rw [Nat.mul_assoc 2 k k]
      _ = 4 * (k * k) := by rw [← Nat.mul_assoc 2 2 (k * k)]
  have e2 : 2 * k * (2 * k + 3) = 4 * (k * k) + 6 * k := by
    rw [Nat.mul_add, h4kk, Nat.mul_assoc 2 k 3, hcomm3]
    omega
  have e1 : (2 * k + 1) * (2 * k + 1) = 4 * (k * k) + 4 * k + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, h4kk]
    omega
  have e3 : (2 * k + 2) * (2 * k + 2) = 4 * (k * k) + 8 * k + 4 := by
    rw [Nat.add_mul, Nat.mul_add, h4kk, Nat.mul_assoc 2 k 2, hcomm2]
    omega
  have h1 : (2 * k + 1) * (2 * k + 1) < 2 * k * (2 * k + 3) := by omega
  have h2 : 2 * k * (2 * k + 3) < (2 * k + 2) * (2 * k + 2) := by omega
  have hsq : m ^ 2 = m * m := Nat.pow_two m
  by_cases hle : m ≤ 2 * k + 1
  · have hle2 : m * m ≤ (2 * k + 1) * (2 * k + 1) := Nat.mul_le_mul hle hle
    omega
  · have hge : 2 * k + 2 ≤ m := by omega
    have hle2 : (2 * k + 2) * (2 * k + 2) ≤ m * m := Nat.mul_le_mul hge hge
    omega
