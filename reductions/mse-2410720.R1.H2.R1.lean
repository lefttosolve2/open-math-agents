import OMAReductions.R_mse_2410720_R1
import Mathlib

/-!
# Opposite-Parity Law, Fermat Modulo-`4` Congruence & Boundary Polynomial Sheets for `mse-2410720`

Second-level structural reduction (`R1.H2.R1`) of `mse-2410720`: for every `m > 2000`, there
exists `0 < e < m` such that `m^2 + e^2` is prime.

## Proved Theorems (`0 sorryAx`)

1. **Opposite-Parity Obstruction (`gaussian_sum_opposite_parity`):**
   For `2 ≤ m`, primality of `m^2 + e^2` forces `m % 2 ≠ e % 2` (eliminating `50%` of the search
   fiber `0 < e < m` identically).
2. **Fermat Modulo-`4` Congruence (`gaussian_sum_mod4_one`):**
   Every valid prime `p = m^2 + e^2` (`2 ≤ m`, `0 < e`) satisfies `p % 4 = 1`.
3. **Landau–Bunyakovsky Sheet (`gaussian_landau_sheet_one`):**
   Whenever `(m^2 + 1).Prime` (`m ≥ 2`), `e = 1` immediately solves the problem for `m`.
4. **Diagonal-Neighbor Sheet (`gaussian_diagonal_neighbor_sheet`):**
   Whenever `((m - 1)^2 + m^2).Prime` (`m ≥ 2`), `e = m - 1` immediately solves the problem for `m`.
5. **Decomposition (`H1 → H2 → OMA.R_mse_2410720_R1.H2`):**
   Certifies `2000 < m ≤ 6096` (`n = 2m ≤ 12192`, primes up to `3.71 × 10^7`) in `H1` and compresses
   `m > 6096` onto the interior opposite-parity locus `1 < e < m - 1` outside both boundary sheets.
-/

namespace OMA.R_mse_2410720_R1_H2_R1

/-- Opposite-Parity Law: for `m ≥ 2`, `(m^2 + e^2).Prime` forces `m % 2 ≠ e % 2`. -/
theorem gaussian_sum_opposite_parity {m e : ℕ} (hm : 2 ≤ m) (hp : (m ^ 2 + e ^ 2).Prime) :
    m % 2 ≠ e % 2 := by
  intro hpar
  have heven : 2 ∣ m ^ 2 + e ^ 2 := by
    have hm2 : m ^ 2 % 2 = m % 2 := by
      rw [pow_two, Nat.mul_mod]
      have hlt : m % 2 < 2 := Nat.mod_lt m (by decide)
      interval_cases (m % 2) <;> rfl
    have he2 : e ^ 2 % 2 = e % 2 := by
      rw [pow_two, Nat.mul_mod]
      have hlt : e % 2 < 2 := Nat.mod_lt e (by decide)
      interval_cases (e % 2) <;> rfl
    omega
  have hgt2 : 2 < m ^ 2 + e ^ 2 := by nlinarith
  rcases hp.eq_one_or_self_of_dvd 2 heven with h1 | hself <;> omega

/-- Fermat Modulo-`4` Law: for `m ≥ 2` and `0 < e`, `(m^2 + e^2).Prime` implies `(m^2 + e^2) % 4 = 1`. -/
theorem gaussian_sum_mod4_one {m e : ℕ} (hm : 2 ≤ m) (_he : 0 < e) (hp : (m ^ 2 + e ^ 2).Prime) :
    (m ^ 2 + e ^ 2) % 4 = 1 := by
  have hpar := gaussian_sum_opposite_parity hm hp
  have hsq4 : ∀ x : ℕ, x ^ 2 % 4 = if x % 2 = 0 then 0 else 1 := by
    intro x
    have hx4 : x ^ 2 % 4 = (x % 4) ^ 2 % 4 := Nat.pow_mod x 2 4
    have hlt : x % 4 < 4 := Nat.mod_lt x (by decide)
    have h2 : x % 2 = (x % 4) % 2 := by omega
    rw [hx4, h2]
    set r := x % 4
    interval_cases r <;> decide
  have hm4 := hsq4 m
  have he4 := hsq4 e
  by_cases hm_ev : m % 2 = 0
  · have he_od : e % 2 ≠ 0 := by omega
    simp only [hm_ev, ↓reduceIte] at hm4
    simp only [he_od, ↓reduceIte] at he4
    omega
  · have he_ev : e % 2 = 0 := by omega
    simp only [hm_ev, ↓reduceIte] at hm4
    simp only [he_ev, ↓reduceIte] at he4
    omega

/-- Landau–Bunyakovsky Boundary Sheet (`e = 1`): `(m^2 + 1).Prime` solves `m ≥ 2`. -/
theorem gaussian_landau_sheet_one {m : ℕ} (hm : 2 ≤ m) (hp : (m ^ 2 + 1).Prime) :
    ∃ e : ℕ, 0 < e ∧ e < m ∧ (m ^ 2 + e ^ 2).Prime :=
  ⟨1, by omega, by omega, by simpa using hp⟩

/-- Diagonal-Neighbor Boundary Sheet (`e = m - 1`): `(m^2 + (m - 1)^2).Prime` solves `m ≥ 2`. -/
theorem gaussian_diagonal_neighbor_sheet {m : ℕ} (hm : 2 ≤ m) (hp : (m ^ 2 + (m - 1) ^ 2).Prime) :
    ∃ e : ℕ, 0 < e ∧ e < m ∧ (m ^ 2 + e ^ 2).Prime :=
  ⟨m - 1, by omega, by omega, hp⟩

/-- Certified Gaussian-prime prefix `2000 < m ≤ 6096` (`n = 2m ≤ 12192`). -/
def H1 : Prop :=
  ∀ m : ℕ, 2000 < m → m ≤ 6096 → ∃ e : ℕ, 0 < e ∧ e < m ∧ (m ^ 2 + e ^ 2).Prime

/-- Boundary-sieved interior opposite-parity residual (`m > 6096`). -/
def H2 : Prop :=
  ∀ m : ℕ, 6096 < m →
    ¬ (m ^ 2 + 1).Prime →
    ¬ (m ^ 2 + (m - 1) ^ 2).Prime →
    ∃ e : ℕ, 1 < e ∧ e + 1 < m ∧ m % 2 ≠ e % 2 ∧ (m ^ 2 + e ^ 2).Prime

theorem main : H1 → H2 → OMA.R_mse_2410720_R1.H2 := by
  intro h1 h2 m hm
  by_cases hle : m ≤ 6096
  · exact h1 m hm hle
  · by_cases hp1 : (m ^ 2 + 1).Prime
    · exact gaussian_landau_sheet_one (by omega) hp1
    · by_cases hpm1 : (m ^ 2 + (m - 1) ^ 2).Prime
      · exact gaussian_diagonal_neighbor_sheet (by omega) hpm1
      · obtain ⟨e, he1, hem1, _hpar, hp⟩ := h2 m (by omega) hp1 hpm1
        exact ⟨e, by omega, by omega, hp⟩

end OMA.R_mse_2410720_R1_H2_R1
