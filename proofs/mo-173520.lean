import OMAStatements.S_mo_173520

namespace OMA.P_mo_173520
open OMA.S_mo_173520

theorem solution : ∀ a b : ℕ, Nat.Coprime a b → 1 < a → 1 < b →
    (¬ ∃ i j : ℕ, a * b - a - b = i * a + j * b) ∧
    (∀ k : ℕ, a * b - a - b < k → ∃ i j : ℕ, k = i * a + j * b) := by
  intro a b hcop ha hb
  have hab : a + b ≤ a * b := by nlinarith
  constructor
  · rintro ⟨i, j, hij⟩
    have hEq : a * b = (i + 1) * a + (j + 1) * b := by
      have : a * b - a - b + a + b = a * b := by omega
      linarith
    have ha_dvd : a ∣ (j + 1) * b := by
      refine ⟨b - (i + 1), ?_⟩
      have hi_lt : i + 1 ≤ b := by nlinarith
      zify [hi_lt] at hEq ⊢
      linarith
    have ha_dvd_j : a ∣ j + 1 := hcop.dvd_of_dvd_mul_right ha_dvd
    have hj_ge : a ≤ j + 1 := Nat.le_of_dvd (by omega) ha_dvd_j
    nlinarith
  · intro k hk
    have hbez : (1 : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b := by
      have := Nat.gcd_eq_gcd_ab a b
      rw [hcop.gcd_eq_one] at this
      exact_mod_cast this
    let x0 : ℤ := (k : ℤ) * Nat.gcdA a b
    let y0 : ℤ := (k : ℤ) * Nat.gcdB a b
    have hxy0 : (k : ℤ) = (a : ℤ) * x0 + (b : ℤ) * y0 := by
      dsimp only [x0, y0]
      linear_combination (k : ℤ) * hbez
    let i_int : ℤ := x0 % (b : ℤ)
    have hi_nonneg : 0 ≤ i_int := Int.emod_nonneg x0 (by omega)
    have hi_lt : i_int < (b : ℤ) := Int.emod_lt_of_pos x0 (by omega)
    let q : ℤ := x0 / (b : ℤ)
    have hx0_eq : x0 = (b : ℤ) * q + i_int := by
      dsimp only [q, i_int]
      linarith [Int.emod_add_mul_ediv x0 (b : ℤ)]
    let j_int : ℤ := y0 + (a : ℤ) * q
    have hcomb : (k : ℤ) = i_int * (a : ℤ) + j_int * (b : ℤ) := by
      dsimp only [j_int]
      linear_combination hxy0 + (a : ℤ) * hx0_eq
    have hj_nonneg : 0 ≤ j_int := by
      have hk_int : (a : ℤ) * (b : ℤ) - (a : ℤ) - (b : ℤ) < (k : ℤ) := by
        zify [hab] at hk ⊢; omega
      nlinarith
    refine ⟨i_int.toNat, j_int.toNat, ?_⟩
    zify
    rw [Int.toNat_of_nonneg hi_nonneg, Int.toNat_of_nonneg hj_nonneg]
    exact hcomb

end OMA.P_mo_173520

theorem OMA.solution : type_of% @OMA.S_mo_173520.main := OMA.P_mo_173520.solution
