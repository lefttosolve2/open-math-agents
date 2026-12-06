import OMAStatements.S_mo_260813
import Mathlib

/-!
Disproof of mo-260813:

As explained in the MathOverflow comment, the relation `22 * 245 + 1213 * 22 = 27 * 1188` gives
`22 * x ≡ 27 * y (mod 1213)` for `x = 245 * m % 1213` and `y = 1188 * m % 1213`.
When `245 * x ≤ 1213` and `245 * y ≤ 1213`, we have `x ≤ 4` and `y ≤ 4`, so `22 * x < 1213` and
`27 * y < 1213`, forcing `22 * x = 27 * y` and hence `x = 0`. Since `Nat.Coprime 1213 245`, this
forces `1213 ∣ m`, contradicting `1 ≤ m < 1213`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260813.main) := by
  rintro ⟨m, hm1, hm2, hx, hy⟩
  set x : ℕ := 245 * m % 1213
  set y : ℕ := 1188 * m % 1213
  have hx4 : x ≤ 4 := by omega
  have hy4 : y ≤ 4 := by omega
  have hcong : (22 * x) % 1213 = (27 * y) % 1213 := by
    calc (22 * x) % 1213
        = (22 * (245 * m % 1213)) % 1213 := rfl
      _ = (22 * (245 * m)) % 1213 := by rw [Nat.mul_mod_mod]
      _ = (22 * (245 * m) + 1213 * (22 * m)) % 1213 := by rw [Nat.add_mul_mod_self_left]
      _ = (27 * (1188 * m)) % 1213 := by congr 1; ring
      _ = (27 * (1188 * m % 1213)) % 1213 := by rw [Nat.mul_mod_mod]
      _ = (27 * y) % 1213 := rfl
  have heq : 22 * x = 27 * y := by
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcong
  have hx0 : x = 0 := by omega
  have hdvd : 1213 ∣ 245 * m := Nat.dvd_of_mod_eq_zero hx0
  have hdvd_m : 1213 ∣ m :=
    (by decide : Nat.Coprime 1213 245).dvd_of_dvd_mul_left hdvd
  have hm_ge : 1213 ≤ m := Nat.le_of_dvd (by omega) hdvd_m
  omega
