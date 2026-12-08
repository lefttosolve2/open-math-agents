import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R2
import Mathlib

/-!
Step H3 of reduction Erdos242.erdos_242.variants.schinzel_generalization.R2.
Proves the elementary base cases 1 <= a <= 3:
  * a = 1: 1/n = 1/(n+1) + 1/(n(n+1)+1) + 1/(n(n+1)(n(n+1)+1)) for n >= 1.
  * a = 2: reduce even n to a = 1; for odd n >= 3 split 2/n = 1/((n+1)/2) + 1/(n(n+1)/2).
  * a = 3: reduce 3|n to a = 1; n = 2 mod 3 splits via 1 + n; even n = 1 mod 3 splits via
    1 + n/2; odd n = 6r + 1 (r >= 1) uses 3/(6r+1) = 1/(2r+1) + 1/K + 1/(K*M)
    with M = (2r+1)(6r+1) and K = 6r^2 + 4r + 1.
-/

open Filter

private theorem rep_one (n : ℕ) (hn : 1 ≤ n) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      ((1 : ℕ) / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  let m := n * (n + 1)
  have hm2 : 2 ≤ m := by dsimp only [m]; nlinarith
  have hm : n + 1 < m + 1 := by dsimp only [m]; nlinarith
  have hm3 : m + 1 < m * (m + 1) := by nlinarith
  refine ⟨n + 1, m + 1, m * (m + 1), by omega, hm, hm3, ?_⟩
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1q : (n : ℚ) + 1 ≠ 0 := by positivity
  have hmq : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1q : (m : ℚ) + 1 ≠ 0 := by positivity
  have hm_def : (m : ℚ) = (n : ℚ) * ((n : ℚ) + 1) := by
    dsimp only [m]; push_cast; ring
  push_cast
  field_simp
  rw [hm_def]
  ring

private theorem rep_of_div {a n g : ℕ} (hg : 0 < g) (hga : g ∣ a) (hgn : g ∣ n)
    (h : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      ((a / g : ℕ) / (n / g : ℕ) : ℚ) = 1 / x + 1 / y + 1 / z) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (a / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨x, y, z, hx, hxy, hyz, hEq⟩ := h
  refine ⟨x, y, z, hx, hxy, hyz, ?_⟩
  have ha : (a : ℚ) = (g : ℚ) * ((a / g : ℕ) : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' hga).symm
  have hn : (n : ℚ) = (g : ℚ) * ((n / g : ℕ) : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' hgn).symm
  have hgq : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ha, hn, mul_div_mul_left _ _ hgq]
  exact hEq

private theorem rep_of_two_term {a n x y : ℕ} (hn : 0 < n) (hx : 1 ≤ x) (hxy : x < y)
    (h2 : (a / n : ℚ) = 1 / x + 1 / y) :
    ∃ x' y' z' : ℕ, 1 ≤ x' ∧ x' < y' ∧ y' < z' ∧
      (a / n : ℚ) = 1 / x' + 1 / y' + 1 / z' := by
  have hy2 : 2 ≤ y := by omega
  have hy_lt : y + 1 < y * (y + 1) := by nlinarith
  refine ⟨x, y + 1, y * (y + 1), hx, by omega, hy_lt, ?_⟩
  rw [h2, add_assoc]
  congr 1
  have hyq : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hy1q : (y : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem OMA.solution :
    OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R2.H3 := by
  intro a ha1 ha3
  have hcases : a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn => rep_one n hn⟩
  · refine Filter.eventually_atTop.mpr ⟨3, fun n hn => ?_⟩
    by_cases heven : n % 2 = 0
    · exact rep_of_div (by omega) (dvd_refl 2) (Nat.dvd_of_mod_eq_zero heven)
        (rep_one (n / 2) (by omega))
    · let k := (n + 1) / 2
      have hnk : 2 * k = n + 1 := by omega
      have hk2 : 2 ≤ k := by omega
      have hlt : k < k * n := lt_mul_of_one_lt_right (by omega) (by omega)
      refine rep_of_two_term (by omega) (by omega) hlt ?_
      have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hkq : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hnkq : (2 : ℚ) * k = n + 1 := by exact_mod_cast hnk
      have hnq_eq : (n : ℚ) = 2 * k - 1 := by linarith
      push_cast
      field_simp
      rw [hnq_eq]
      ring
  · refine Filter.eventually_atTop.mpr ⟨7, fun n hn => ?_⟩
    by_cases h3 : n % 3 = 0
    · exact rep_of_div (by omega) (dvd_refl 3) (Nat.dvd_of_mod_eq_zero h3)
        (rep_one (n / 3) (by omega))
    · by_cases hmod2 : n % 3 = 2
      · let k := (n + 1) / 3
        have hnk : 3 * k = n + 1 := by omega
        have hk3 : 3 ≤ k := by omega
        have hlt : k < k * n := lt_mul_of_one_lt_right (by omega) (by omega)
        refine rep_of_two_term (by omega) (by omega) hlt ?_
        have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hkq : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hnkq : (3 : ℚ) * k = n + 1 := by exact_mod_cast hnk
        have hnq_eq : (n : ℚ) = 3 * k - 1 := by linarith
        push_cast
        field_simp
        rw [hnq_eq]
        ring
      · by_cases heven : n % 2 = 0
        · let m := n / 2
          have hnm : n = 2 * m := by omega
          let k := (m + 1) / 3
          have hmk : 3 * k = m + 1 := by omega
          have hk1 : 1 ≤ k := by omega
          have hm4 : 4 ≤ m := by omega
          have hlt : 2 * k < n * k := Nat.mul_lt_mul_of_pos_right (by omega) hk1
          refine rep_of_two_term (by omega) (by omega) hlt ?_
          have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hkq : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hnmq : (n : ℚ) = 2 * m := by exact_mod_cast hnm
          have hmkq : (3 : ℚ) * k = m + 1 := by exact_mod_cast hmk
          have hmq_eq : (m : ℚ) = 3 * k - 1 := by linarith
          push_cast
          field_simp
          rw [hnmq, hmq_eq]
          ring
        · let r := n / 6
          have hnr : n = 6 * r + 1 := by omega
          have hr1 : 1 ≤ r := by omega
          let x := 2 * r + 1
          let K := 6 * r * r + 4 * r + 1
          let M := x * n
          have hxK : x < K := by dsimp only [x, K]; nlinarith
          have hM2 : 2 ≤ M := by
            have : 3 * 7 ≤ x * n := Nat.mul_le_mul (by omega) (by omega)
            dsimp only [M]; omega
          have hKM : K < K * M := lt_mul_of_one_lt_right (by omega) (by omega)
          refine ⟨x, K, K * M, by omega, hxK, hKM, ?_⟩
          have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hxq : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hKq : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hMq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hnrq : (n : ℚ) = 6 * r + 1 := by exact_mod_cast hnr
          have hxq_def : (x : ℚ) = 2 * r + 1 := by dsimp only [x]; push_cast; ring
          have hKq_def : (K : ℚ) = 6 * r * r + 4 * r + 1 := by dsimp only [K]; push_cast; ring
          have hMq_def : (M : ℚ) = x * n := by dsimp only [M]; push_cast; ring
          push_cast
          field_simp
          rw [hMq_def, hKq_def, hxq_def, hnrq]
          ring
