import OMAStatements.S_arxiv_2003_09570
import Mathlib

/-!
Write u for the unitary and V for V n. The covariance relation gives V u^k = u^(n k) V.
Compressing the range-projection sum by V gives ∑_{i<n} T_i T_i⋆ = 1 with T_i := V⋆ u^i V and
T_0 = 1, so the positive terms T_i T_i⋆ (0 < i < n) sum to zero, hence each T_i vanishes.
For m = i + n q with 0 < i < n, V⋆ u^m V = T_i u^q = 0; negative exponents follow by taking adjoints.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_09570.main := by
  intro B _ S V U _ hgt _ hiso hcov hsum n z hz
  have hN : 1 < (n : ℕ) := hgt n n.2
  have hcov' : V n * (U : B) = (U : B) ^ (n : ℕ) * V n := by
    rw [hcov n, SubmonoidClass.coe_pow]
  have hcomm : ∀ k : ℕ, V n * (U : B) ^ k = (U : B) ^ ((n : ℕ) * k) * V n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, hcov', ← mul_assoc, ← pow_add, mul_add, mul_one]
  have hT : ∀ j : ℕ, j + 1 < (n : ℕ) → star (V n) * (U : B) ^ (j + 1) * V n = 0 := by
    let _ := CStarAlgebra.spectralOrder B
    let _ := CStarAlgebra.spectralOrderedRing B
    have hs : star (V n) * (∑ i ∈ Finset.range (n : ℕ),
        (↑(U ^ i) : B) * V n * star (V n) * star ((↑(U ^ i) : B))) * V n =
        star (V n) * 1 * V n := by rw [hsum n]
    rw [Finset.mul_sum, Finset.sum_mul] at hs
    have hterm : ∀ i : ℕ, star (V n) * ((↑(U ^ i) : B) * V n * star (V n) *
        star ((↑(U ^ i) : B))) * V n =
        (star (V n) * (U : B) ^ i * V n) * star (star (V n) * (U : B) ^ i * V n) := by
      intro i
      simp only [SubmonoidClass.coe_pow, star_mul, star_star, mul_assoc]
    simp only [hterm] at hs
    obtain ⟨M, hM⟩ : ∃ M, (n : ℕ) = M + 1 := ⟨(n : ℕ) - 1, by omega⟩
    rw [hM, Finset.sum_range_succ', pow_zero, mul_one, hiso n, star_one, mul_one,
      add_eq_right, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_star_self_nonneg _)] at hs
    intro j hj
    exact (CStarRing.mul_star_self_eq_zero_iff _).mp (hs j (Finset.mem_range.mpr (by omega)))
  have hzero : ∀ m : ℕ, ¬ (n : ℕ) ∣ m → star (V n) * (U : B) ^ m * V n = 0 := by
    intro m hm
    have hlt : m % (n : ℕ) < n := Nat.mod_lt _ (by omega)
    have hpos : m % (n : ℕ) ≠ 0 := fun h => hm (Nat.dvd_of_mod_eq_zero h)
    obtain ⟨j, hj⟩ : ∃ j, m % (n : ℕ) = j + 1 := ⟨m % (n : ℕ) - 1, by omega⟩
    have h0 := hT j (by omega)
    calc star (V n) * (U : B) ^ m * V n
        = star (V n) * (U : B) ^ (m % (n : ℕ)) * ((U : B) ^ ((n : ℕ) * (m / (n : ℕ))) * V n) := by
          conv_lhs => rw [← Nat.mod_add_div m (n : ℕ), pow_add]
          simp only [mul_assoc]
      _ = star (V n) * (U : B) ^ (j + 1) * V n * (U : B) ^ (m / (n : ℕ)) := by
          rw [← hcomm, hj]
          simp only [mul_assoc]
      _ = 0 := by rw [h0, zero_mul]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · rw [zpow_natCast, SubmonoidClass.coe_pow]
    exact hzero m (fun h => hz (Int.natCast_dvd_natCast.mpr h))
  · rw [zpow_neg, zpow_natCast, ← Unitary.star_eq_inv, Unitary.coe_star, SubmonoidClass.coe_pow]
    have h1 := hzero m (fun h => hz (dvd_neg.mpr (Int.natCast_dvd_natCast.mpr h)))
    calc star (V n) * star ((U : B) ^ m) * V n = star (star (V n) * (U : B) ^ m * V n) := by
          simp only [star_mul, star_star, mul_assoc]
      _ = 0 := by rw [h1, star_zero]
