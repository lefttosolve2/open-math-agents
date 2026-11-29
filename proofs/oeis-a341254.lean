import OMAStatements.S_oeis_a341254

open OMA.S_oeis_a341254

theorem OMA.solution : type_of% @OMA.S_oeis_a341254.main := by
  intro n hn
  have hr : r ^ 2 = 2 * r + 1 / 4 := by unfold r; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hr2 : 0 < r - 2 ∧ r - 2 < 1 / 4 := by
    unfold r
    have : 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 5 / 2 :=
      ⟨(Real.lt_sqrt (by norm_num)).2 (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩
    constructor <;> linarith
  have irr : Irrational r := by
    unfold r
    simpa only [Nat.cast_ofNat] using
      ((by norm_num : Irrational (Real.sqrt 5)).natCast_add 2).div_natCast (m := 2) (by decide)
  let m : ℤ := ⌊r * n⌋
  let e : ℝ := r * n - m
  have he : 0 < e ∧ e < 1 :=
    ⟨sub_pos.mpr (lt_of_le_of_ne (Int.floor_le _)
      ((irr.mul_natCast (by omega : n ≠ 0)).ne_int m).symm),
      by linarith [Int.lt_floor_add_one (r * n)]⟩
  have hd : 0 < (r - 2) * e ∧ (r - 2) * e < 1 / 4 := ⟨mul_pos hr2.1 he.1, by nlinarith⟩
  let z : ℤ := 2 * m + (n / 4 : ℕ)
  have hz : (z : ℝ) = 2 * (m : ℝ) + ((n / 4 : ℕ) : ℝ) := by push_cast [z]; rfl
  have hnqr : (n : ℝ) = 4 * ((n / 4 : ℕ) : ℝ) + ((n % 4 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod n 4).symm
  have tot : (n : ℝ) * r ^ 2 = (z : ℝ) + ((n % 4 : ℕ) : ℝ) / 4 + 2 * e := by
    rw [hr, hz]; dsimp only [e]; linarith
  have out : r * (m : ℝ) = (z : ℝ) + ((n % 4 : ℕ) : ℝ) / 4 - (r - 2) * e := by
    have : r * (m : ℝ) = (n : ℝ) * r ^ 2 - r * e := by dsimp only [e]; ring
    rw [this, tot]; ring
  have ha : a n = ⌊r * (m : ℝ)⌋ := rfl
  by_cases hrem : n % 4 = 0
  · norm_num [hrem] at out tot
    have hf : a n = z - 1 := by
      rw [ha]; exact Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    rw [hf]; push_cast; constructor <;> linarith
  · have hlo : (1 : ℝ) ≤ ((n % 4 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n % 4 by omega)
    have hhi : ((n % 4 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show n % 4 ≤ 3 by omega)
    have hf : a n = z := by
      rw [ha]; exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    rw [hf]; constructor <;> linarith
