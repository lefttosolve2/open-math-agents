import OMAStatements.S_oeis_a338632
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a338632.main := by
  intro A _ ⟨R, hA, hR⟩
  let φ := map (Int.castRingHom (ZMod 4))
  let r (k : ℕ) := φ (R k)
  let c (k : ℕ) : ZMod 4 := ↑(2 * k + 3)
  let d (k : ℕ) := r 0 - C (c k) * r (k + 1)
  have ha : φ A = 1 + X * r 0 := by
    exact eq_add_of_sub_eq' (by simpa [φ, r] using congrArg φ hA)
  have hr k : r k + X * (r k * d k) = 1 := by
    have h := congrArg φ (hR k)
    simp only [map_mul, map_sub, map_one, map_natCast] at h
    change r k * (φ A - ↑(2 * k + 3) * φ X * r (k + 1)) = 1 at h
    rw [ha, show φ X = X from map_X _, ← map_natCast (C (R := ZMod 4))] at h
    dsimp only [d, c]
    linear_combination h
  have hc k : c k = if Even k then 3 else 1 := by
    dsimp only [c]
    rw [← ZMod.natCast_mod]
    by_cases h : Even k <;> simp only [h, if_true, if_false] <;>
      rw [Nat.even_iff] at h
    · rw [show (2 * k + 3) % 4 = 3 by omega]; rfl
    · rw [show (2 * k + 3) % 4 = 1 by omega]; rfl
  have H (n k : ℕ) : coeff n (r k) = if n = 0 then 1 else if Even k then 2 else 0 := by
    induction n using Nat.strong_induction_on generalizing k with
    | h n ih =>
      cases n with
      | zero =>
        simpa [coeff_zero_eq_constantCoeff_apply] using congrArg constantCoeff (hr k)
      | succ m =>
        have hd (j : ℕ) (hj : j ≤ m) : coeff j (d k) = if Even k then 2 else 0 := by
          dsimp only [d]
          rw [map_sub, coeff_C_mul, ih j (by omega) 0, ih j (by omega) (k + 1), hc]
          by_cases hp : Even k <;> by_cases hz : j = 0 <;>
            simp [hp, hz, Nat.even_add_one]
          all_goals decide
        -- Every summand with positive first index is a multiple of four.
        have hm : coeff m (r k * d k) = if Even k then 2 else 0 := by
          rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => coeff i (r k) * coeff j (d k)), Finset.sum_eq_single 0]
          · simp [ih 0 (by omega) k, hd m le_rfl]
          · intro i hi hi0
            rw [Finset.mem_range] at hi
            rw [ih i (by omega) k, hd _ (by omega), if_neg hi0]
            split <;> decide
          · simp
        have h := congrArg (coeff (m + 1)) (hr k)
        simp only [map_add, coeff_succ_X_mul, hm, coeff_one, Nat.succ_ne_zero, if_false] at h ⊢
        by_cases hp : Even k <;> simp [hp] at h ⊢
        · exact (show ∀ x : ZMod 4, x + 2 = 0 → x = 2 by decide) _ h
        · exact h
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  apply (ZMod.intCast_eq_intCast_iff' _ 2 4).mp
  change coeff (m + 1) (φ A) = 2
  rw [ha, map_add, coeff_one, coeff_succ_X_mul, H]
  simp [show m ≠ 0 by omega]
