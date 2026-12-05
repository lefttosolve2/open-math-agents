import OMAReductions.R_Bugeaud01_problem_10_3_R1_H1_R1

/-!
Bridge: a uniform bound `1 < n ^ k * |exp n - m|` over all positive naturals `m` gives
Waldschmidt's form `n ^ (-c) < distToNearestInt (exp n)` with `c = k`. For `n ≥ 2`, `exp n ≥ 3`,
so the nearest integer to `exp n` is positive and is a natural `m ≥ 1`; then rewrite the real
power `n ^ (-k)` as `(n ^ k)⁻¹`.
-/

namespace OMABugeaudBridge

lemma round_exp_pos (n : ℕ) (hn : 2 ≤ n) : 1 ≤ round (Real.exp n) := by
  have h1 : (n : ℝ) + 1 ≤ Real.exp n := Real.add_one_le_exp _
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 := abs_sub_round (Real.exp n)
  have h4 : Real.exp n - round (Real.exp n) ≤ 1 / 2 := (abs_le.mp h3).2
  have h5 : (0 : ℝ) < (round (Real.exp n) : ℝ) := by linarith
  have h6 : (0 : ℤ) < round (Real.exp n) := by exact_mod_cast h5
  omega

end OMABugeaudBridge

theorem OMA.solution : OMA.R_Bugeaud01_problem_10_3_R1_H1_R1.H1 := by
  rintro ⟨k, hk, h⟩
  refine ⟨k, by exact_mod_cast hk, fun n hn => ?_⟩
  have hr := OMABugeaudBridge.round_exp_pos n hn
  set r := round (Real.exp n) with hrdef
  have hm : ((r.toNat : ℕ) : ℝ) = (r : ℝ) := by
    have : ((r.toNat : ℤ)) = r := Int.toNat_of_nonneg (by omega)
    rw [← Int.cast_natCast, this]
  have key := h n hn r.toNat (by omega)
  rw [hm] at key
  have hnpos : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpk : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hnpos k
  rw [Real.rpow_neg hnpos.le, Real.rpow_natCast, distToNearestInt, ← hrdef, inv_eq_one_div,
    div_lt_iff₀' hpk]
  exact key
