import OMAStatements.S_mse_3098077
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3098077.main := by
  intro a x ha h1 hrec
  have hpos : ∀ n, 1 ≤ n → 0 < x n := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        simp [h1]
      · rw [hrec k (by omega)]
        have hxk := ih (by omega)
        positivity
  have hsq : ∀ n, 1 ≤ n → a ≤ x (n + 1) ^ 2 := by
    intro n hn
    have hx := hpos n hn
    have hx0 : x n ≠ 0 := hx.ne'
    have hxy : x n * (a / x n) = a := by field_simp
    rw [hrec n hn, div_pow, le_div_iff₀ (by norm_num)]
    nlinarith [sq_nonneg (x n - a / x n), hxy]
  have hanti : ∀ k, x (k + 2 + 1) ≤ x (k + 2) := by
    intro k
    have hx : 0 < x (k + 2) := hpos (k + 2) (by omega)
    have hs : a ≤ x (k + 2) ^ 2 := hsq (k + 1) (by omega)
    rw [hrec (k + 2) (by omega), div_le_iff₀ (by norm_num)]
    have hd : a / x (k + 2) ≤ x (k + 2) := by
      rw [div_le_iff₀ hx]
      nlinarith
    linarith
  have hmono : Antitone (fun k => x (k + 2)) := antitone_nat_of_succ_le (fun k => hanti k)
  have hbdd : BddBelow (Set.range (fun k => x (k + 2))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (hpos (k + 2) (by omega)).le
  exact ⟨_, (Filter.tendsto_add_atTop_iff_nat 2).mp (tendsto_atTop_ciInf hmono hbdd)⟩
