import OMAReductions.R_oeis_a091508_R1_H2_R2

-- Proof oeis-a091508.R1.H2.R2.H1
-- Credit: @billylubanski

open OMA.S_oeis_a091508

/-- The four parity classes have budgets 3,4,5,6. An addition moves
to the next budget. A nontrivial division at least halves the value. -/
lemma CloitreBound.profile (n j : ℕ) (hn : 0 < n) :
    1 ≤ b n j ∧ ∃ e : ℕ, j+3 ≤ 4*e +
      (if j % 2 = 0 then (if b n j % 2 = 0 then 6 else 4)
        else (if b n j % 2 = 0 then 3 else 5)) ∧
    b n j ≤
      (if j % 2 = 0 then (if b n j % 2 = 0 then 6 else 4)
        else (if b n j % 2 = 0 then 3 else 5))*(j+1) + n/2^e := by
  induction j with
  | zero =>
      refine ⟨hn,0,?_⟩
      by_cases hz : n % 2 = 0 <;> norm_num [b,hz]
  | succ j ih =>
    obtain ⟨hx,e,hj,hu⟩ := ih
    rw [b]
    by_cases hg : Nat.gcd (j+2) (b n j) = 1
    · rw [if_pos hg]
      have hpar : j % 2 ≠ 0 ∨ b n j % 2 ≠ 0 := by
        by_contra! h
        have he := Nat.dvd_gcd (by omega : 2 ∣ j+2) (by omega : 2 ∣ b n j)
        rw [hg] at he
        omega
      constructor
      · omega
      · refine ⟨e,?_⟩
        split_ifs at hj hu ⊢ <;> omega
    · rw [if_neg hg]
      have hgp : 0 < Nat.gcd (j+2) (b n j) := Nat.gcd_pos_of_pos_left _ (by omega)
      have hgn : 2 ≤ Nat.gcd (j+2) (b n j) := by omega
      have hd := Nat.gcd_dvd_right (j+2) (b n j)
      have hp := Nat.div_pos (Nat.le_of_dvd hx hd) hgp
      have hq : b n j / Nat.gcd (j+2) (b n j) ≤ b n j / 2 := Nat.div_le_div_left hgn (by decide)
      have hm : b n j ≤ 6*(j+1)+n/2^e := by split_ifs at hu <;> omega
      have hp' : j+3 ≤ 4*e+6 := by split_ifs at hj <;> omega
      refine ⟨hp,e+1,?_⟩
      rw [pow_succ,← Nat.div_div_eq_div_mul]
      split_ifs <;> omega

theorem OMA.solution : OMA.R_oeis_a091508_R1_H2_R2.H1 := by
  intro n j hn hj
  obtain ⟨hl,e,he,hu⟩ := CloitreBound.profile n j hn
  have hj' : j/4 ≤ e := by split_ifs at he <;> omega
  have hz := Nat.div_eq_of_lt (hj.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hj'))
  rw [hz] at hu
  exact ⟨hl, by split_ifs at hu <;> omega⟩
