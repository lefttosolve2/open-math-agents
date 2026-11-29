import OMAStatements.S_mo_432947

namespace OMA.mo_432947_proof

private lemma choose_sq_mul_le (k : ℕ) :
    Nat.choose (2 * k) k ^ 2 * (2 * k + 1) ≤ 16 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 0 < (k + 1) ^ 2 := by positivity
    apply Nat.le_of_mul_le_mul_left _ hpos
    have hrec : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) =
        2 * (2 * k + 1) * Nat.choose (2 * k) k := by
      simpa [Nat.centralBinom_eq_two_mul_choose] using Nat.succ_mul_centralBinom_succ k
    have hpoly : (2 * k + 1) * (2 * k + 3) ≤ 4 * (k + 1) ^ 2 := by
      calc
        (2 * k + 1) * (2 * k + 3) ≤ (2 * k + 1) * (2 * k + 3) + 1 := Nat.le_succ _
        _ = 4 * (k + 1) ^ 2 := by ring
    calc
      (k + 1) ^ 2 * (Nat.choose (2 * (k + 1)) (k + 1) ^ 2 * (2 * (k + 1) + 1))
          = ((k + 1) * Nat.choose (2 * (k + 1)) (k + 1)) ^ 2 * (2 * k + 3) := by ring
      _ = (2 * (2 * k + 1) * Nat.choose (2 * k) k) ^ 2 * (2 * k + 3) := by rw [hrec]
      _ = 4 * ((2 * k + 1) * (2 * k + 3)) * (Nat.choose (2 * k) k ^ 2 * (2 * k + 1)) := by ring
      _ ≤ 4 * ((2 * k + 1) * (2 * k + 3)) * 16 ^ k := Nat.mul_le_mul_left _ ih
      _ ≤ 4 * (4 * (k + 1) ^ 2) * 16 ^ k :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hpoly)
      _ = (k + 1) ^ 2 * 16 ^ (k + 1) := by rw [pow_succ']; ring

private lemma choose_four_bound (k : ℕ) :
    ((Nat.choose (2 * k) k : ℝ) ^ 4) / 256 ^ k ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
  have h1 := choose_sq_mul_le k
  have h2 : (Nat.choose (2 * k) k ^ 2 * (2 * k + 1)) ^ 2 ≤ (16 ^ k) ^ 2 :=
    Nat.pow_le_pow_left h1 2
  have hk : k + 1 ≤ 2 * k + 1 := Nat.add_le_add_right (Nat.le_mul_of_pos_left k Nat.zero_lt_two) 1
  have h3 : (k + 1) ^ 2 ≤ (2 * k + 1) ^ 2 := Nat.pow_le_pow_left hk 2
  have h16 : (16 ^ k) ^ 2 = 256 ^ k := by
    rw [← pow_mul, mul_comm, pow_mul, show (16 : ℕ) ^ 2 = 256 by norm_num]
  have hnat : Nat.choose (2 * k) k ^ 4 * (k + 1) ^ 2 ≤ 256 ^ k := by
    calc
      Nat.choose (2 * k) k ^ 4 * (k + 1) ^ 2
          ≤ Nat.choose (2 * k) k ^ 4 * (2 * k + 1) ^ 2 := Nat.mul_le_mul_left _ h3
      _ = (Nat.choose (2 * k) k ^ 2 * (2 * k + 1)) ^ 2 := by ring
      _ ≤ (16 ^ k) ^ 2 := h2
      _ = 256 ^ k := h16
  have hreal : ((Nat.choose (2 * k) k : ℝ) ^ 4) * ((k : ℝ) + 1) ^ 2 ≤ (256 : ℝ) ^ k := by
    have hr := (Nat.cast_le (α := ℝ)).2 hnat
    push_cast at hr
    exact hr
  have hden1 : (0 : ℝ) < (256 : ℝ) ^ k := by positivity
  have hden2 : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden1 hden2, one_mul]
  exact hreal

end OMA.mo_432947_proof

theorem OMA.solution : type_of% @OMA.S_mo_432947.main := by
  have hsum : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    have h : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (2 : ℕ)) :=
      (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)
    have hs : Summable (fun k : ℕ => (1 : ℝ) / ((k.succ : ℕ) : ℝ) ^ (2 : ℕ)) :=
      h.comp_injective Nat.succ_injective
    simpa [Nat.cast_succ] using hs
  refine hsum.of_nonneg_of_le (fun k => by positivity) OMA.mo_432947_proof.choose_four_bound
