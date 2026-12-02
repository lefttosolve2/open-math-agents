import OMAReductions.R_OeisA249609_conjecture_R2

-- Step OeisA249609.conjecture.R2.H1: hypothesis H1 of reduction OeisA249609.conjecture.R2
-- Credit: @rich2600
-- Method: BEP (Binary Equation Paths, Rich Wagner, github.com/bepCreator/ndd) carry-free block law:
-- for a < 2^k the binary weight of a + 2^k * b is w(a) + w(b). With e = f + 1,
--   C(2^e + d, 2) = C(d,2) + 2^f * ((2d - 1) + 2^(f+1)),
-- and C(d,2) < 2^f, 2d - 1 < 2^(f+1), so the three blocks are bit-disjoint and the weights add:
--   w = w(C(d,2)) + (1 + w(d - 1)) + 1.
namespace BEP_A249609

-- binary weight
abbrev w (n : ℕ) : ℕ := (Nat.digits 2 n).count 1

theorem w_zero : w 0 = 0 := by simp [w]

theorem w_bit (r m : ℕ) (hr : r < 2) : w (r + 2 * m) = r + w m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · interval_cases r <;> simp [w]
  · have h := Nat.digits_add 2 (by norm_num) r m hr (Or.inr hm.ne')
    unfold w; rw [h]
    interval_cases r <;> simp <;> omega

-- BEP carry-free block law: a low block below `2^k` and a high block add their weights.
theorem w_block (k : ℕ) : ∀ a b : ℕ, a < 2 ^ k → w (a + 2 ^ k * b) = w a + w b := by
  induction k with
  | zero => intro a b ha; simp at ha; subst ha; simp [w_zero]
  | succ k ih =>
    intro a b ha
    have h1 : a + 2 ^ (k + 1) * b = a % 2 + 2 * (a / 2 + 2 ^ k * b) := by
      rw [pow_succ]; have := Nat.mod_add_div a 2; nlinarith
    have h2 : a / 2 < 2 ^ k := by rw [pow_succ] at ha; omega
    rw [h1, w_bit _ _ (Nat.mod_lt _ (by norm_num)), ih _ _ h2]
    conv_rhs => rw [← Nat.mod_add_div a 2, w_bit _ _ (Nat.mod_lt _ (by norm_num))]
    ring

theorem choose_two_eq (f d : ℕ) (hd : 0 < d) :
    (2 ^ (f + 1) + d).choose 2 = d.choose 2 + 2 ^ f * ((2 * d - 1) + 2 ^ (f + 1) * 1) := by
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
  have hA : (2 ^ (f + 1) + (c + 1)).choose 2 * 2 = (2 ^ (f + 1) + (c + 1)) * (2 ^ (f + 1) + c) := by
    rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd]
    congr 1
  have hB : (c + 1).choose 2 * 2 = (c + 1) * c := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.div_mul_cancel]
    exact (Nat.even_mul_pred_self (c + 1)).two_dvd
  have h2 : (2 : ℕ) ^ (f + 1) = 2 * 2 ^ f := by ring
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by norm_num)
  rw [hA, Nat.add_mul ((c + 1).choose 2), hB, show 2 * (c + 1) - 1 = 2 * c + 1 by omega, h2]
  ring

theorem main : ∀ e d : ℕ, 0 < d → 2 * d - 1 < 2 ^ e → d * (d - 1) < 2 ^ e →
    (Nat.digits 2 ((2 ^ e + d).choose 2)).count 1 =
      2 + (Nat.digits 2 (d - 1)).count 1 + (Nat.digits 2 (d.choose 2)).count 1 := by
  intro e d hd h1 h2
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := by
    rcases e with _ | f
    · simp at h1; omega
    · exact ⟨f, rfl⟩
  have hc : d.choose 2 < 2 ^ f := by
    rw [Nat.choose_two_right]; rw [pow_succ] at h2; omega
  change w _ = 2 + w (d - 1) + w (d.choose 2)
  rw [choose_two_eq f d hd, w_block f _ _ hc, w_block (f + 1) _ _ h1,
    show 2 * d - 1 = 1 + 2 * (d - 1) by omega, w_bit 1 _ (by norm_num)]
  have : w 1 = 1 := by simp [w]
  rw [this]; ring

end BEP_A249609

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R2.H1 := BEP_A249609.main
