import OMAStatements.S_oeis_a369857

/-!
Source: https://oeis.org/A369857
Credit: M. F. Hasler (conjecture), @max-otc (formal statement)

In base four, digits 1 and 2 each contribute one binary one. Digit 0
contributes one fewer and digit 3 one more. Thus it suffices to control
the two extreme digit frequencies, irrespective of the middle digits.
-/

namespace OMA.R_oeis_a369857_R1

open Filter
open scoped Topology

private theorem paired_bits (m : ℕ) :
    ((Nat.digits 2 m).filter (fun d => d = 1)).length +
      ((Nat.digits 4 m).filter (fun d => d = 0)).length =
    (Nat.digits 4 m).length + ((Nat.digits 4 m).filter (fun d => d = 3)).length := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < 4
    · interval_cases m <;> decide
    have hm₀ : m ≠ 0 := by omega
    have hm₂ : m / 2 ≠ 0 := by omega
    have htwo : 1 < (2 : ℕ) := by decide
    have hfour : 1 < (4 : ℕ) := by decide
    have hrec := ih (m / 4) (Nat.div_lt_self (by omega) hfour)
    rw [Nat.digits_eq_cons_digits_div htwo hm₀, Nat.digits_eq_cons_digits_div htwo hm₂,
      Nat.div_div_eq_div_mul, Nat.digits_eq_cons_digits_div hfour hm₀]
    change
      ((m % 2 :: (m / 2) % 2 :: Nat.digits 2 (m / 4)).filter (fun d => d = 1)).length +
        ((m % 4 :: Nat.digits 4 (m / 4)).filter (fun d => d = 0)).length =
      (m % 4 :: Nat.digits 4 (m / 4)).length +
        ((m % 4 :: Nat.digits 4 (m / 4)).filter (fun d => d = 3)).length
    have hr₂ := Nat.mod_lt m (by decide : 0 < 2)
    have hq₂ := Nat.mod_lt (m / 2) (by decide : 0 < 2)
    have hr₄ := Nat.mod_lt m (by decide : 0 < 4)
    have hd₂ := Nat.mod_add_div m 2
    have hdd₂ := Nat.mod_add_div (m / 2) 2
    have hd₄ := Nat.mod_add_div m 4
    have hq : m / 2 / 2 = m / 4 := Nat.div_div_eq_div_mul _ _ _
    have hr : m % 4 = m % 2 + 2 * ((m / 2) % 2) := by omega
    have low : m % 2 = 0 ∨ m % 2 = 1 := by omega
    have high : (m / 2) % 2 = 0 ∨ (m / 2) % 2 = 1 := by omega
    rcases low with hl | hl <;> rcases high with hh | hh <;>
      simp [hr, hl, hh] <;> omega

private theorem quaternary_length (n : ℕ) :
    (n : ℝ) * (Real.log 7 / Real.log 4) ≤ ((Nat.digits 4 (7 ^ n)).length : ℝ) ∧
      ((Nat.digits 4 (7 ^ n)).length : ℝ) ≤ (n : ℝ) * (Real.log 7 / Real.log 4) + 1 := by
  have hpow : (7 : ℕ) ^ n ≠ 0 := by positivity
  have hlog : Real.logb 4 (((7 : ℕ) ^ n : ℕ) : ℝ) = (n : ℝ) * (Real.log 7 / Real.log 4) := by
    push_cast
    exact Real.logb_pow 4 7 n
  rw [Nat.length_digits 4 _ (by decide) hpow, Nat.cast_add, Nat.cast_one, ← hlog,
    ← Real.natFloor_logb_natCast]
  have hpos : 0 ≤ Real.logb 4 (((7 : ℕ) ^ n : ℕ) : ℝ) := by
    apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 4)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hpow
  exact ⟨(Nat.lt_floor_add_one _).le, add_le_add (Nat.floor_le hpos) le_rfl⟩

private theorem length_rate : Tendsto
    (fun n : ℕ => ((Nat.digits 4 (7 ^ n)).length : ℝ) / n) atTop (𝓝 (Real.log 7 / Real.log 4)) := by
  let c := Real.log 7 / Real.log 4
  have hlim := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 1).const_add c
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    apply (le_div_iff₀ hn').2
    change c * (n : ℝ) ≤ _
    rw [mul_comm c]
    exact (quaternary_length n).1
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    calc
      ((Nat.digits 4 (7 ^ n)).length : ℝ) / n ≤ ((n : ℝ) * c + 1) / n :=
        div_le_div_of_nonneg_right (quaternary_length n).2 hn'.le
      _ = c + 1 / n := by rw [add_div, mul_comm (n : ℝ) c, mul_div_cancel_right₀ _ hn'.ne']

/-- The frequency of zero among the base-four digits of `7^n` approaches `1/4`. -/
def H1 : Prop := Tendsto (fun n : ℕ =>
  (((Nat.digits 4 (7 ^ n)).filter (fun d => d = 0)).length : ℝ) / (Nat.digits 4 (7 ^ n)).length)
  atTop (𝓝 (1 / 4))

/-- The frequency of three among the base-four digits of `7^n` approaches `1/4`. -/
def H2 : Prop := Tendsto (fun n : ℕ =>
  (((Nat.digits 4 (7 ^ n)).filter (fun d => d = 3)).length : ℝ) / (Nat.digits 4 (7 ^ n)).length)
  atTop (𝓝 (1 / 4))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a369857.main := by
  intro h₀ h₃
  let L := fun n => ((Nat.digits 4 (7 ^ n)).length : ℝ)
  let C₀ := fun n => (((Nat.digits 4 (7 ^ n)).filter (fun d => d = 0)).length : ℝ)
  let C₃ := fun n => (((Nat.digits 4 (7 ^ n)).filter (fun d => d = 3)).length : ℝ)
  have h₀' : Tendsto (fun n => C₀ n / L n) atTop (𝓝 (1 / 4)) := h₀
  have h₃' : Tendsto (fun n => C₃ n / L n) atTop (𝓝 (1 / 4)) := h₃
  have hb := (h₃'.sub h₀').const_add 1
  rw [sub_self, add_zero] at hb
  have hresult := hb.mul length_rate
  rw [one_mul] at hresult
  refine hresult.congr (fun n => ?_)
  have hL : L n ≠ 0 := by
    dsimp only [L]
    apply Nat.cast_ne_zero.mpr
    rw [Nat.length_digits 4 _ (by decide) (by positivity)]
    omega
  have hpair : (OMA.S_oeis_a369857.a n : ℝ) + C₀ n = L n + C₃ n := by
    dsimp only [OMA.S_oeis_a369857.a, C₀, L, C₃]
    exact_mod_cast paired_bits ((7 : ℕ) ^ n)
  change (1 + (C₃ n / L n - C₀ n / L n)) * (L n / n) = (OMA.S_oeis_a369857.a n : ℝ) / n
  rw [← sub_div, ← div_self hL, ← add_div, ← mul_div_assoc, div_mul_cancel₀ _ hL]
  congr 1
  linarith only [hpair]

end OMA.R_oeis_a369857_R1
