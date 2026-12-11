import OMAStatements.S_oeis_a364855

-- Reduction oeis-a364855.R1 of A364855: Initial digit of 3^(3^n) (A055777(n)).
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a364855_R1

open Filter
open scoped Topology
open OMA.S_oeis_a364855

private theorem head_digit_eq_div {x : ℕ} (hx : x ≠ 0) :
    ((Nat.digits 10 x).getLast?.getD 0) = x / 10 ^ Nat.log 10 x := by
  let digits := Nat.digits 10 x
  have hnil : digits ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx
  have hlen : digits.dropLast.length = Nat.log 10 x := by
    rw [List.length_dropLast]
    change (Nat.digits 10 x).length - 1 = _
    rw [Nat.length_digits 10 x (by decide) hx]
    omega
  have hdrop : digits.drop (Nat.log 10 x) = [digits.getLast hnil] := by
    rw [← hlen]
    conv_lhs => rw [← List.dropLast_append_getLast hnil]
    simp
  rw [Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide : 2 ≤ (10 : ℕ))]
  change digits.getLast?.getD 0 = Nat.ofDigits 10 (digits.drop (Nat.log 10 x))
  rw [List.getLast?_eq_getLast_of_ne_nil hnil, hdrop]
  simp

private theorem leading_digit_interval (n d : ℕ) (hd : 0 < d) :
    initialDigit n = d ↔
      Real.logb 10 d ≤ Int.fract ((3 : ℝ) ^ n * Real.logb 10 3) ∧
      Int.fract ((3 : ℝ) ^ n * Real.logb 10 3) < Real.logb 10 (d + 1 : ℝ) := by
  let x : ℕ := 3 ^ (3 ^ n)
  let k := Nat.log 10 x
  have hx : 0 < x := by positivity
  have hb : 1 < (10 : ℝ) := by norm_num
  have hxR : 0 < (x : ℝ) := by exact_mod_cast hx
  have hpow (j : ℕ) : Real.logb 10 ((10 : ℝ) ^ j) = (j : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one hb, mul_one]
  have hfloor : ⌊Real.logb 10 (x : ℝ)⌋ = (k : ℤ) := by
    apply Int.floor_eq_iff.mpr
    have hlo : (10 : ℝ) ^ k ≤ x := by exact_mod_cast Nat.pow_log_le_self 10 hx.ne'
    have hhi : (x : ℝ) < (10 : ℝ) ^ (k + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < (10 : ℕ)) x
    have hlo' := Real.logb_le_logb_of_le hb (by positivity : 0 < (10 : ℝ) ^ k) hlo
    have hhi' := Real.logb_lt_logb hb hxR hhi
    rw [hpow] at hlo' hhi'
    exact_mod_cast And.intro hlo' hhi'
  have horbit : (3 : ℝ) ^ n * Real.logb 10 3 = Real.logb 10 (x : ℝ) := by
    simp [x, Real.logb_pow]
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hprod (y : ℝ) (hy : 0 < y) :
      Real.logb 10 (y * (10 : ℝ) ^ k) = Real.logb 10 y + k := by
    rw [Real.logb_mul hy.ne' (by positivity), hpow]
  have hlower : Real.logb 10 d ≤ Real.logb 10 x - k ↔ (d : ℝ) * 10 ^ k ≤ x := by
    rw [le_sub_iff_add_le, ← hprod _ hdR, Real.logb_le_logb hb (by positivity) hxR]
  have hupper : Real.logb 10 x - k < Real.logb 10 (d + 1 : ℝ) ↔
      (x : ℝ) < (d + 1 : ℝ) * 10 ^ k := by
    rw [sub_lt_iff_lt_add, ← hprod _ (by positivity), Real.logb_lt_logb_iff hb hxR (by positivity)]
  change (Nat.digits 10 x).getLast?.getD 0 = d ↔ _
  rw [head_digit_eq_div hx.ne', horbit, Int.fract, hfloor, Int.cast_natCast, hlower, hupper]
  have hden : 0 < (10 : ℕ) ^ k := by positivity
  have hquot : x / 10 ^ k = d ↔ d * 10 ^ k ≤ x ∧ x < (d + 1) * 10 ^ k := by
    rw [← Nat.le_div_iff_mul_le hden, ← Nat.div_lt_iff_lt_mul hden]
    omega
  exact_mod_cast hquot

/-- The cumulative orbit frequencies at logarithms of prime digits. -/
def H1 : Prop :=
  ∀ d : ℕ, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 →
    Tendsto (fun N : ℕ => (((Finset.range N).filter (fun n =>
      Int.fract ((3 : ℝ) ^ n * Real.logb 10 3) < Real.logb 10 (d : ℝ))).card : ℝ) / N)
      atTop (𝓝 (Real.logb 10 (d : ℝ)))

/-- The cumulative orbit frequencies at logarithms of composite digits. -/
def H2 : Prop :=
  ∀ d : ℕ, d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 9 →
    Tendsto (fun N : ℕ => (((Finset.range N).filter (fun n =>
      Int.fract ((3 : ℝ) ^ n * Real.logb 10 3) < Real.logb 10 (d : ℝ))).card : ℝ) / N)
      atTop (𝓝 (Real.logb 10 (d : ℝ)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364855.main := by
  intro h1 h2
  let C (d N : ℕ) := (Finset.range N).filter (fun n =>
    Int.fract ((3 : ℝ) ^ n * Real.logb 10 3) < Real.logb 10 (d : ℝ))
  let F (d N : ℕ) : ℝ := ((C d N).card : ℝ) / N
  have h0 : Tendsto (F 1) atTop (𝓝 (Real.logb 10 (1 : ℕ))) := by
    have hF : F 1 = fun _ => (0 : ℝ) := by
      funext N
      simp [F, C, not_lt.mpr (Int.fract_nonneg _)]
    simp [hF]
  have hb : 1 < (10 : ℝ) := by norm_num
  have h10 : Tendsto (F 10) atTop (𝓝 (Real.logb 10 (10 : ℕ))) := by
    rw [show ((10 : ℕ) : ℝ) = 10 by norm_num, Real.logb_self_eq_one hb]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    simp [F, C, Int.fract_lt_one, hN.ne']
  have hF (d : ℕ) (hl : 1 ≤ d) (hu : d ≤ 10) :
      Tendsto (F d) atTop (𝓝 (Real.logb 10 (d : ℝ))) := by
    interval_cases d
    · exact h0
    · exact h1 _ (by decide)
    · exact h1 _ (by decide)
    · exact h2 _ (by decide)
    · exact h1 _ (by decide)
    · exact h2 _ (by decide)
    · exact h1 _ (by decide)
    · exact h2 _ (by decide)
    · exact h2 _ (by decide)
    · exact h10
  left
  intro i
  let d := i.val + 1
  have hi := i.isLt
  have hd : 0 < d := by dsimp [d]; omega
  have hlimit := (hF (d + 1) (by omega) (by dsimp [d]; omega)).sub
    (hF d (by omega) (by dsimp [d]; omega))
  have htarget : Real.logb 10 ((d + 1 : ℕ) : ℝ) - Real.logb 10 (d : ℝ) =
      Real.log (((i.val : ℝ) + 2) / ((i.val : ℝ) + 1)) / Real.log 10 := by
    have hratio : (((d + 1 : ℕ) : ℝ) / (d : ℝ)) =
        ((i.val : ℝ) + 2) / ((i.val : ℝ) + 1) := by
      simp only [d, Nat.cast_add, Nat.cast_one]
      ring
    rw [← Real.logb_div (by positivity) (by positivity), hratio]
    rfl
  rw [htarget] at hlimit
  refine hlimit.congr fun N => ?_
  have hsubset : C d N ⊆ C (d + 1) N := by
    intro n hn
    obtain ⟨hnN, hnd⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨hnN, hnd.trans_le ?_⟩
    apply Real.logb_le_logb_of_le hb (by positivity)
    exact_mod_cast Nat.le_succ d
  have hdiff : C (d + 1) N \ C d N = (Finset.range N).filter (fun n => initialDigit n = d) := by
    ext n
    simp only [C, Finset.mem_sdiff, Finset.mem_filter, leading_digit_interval n d hd,
      Nat.cast_add, Nat.cast_one]
    grind
  have hcard := Finset.card_sdiff_of_subset hsubset
  rw [hdiff] at hcard
  change ((C (d + 1) N).card : ℝ) / N - ((C d N).card : ℝ) / N = _
  rw [← sub_div, ← Nat.cast_sub (Finset.card_le_card hsubset), ← hcard]

end OMA.R_oeis_a364855_R1
