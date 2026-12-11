import OMAStatements.S_oeis_a122955

-- Reduction oeis-a122955.R1 of A122955: Numbers k such that although the number of digits in 5^k is larger, the sum of the digits is less than that of the previous power 
-- Credit: @para1lel
-- Length jumps have a logarithmic density, split by digit-sum comparison.

namespace OMA.R_oeis_a122955_R1

open Filter Topology
open OMA.S_oeis_a122955 (IsTerm termCount)

/-- Among digit-length increases, the upward and downward digit-sum counts balance. -/
def H1 : Prop :=
  let jump (k : ℕ) := 1 ≤ k ∧ (Nat.digits 10 (5 ^ (k - 1))).length < (Nat.digits 10 (5 ^ k)).length
  let s (k : ℕ) := (Nat.digits 10 (5 ^ k)).sum
  Tendsto (fun N : ℕ =>
    ((((Finset.range (N + 1)).filter (fun k => jump k ∧ s (k - 1) < s k)).card : ℝ) -
      (termCount N : ℝ)) / N) atTop (𝓝 0)

/-- Among digit-length increases, digit-sum ties have density zero. -/
def H2 : Prop :=
  let jump (k : ℕ) := 1 ≤ k ∧ (Nat.digits 10 (5 ^ (k - 1))).length < (Nat.digits 10 (5 ^ k)).length
  let s (k : ℕ) := (Nat.digits 10 (5 ^ k)).sum
  Tendsto (fun N : ℕ =>
    (((Finset.range (N + 1)).filter (fun k => jump k ∧ s (k - 1) = s k)).card : ℝ) / N) atTop (𝓝 0)

theorem count_length_jumps (g : ℕ → ℕ) (hm : Monotone g) (hs : ∀ k, g (k + 1) ≤ g k + 1)
    (N : ℕ) : Nat.count (fun k => 1 ≤ k ∧ g (k - 1) < g k) (N + 1) = g N - g 0 := by
  induction N with
  | zero => simp [Nat.count_one]
  | succ N ih =>
    change Nat.count (fun k => 1 ≤ k ∧ g (k - 1) < g k) (N + 1 + 1) = g (N + 1) - g 0
    rw [Nat.count_succ, ih]
    simp only [Nat.le_add_left, true_and, Nat.add_sub_cancel]
    have hle := hm (Nat.le_succ N)
    have h₀ := hm (Nat.zero_le N)
    have hstep := hs N
    simp only [Nat.succ_eq_add_one] at *
    split <;> omega

theorem compare_card_partition (F : Finset ℕ) (p : ℕ → Prop) [DecidablePred p]
    (u v : ℕ → ℕ) :
    (F.filter p).card = (F.filter (fun k => p k ∧ u k < v k)).card +
      (F.filter (fun k => p k ∧ v k < u k)).card + (F.filter (fun k => p k ∧ u k = v k)).card := by
  have hsum (q : ℕ → Prop) [DecidablePred q] :
      (F.filter q).card = ∑ k ∈ F, if q k then (1 : ℕ) else 0 := by
    simpa only [Nat.cast_id] using (Finset.natCast_card_filter (R := ℕ) q F)
  rw [hsum p, hsum (fun k => p k ∧ u k < v k), hsum (fun k => p k ∧ v k < u k),
    hsum (fun k => p k ∧ u k = v k), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hp : p k
  · rcases lt_trichotomy (u k) (v k) with h | h | h
    · simp [hp, h, not_lt_of_ge h.le, h.ne]
    · simp [hp, h]
    · simp [hp, h, not_lt_of_ge h.le, h.ne']
  · simp [hp]

theorem jump_density :
    let g (k : ℕ) := (Nat.digits 10 (5 ^ k)).length
    Tendsto (fun N : ℕ =>
      (((Finset.range (N + 1)).filter (fun k => 1 ≤ k ∧ g (k - 1) < g k)).card : ℝ) / N)
      atTop (𝓝 (Real.log 5 / Real.log 10)) := by
  let g (k : ℕ) := (Nat.digits 10 (5 ^ k)).length
  have hb : 1 < (10 : ℕ) := by decide
  have hm : Monotone g := fun _ _ h => Nat.le_length_digits_le 10 _ _ (Nat.pow_le_pow_right (by decide) h)
  have hstep (k : ℕ) : g (k + 1) ≤ g k + 1 := by
    apply (Nat.digits_length_le_iff hb _).2
    have h := Nat.lt_base_pow_length_digits (b := 10) (m := 5 ^ k) hb
    change 5 ^ k < 10 ^ g k at h
    rw [pow_succ, pow_succ]
    exact (Nat.mul_lt_mul_of_pos_right h (by decide : 0 < 5)).trans_le
      (Nat.mul_le_mul_left _ (by decide : 5 ≤ 10))
  have hcount (N : ℕ) := count_length_jumps g hm hstep N
  have h0 : g 0 = 1 := by decide
  have hlog : 0 < Real.log 10 := Real.log_pos (by norm_num)
  let α := Real.log 5 / Real.log 10
  have hlen (N : ℕ) : (N : ℝ) * α < g N ∧ (g N : ℝ) ≤ (N : ℝ) * α + 1 := by
    have hlow := Nat.lt_base_pow_length_digits (b := 10) (m := 5 ^ N) hb
    have hu := Nat.base_pow_length_digits_le 10 (5 ^ N) hb (by positivity)
    have hl' : (5 : ℝ) ^ N < (10 : ℝ) ^ g N := by exact_mod_cast hlow
    have hu' : (10 : ℝ) ^ g N ≤ 10 * (5 : ℝ) ^ N := by exact_mod_cast hu
    have hl := Real.log_lt_log (by positivity) hl'
    have hu := Real.log_le_log (by positivity) hu'
    rw [Real.log_pow, Real.log_pow] at hl
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hu
    dsimp [α]
    rw [← mul_div_assoc]
    refine ⟨(div_lt_iff₀ hlog).2 hl, ?_⟩
    rw [← sub_le_iff_le_add, le_div_iff₀ hlog]
    nlinarith only [hu]
  have hlow : Tendsto (fun N : ℕ => α - 1 / (N : ℝ)) atTop (𝓝 α) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hpos : 1 ≤ g N := h0 ▸ hm (Nat.zero_le N)
    rw [← Nat.count_eq_card_filter_range, hcount, h0, Nat.cast_sub hpos, Nat.cast_one]
  · rw [le_div_iff₀ hN', sub_mul, div_mul_cancel₀ _ hN'.ne']
    linarith only [(hlen N).1]
  · rw [div_le_iff₀ hN']
    linarith only [(hlen N).2]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a122955.main := by
  classical
  intro hbal htie
  let g (k : ℕ) := (Nat.digits 10 (5 ^ k)).length
  let jump (k : ℕ) := 1 ≤ k ∧ g (k - 1) < g k
  let s (k : ℕ) := (Nat.digits 10 (5 ^ k)).sum
  let J (N : ℕ) := ((Finset.range (N + 1)).filter jump).card
  let U (N : ℕ) := ((Finset.range (N + 1)).filter (fun k => jump k ∧ s (k - 1) < s k)).card
  let E (N : ℕ) := ((Finset.range (N + 1)).filter (fun k => jump k ∧ s (k - 1) = s k)).card
  have hj : Tendsto (fun N : ℕ => (J N : ℝ) / N) atTop (𝓝 (Real.log 5 / Real.log 10)) := jump_density
  have hb : Tendsto (fun N : ℕ => ((U N : ℝ) - termCount N) / N) atTop (𝓝 0) := hbal
  have he : Tendsto (fun N : ℕ => (E N : ℝ) / N) atTop (𝓝 0) := htie
  have h := ((hj.sub hb).sub he).div_const 2
  simp only [sub_zero] at h
  rw [show Real.log 5 / Real.log 10 / 2 = Real.log 5 / Real.log 100 by
    rw [← show (10 : ℝ) ^ (2 : ℕ) = 100 by norm_num, Real.log_pow, div_div]
    rw [Nat.cast_ofNat, mul_comm (Real.log 10)]] at h
  refine h.congr fun N => ?_
  have hc : J N = U N + termCount N + E N := by
    have hdown : ((Finset.range (N + 1)).filter (fun k => jump k ∧ s k < s (k - 1))).card =
        termCount N := by
      unfold termCount
      congr 1
      apply Finset.filter_congr
      intro k _
      simp only [jump, g, s, IsTerm, and_assoc]
    rw [← hdown]
    exact compare_card_partition (Finset.range (N + 1)) jump (fun k => s (k - 1)) s
  have hc' : (J N : ℝ) = (U N : ℝ) + termCount N + E N := by exact_mod_cast hc
  change ((J N : ℝ) / N - ((U N : ℝ) - termCount N) / N - (E N : ℝ) / N) / 2 = _
  rw [hc', ← sub_div, ← sub_div, show (U N : ℝ) + termCount N + E N -
      ((U N : ℝ) - termCount N) - E N = 2 * termCount N by ring]
  ring

end OMA.R_oeis_a122955_R1
