import OMAStatements.S_mo_331228

-- Problem: A question about Lagarias inequality
-- Upstream: formal-conjectures statements/mo-331228.lean:0 (declaration OMA.S_mo_331228.main)
-- Credit: @kenja-b (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo_331228

open OMA.S_mo_331228

/-- Real harmonic sum `h k = ∑_{i<k} 1/(i+1)`. -/
noncomputable def h (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, 1 / ((i : ℝ) + 1)

lemma harmonic_eq (n : ℕ) : (harmonic n : ℝ) = h n := by
  simp [harmonic, h, one_div]

lemma h_succ (k : ℕ) : h (k + 1) = h k + 1 / ((k : ℝ) + 1) := by
  simp [h, Finset.sum_range_succ]

lemma h_succ' (m : ℕ) : h (m + 1) = (∑ x ∈ Finset.range m, 1 / ((x : ℝ) + 2)) + 1 := by
  unfold h
  rw [Finset.sum_range_succ']
  congr 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    push_cast; ring_nf
  · simp

lemma tail_sum (m k : ℕ) (hk : m ≤ k) :
    ∑ x ∈ Finset.range m, 1 / (((min (k + x) (k + m - (k + x)) : ℕ) : ℝ) + 1) =
      ∑ x ∈ Finset.range m, 1 / ((x : ℝ) + 2) := by
  have e : ∀ x ∈ Finset.range m,
      1 / (((min (k + x) (k + m - (k + x)) : ℕ) : ℝ) + 1) =
        (fun j : ℕ => 1 / ((j : ℝ) + 2)) (m - 1 - x) := by
    intro x hx
    rw [Finset.mem_range] at hx
    have : min (k + x) (k + m - (k + x)) = (m - 1 - x) + 1 := by omega
    rw [this]; push_cast; ring
  rw [Finset.sum_congr rfl e, Finset.sum_range_reflect (fun j : ℕ => 1 / ((j : ℝ) + 2)) m]

lemma lee_odd (m : ℕ) : leeHarmonic (2 * m + 1) = 2 * h (m + 1) - 1 := by
  unfold leeHarmonic
  have e1 : 2 * m + 1 = (m + 1) + m := by ring
  rw [e1, Finset.sum_range_add]
  have hfirst : ∑ g ∈ Finset.range (m + 1), 1 / (((min g (m + 1 + m - g) : ℕ) : ℝ) + 1) =
      h (m + 1) := by
    unfold h
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [Finset.mem_range] at hg
    rw [min_eq_left (by omega)]
  rw [hfirst, tail_sum m (m + 1) (by omega), h_succ' m]
  ring

lemma lee_even (m : ℕ) :
    leeHarmonic (2 * m + 2) = 2 * h (m + 1) - 1 + 1 / ((m : ℝ) + 2) := by
  unfold leeHarmonic
  have e1 : 2 * m + 2 = (m + 2) + m := by ring
  rw [e1, Finset.sum_range_add]
  have hfirst : ∑ g ∈ Finset.range (m + 2), 1 / (((min g (m + 2 + m - g) : ℕ) : ℝ) + 1) =
      h (m + 2) := by
    unfold h
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [Finset.mem_range] at hg
    rw [min_eq_left (by omega)]
  rw [hfirst, tail_sum m (m + 2) (by omega), h_succ (m + 1), h_succ' m]
  push_cast
  ring

lemma h_ge_one (n : ℕ) (hn : 1 ≤ n) : 1 ≤ h n := by
  have h1 : h 1 = 1 := by simp [h]
  rw [← h1]
  unfold h
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_subset_range.mpr hn
  · intro i _ _; positivity

/-- The gap at odd indices. -/
lemma gap_odd (m : ℕ) (hm : 4 ≤ m) : 7 / 10 ≤ 2 * h (m + 1) - 1 - h (2 * m + 1) := by
  induction m, hm using Nat.le_induction with
  | base => simp [h, Finset.sum_range_succ]; norm_num
  | succ m hm ih =>
    have a1 : h (m + 1 + 1) = h (m + 1) + 1 / ((m : ℝ) + 2) := by
      rw [h_succ]; push_cast; ring
    have a2 : h (2 * (m + 1) + 1) =
        h (2 * m + 1) + 1 / (2 * (m : ℝ) + 2) + 1 / (2 * (m : ℝ) + 3) := by
      have : 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 := by ring
      rw [this, h_succ, h_succ]; push_cast; ring
    rw [a1, a2]
    have hm0 : (0 : ℝ) ≤ m := by positivity
    have b1 : 1 / (2 * (m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) := by
      apply one_div_le_one_div_of_le <;> nlinarith
    have b2 : 1 / (2 * (m : ℝ) + 3) ≤ 1 / ((m : ℝ) + 2) := by
      apply one_div_le_one_div_of_le <;> nlinarith
    linarith

lemma key_large (a b : ℝ) (ha : 1 ≤ a) (hab : a + 7 / 10 ≤ b) :
    a + 2 * Real.exp a * Real.log a ≤ b + Real.exp b * Real.log b := by
  have hl2 := Real.log_two_lt_d9
  have he : 2 * Real.exp a ≤ Real.exp b := by
    have : Real.exp (a + Real.log 2) ≤ Real.exp b := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_add, Real.exp_log (by norm_num)] at this
    linarith
  have hla : 0 ≤ Real.log a := Real.log_nonneg ha
  have hlb : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) (by linarith)
  have hea : 0 < Real.exp a := Real.exp_pos a
  nlinarith [mul_le_mul he hlb hla (Real.exp_pos b).le]

lemma key_small (a b : ℝ) (ha : 1 ≤ a) (hae : a < Real.exp 1) (hab : a ≤ b)
    (hc : 2 ≤ (1 + (b - a) + (b - a) ^ 2 / 2) * (2 - a / b)) :
    a + 2 * Real.exp a * Real.log a ≤ b + Real.exp b * Real.log b := by
  have hb : 0 < b := by linarith
  have hla : 0 ≤ Real.log a := Real.log_nonneg ha
  have hla1 : Real.log a ≤ 1 := by
    have := Real.log_lt_log (by linarith) hae
    rw [Real.log_exp] at this; linarith
  have hlog : 1 - a / b ≤ Real.log b - Real.log a := by
    have := Real.one_sub_inv_le_log_of_pos (x := b / a) (by positivity)
    rw [Real.log_div (by linarith) (by linarith), inv_div] at this
    exact this
  have ht : 0 ≤ 1 - a / b := by
    rw [sub_nonneg, div_le_one hb]; exact hab
  set d := b - a with hd
  have hd0 : 0 ≤ d := by linarith
  have hE := Real.quadratic_le_exp_of_nonneg hd0
  have hexp : Real.exp b = Real.exp a * Real.exp d := by
    rw [← Real.exp_add]; congr 1; ring
  set E := 1 + d + d ^ 2 / 2 with hEdef
  have hE1 : 1 ≤ E := by nlinarith
  have hlb : 0 ≤ Real.log b := by linarith
  -- core: 2 log a ≤ exp d * log b
  have core : 2 * Real.log a ≤ Real.exp d * Real.log b := by
    have s1 : E * Real.log b ≤ Real.exp d * Real.log b := mul_le_mul_of_nonneg_right hE hlb
    have s2 : E * (Real.log a + (1 - a / b)) ≤ E * Real.log b :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have s3 : 2 * Real.log a ≤ E * (Real.log a + (1 - a / b)) := by
      have : E * (Real.log a + (1 - a / b)) - 2 * Real.log a =
          (E - 2) * Real.log a + E * (1 - a / b) := by ring
      rcases le_or_gt 2 E with h2 | h2
      · nlinarith
      · have : (E - 2) * 1 ≤ (E - 2) * Real.log a :=
          mul_le_mul_of_nonpos_left hla1 (by linarith)
        have hc' : 2 ≤ E * (2 - a / b) := hc
        nlinarith
    linarith
  rw [hexp]
  have hea : 0 < Real.exp a := Real.exp_pos a
  nlinarith [mul_le_mul_of_nonneg_left core hea.le]

end OMA.P_mo_331228

open OMA.P_mo_331228 in
theorem OMA.solution : type_of% @OMA.S_mo_331228.main := by
  intro n hn
  rw [harmonic_eq]
  have he := Real.exp_one_gt_d9
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · -- n = 2m
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have e : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [e]
    unfold OMA.S_mo_331228.lagarias
    rw [lee_even]
    rcases (show k = 3 ∨ 4 ≤ k by omega) with rfl | hk
    · apply key_small
      · apply h_ge_one; norm_num
      · simp [h, Finset.sum_range_succ]; norm_num; linarith
      · simp [h, Finset.sum_range_succ]; norm_num
      · simp [h, Finset.sum_range_succ]; norm_num
    · apply key_large
      · apply h_ge_one; omega
      · have g := gap_odd k hk
        have : h (2 * k + 2) = h (2 * k + 1) + 1 / (2 * (k : ℝ) + 2) := by
          rw [h_succ]; push_cast; ring
        rw [this]
        have hk0 : (0 : ℝ) ≤ k := by positivity
        have : 1 / (2 * (k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 2) := by
          apply one_div_le_one_div_of_le <;> nlinarith
        linarith
  · -- n = 2m+1
    unfold OMA.S_mo_331228.lagarias
    rw [lee_odd]
    rcases (show m = 3 ∨ 4 ≤ m by omega) with rfl | hm
    · apply key_small
      · apply h_ge_one; norm_num
      · simp [h, Finset.sum_range_succ]; norm_num; linarith
      · simp [h, Finset.sum_range_succ]; norm_num
      · simp [h, Finset.sum_range_succ]; norm_num
    · apply key_large
      · apply h_ge_one; omega
      · have g := gap_odd m hm
        linarith
