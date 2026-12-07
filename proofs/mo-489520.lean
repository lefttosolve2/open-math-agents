import OMAStatements.S_mo_489520

open OMA.S_mo_489520

namespace OMA.P_mo_489520

def A (i : Bool) : ℂ := if i then 2 else -2

noncomputable def G (i : Bool) (w : ℂ) : ℂ := if ‖w‖ < 1 then w * A i else 0

lemma normA (i : Bool) : ‖A i‖ = 2 := by
  cases i <;> simp [A]

lemma G_zero (i : Bool) : G i 0 = 0 := by
  simp [G]

lemma inv (s : ℕ → Bool) (z : ℂ) (n : ℕ) :
    orbit G s z n = 0 ∨ ‖orbit G s z n‖ = 2 ^ n * ‖z‖ := by
  induction n with
  | zero => right; simp [orbit]
  | succ n ih =>
    rcases ih with h | h
    · left; simp [orbit, h, G_zero]
    · by_cases hl : ‖orbit G s z n‖ < 1
      · right
        show ‖G (s n) (orbit G s z n)‖ = _
        rw [G, if_pos hl, norm_mul, normA, h, pow_succ]
        ring
      · left
        simp [orbit, G, hl]

end OMA.P_mo_489520

open OMA.P_mo_489520 in
theorem OMA.solution : type_of% @OMA.S_mo_489520.main := by
  refine ⟨?_, ?_⟩
  · intro F s z d hd n
    induction n with
    | zero =>
      simpa [orbit] using hasDerivAt_id' z
    | succ n ih =>
      have h := (hd n).comp z ih
      rw [Finset.prod_range_succ, mul_comm]
      exact h
  · refine ⟨G, A, ?_, ?_, ?_⟩
    · intro h
      have := congrFun h (1 / 2)
      have hn : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
      simp only [G, hn, if_true, A] at this
      norm_num at this
    · intro i
      refine ⟨?_, G_zero i, ?_, normA i⟩
      · unfold G
        exact Measurable.ite (measurableSet_lt measurable_norm measurable_const)
          (measurable_id.mul measurable_const) measurable_const
      · have h0 : HasDerivAt (fun w : ℂ => w * A i) (A i) 0 := hasDerivAt_mul_const (A i)
        apply h0.congr_of_eventuallyEq
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with w hw
        rw [mem_ball_zero_iff] at hw
        simp [G, hw]
    · intro z s
      obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 ≤ 2 ^ N * ‖z‖ ∨ z = 0 := by
        by_cases hz : z = 0
        · exact ⟨0, Or.inr hz⟩
        · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
          obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (1 / ‖z‖) (by norm_num : (1 : ℝ) < 2)
          refine ⟨N, Or.inl ?_⟩
          rw [div_lt_iff₀ hpos] at hN
          linarith
      refine ⟨N + 1, fun n hn => ?_⟩
      induction n, hn using Nat.le_induction with
      | base =>
        rcases inv s z N with h | h
        · simp [orbit, h, G_zero]
        · rcases hN with hN | hN
          · have : ¬ ‖orbit G s z N‖ < 1 := by rw [h]; linarith
            simp [orbit, G, this]
          · subst hN
            have h0 : orbit G s 0 N = 0 := by simpa using h
            simp [orbit, h0, G_zero]
      | succ n _ ih =>
        simp [orbit, ih, G_zero]
