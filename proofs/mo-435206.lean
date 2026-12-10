import OMAStatements.S_mo_435206

open OMA.S_mo_435206
open Filter

theorem OMA.solution : type_of% @OMA.S_mo_435206.main := by
  intro h
  obtain ⟨F, hF⟩ := h
  let w : ℕ → Bool := fun _ => false
  have hp : Params 0 1 0 := by norm_num [Params]
  have hw : Allowed 0 w := by simp [Allowed, w]
  have ht := hF 0 1 0 hp w hw
  have ha (n : ℕ) : a 1 0 w n = (n : ℝ) + 1 := by
    induction n with
    | zero => simp [a]
    | succ n ih =>
      simp only [a, ih, sub_self, zero_mul, one_mul, zero_add, ite_self,
        Nat.cast_succ]
  have hs (n : ℕ) :
      2 * (∑ i ∈ Finset.range n, a 1 0 w i) = (n : ℝ) * ((n : ℝ) + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ha, Nat.cast_succ]
      linarith [ih]
  have hav (n : ℕ) (hn : 0 < n) :
      average 1 0 w n = ((n : ℝ) + 1) / 2 := by
    unfold average
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    apply (div_eq_iff hn').2
    linarith [hs n]
  have hd : Tendsto (average 1 0 w) atTop atTop := by
    refine tendsto_atTop.2 (fun x => ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * x)
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (1 : ℕ)] with n hn hn1
    rw [hav n (by omega)]
    have hc : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact not_tendsto_atTop_of_tendsto_nhds ht hd
