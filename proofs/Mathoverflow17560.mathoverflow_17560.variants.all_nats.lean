import FormalConjectures.Mathoverflow.«17560»

/-! Every sufficiently large natural input already suffices: if `n ^ x` is an integer for all `n`
above a fixed threshold, then `x` is a natural number. The proof adapts the forward-difference and
mean-value argument from open PR #121914, with the integrality hypothesis restricted to a tail. -/
open Real Finset Filter

theorem integer_powers_on_a_tail {x : ℝ}
    (hx : ∃ N : ℕ, ∀ n ≥ N, ∃ z : ℤ, (n : ℝ) ^ x = z) : ∃ m : ℕ, x = m := by
  obtain ⟨N, hN⟩ := hx
  by_contra! h
  let ⟨m, l⟩ := exists_nat_gt x
  let P k := ∏ i ∈ range k, (x - i)
  let R : Subring ℝ := ⊥
  let ⟨a0, A0⟩ := eventually_atTop.1
    (((tendsto_rpow_neg_atTop (sub_pos.2 l)).const_mul (P m)).abs.eventually_lt_const
      (u := 1) (by simp) |>.and (eventually_gt_atTop 0))
  let a : ℝ := max a0 N
  have A : ∀ s ≥ a, |P m * s ^ (-(m - x))| < 1 ∧ 0 < s := by
    intro s hs
    exact A0 s ((le_max_left a0 (N : ℝ)).trans hs)
  let rec L : ∀ k (F : ℕ → ℝ → ℝ),
      (∀ j, ∀ s ≥ a, HasDerivAt (F j) (F (j + 1) s) s) →
      (∀ n : ℕ, a ≤ (n : ℝ) → F 0 n ∈ R) → ∃ t ≥ a, F k t ∈ R
    | 0, F, _, i =>
      let ⟨n, w⟩ := exists_nat_ge a
      ⟨n, w, i n w⟩
    | k + 1, F, d, i =>
      let ⟨t, w, z⟩ := L k (fun j s => F j (s + 1) - F j s)
        (fun j s hs => ((d j (s + 1) (by linarith)).comp_add_const ..).sub (d j s hs))
        (fun n hn => by
          have hn' : a ≤ ((n + 1 : ℕ) : ℝ) := le_trans hn (by exact_mod_cast Nat.le_succ n)
          simpa only [Nat.cast_add, Nat.cast_one] using sub_mem (i (n + 1) hn') (i n hn))
      let ⟨c, u, e⟩ := exists_hasDerivAt_eq_slope _ _ (lt_add_one t)
        (HasDerivAt.continuousOn fun s u => d k s (w.trans u.1))
        fun s u => d k s (w.trans u.1.le)
      ⟨c, w.trans u.1.le, by simp_all⟩
  let ⟨t, u, z, e⟩ := L m (fun k s => P k * s ^ (-(k - x)))
    (fun k s w => ((hasDerivAt_rpow_const (.inl (A s w).2.ne')).const_mul _).congr_deriv
      (by simp [P, prod_range_succ, sub_sub]; ring))
    (fun n hn => by
      have hnN : N ≤ n := by exact_mod_cast (le_trans (le_max_right a0 (N : ℝ)) hn)
      obtain ⟨z, hz⟩ := hN n hnN
      simp_all [P])
  have b := A t u
  rw_mod_cast [← e, eq_intCast, Int.abs_lt_one_iff] at b
  simp_all [P, prod_eq_zero_iff, sub_eq_zero, rpow_def_of_pos]

theorem OMA.solution : type_of% @Mathoverflow17560.mathoverflow_17560.variants.all_nats := by
  intro x hx
  apply integer_powers_on_a_tail
  refine ⟨0, ?_⟩
  intro n _
  obtain ⟨z, hz⟩ := hx n
  exact ⟨z, by exact_mod_cast hz⟩
