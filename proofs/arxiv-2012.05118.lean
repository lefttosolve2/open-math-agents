import OMAStatements.S_arxiv_2012_05118

private lemma log_div_le_trapezoid {k : ℕ} (hk : 2 ≤ k) :
    Real.log ((k : ℝ) / ((k : ℝ) - 1)) ≤ (1 / ((k : ℝ) - 1) + 1 / (k : ℝ)) / 2 := by
  let g : ℝ → ℝ := fun u => 2 * u / (1 - u ^ 2) - Real.log ((1 + u) / (1 - u))
  have hg_mono : MonotoneOn g (Set.Ico (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ ?_
      · refine ContinuousOn.div (continuous_const.mul continuous_id).continuousOn
          (continuous_const.sub (continuous_pow 2)).continuousOn ?_
        intro u hu
        have : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
        linarith
      · refine ContinuousOn.log ?_ ?_
        · refine ContinuousOn.div (continuous_const.add continuous_id).continuousOn
            (continuous_const.sub continuous_id).continuousOn ?_
          intro u hu
          linarith [hu.2]
        · intro u hu
          have h1 : 0 < 1 + u := by linarith [hu.1]
          have h2 : 0 < 1 - u := by linarith [hu.2]
          exact ne_of_gt (div_pos h1 h2)
    · intro u hu
      rw [interior_Ico] at hu
      have h0 : 0 < u := hu.1
      have h1 : u < 1 := hu.2
      have hden1 : 1 - u ≠ 0 := by linarith
      have hden2 : 1 + u ≠ 0 := by linarith
      have hden3 : 1 - u ^ 2 ≠ 0 := by nlinarith
      have d1 : HasDerivAt (fun x : ℝ => 2 * x / (1 - x ^ 2))
          ((2 * (1 - u ^ 2) - (2 * u) * (-2 * u)) / (1 - u ^ 2) ^ 2) u := by
        refine HasDerivAt.div ?_ ?_ hden3
        · simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
        · have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
          simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub hpow
      have d_rat : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x))
          ((1 * (1 - u) - (1 + u) * (-1)) / (1 - u) ^ 2) u := by
        refine HasDerivAt.div ?_ ?_ hden1
        · simpa using (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)
        · simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
      have d2 : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x)))
          (((1 * (1 - u) - (1 + u) * (-1)) / (1 - u) ^ 2) / ((1 + u) / (1 - u))) u :=
        d_rat.log (ne_of_gt (div_pos (by linarith) (by linarith)))
      exact (d1.sub d2).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ico] at hu
      have h0 : 0 < u := hu.1
      have h1 : u < 1 := hu.2
      have hden1 : 1 - u ≠ 0 := by linarith
      have hden2 : 1 + u ≠ 0 := by linarith
      have hden3 : 1 - u ^ 2 ≠ 0 := by nlinarith
      have d1 : HasDerivAt (fun x : ℝ => 2 * x / (1 - x ^ 2))
          ((2 * (1 - u ^ 2) - (2 * u) * (-2 * u)) / (1 - u ^ 2) ^ 2) u := by
        refine HasDerivAt.div ?_ ?_ hden3
        · simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
        · have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
          simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub hpow
      have d_rat : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x))
          ((1 * (1 - u) - (1 + u) * (-1)) / (1 - u) ^ 2) u := by
        refine HasDerivAt.div ?_ ?_ hden1
        · simpa using (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)
        · simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
      have d2 : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x)))
          (((1 * (1 - u) - (1 + u) * (-1)) / (1 - u) ^ 2) / ((1 + u) / (1 - u))) u :=
        d_rat.log (ne_of_gt (div_pos (by linarith) (by linarith)))
      have hd : deriv g u =
          (2 * (1 - u ^ 2) - (2 * u) * (-2 * u)) / (1 - u ^ 2) ^ 2 -
            ((1 * (1 - u) - (1 + u) * (-1)) / (1 - u) ^ 2) / ((1 + u) / (1 - u)) :=
        (d1.sub d2).deriv
      rw [hd]
      have hid : (2 * (1 - u ^ 2) - (2 * u) * (-2 * u)) / (1 - u ^ 2) ^ 2 -
            ((1 * (1 - u) - (1 + u) * (-1)) / (1 - u) ^ 2) / ((1 + u) / (1 - u)) =
          4 * u ^ 2 / (1 - u ^ 2) ^ 2 := by
        field_simp
        ring
      rw [hid]
      positivity
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h2k1 : 0 < 2 * (k : ℝ) - 1 := by linarith
  let u : ℝ := 1 / (2 * (k : ℝ) - 1)
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u < 1 := by
    dsimp [u]
    rw [div_lt_one h2k1]
    linarith
  have hg0 : g 0 ≤ g u := hg_mono ⟨le_rfl, zero_lt_one⟩ ⟨hu0, hu1⟩ hu0
  have hg_val0 : g 0 = 0 := by simp [g]
  rw [hg_val0] at hg0
  have h1p : 1 + u = (2 * (k : ℝ)) / (2 * (k : ℝ) - 1) := by
    dsimp [u]
    have h1 : 2 * (k : ℝ) - 1 ≠ 0 := ne_of_gt h2k1
    field_simp
    ring
  have h1m : 1 - u = (2 * ((k : ℝ) - 1)) / (2 * (k : ℝ) - 1) := by
    dsimp [u]
    have h1 : 2 * (k : ℝ) - 1 ≠ 0 := ne_of_gt h2k1
    field_simp
    ring
  have hratio : (1 + u) / (1 - u) = (k : ℝ) / ((k : ℝ) - 1) := by
    rw [h1p, h1m]
    have h1 : 2 * (k : ℝ) - 1 ≠ 0 := ne_of_gt h2k1
    have h2 : (k : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have htrap : 2 * u / (1 - u ^ 2) = (1 / ((k : ℝ) - 1) + 1 / (k : ℝ)) / 2 := by
    have h1u2 : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
    rw [h1u2, h1p, h1m]
    dsimp [u]
    have h1 : 2 * (k : ℝ) - 1 ≠ 0 := ne_of_gt h2k1
    have h2 : (k : ℝ) - 1 ≠ 0 := by linarith
    have h3 : (k : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  dsimp [g] at hg0
  rw [hratio, htrap] at hg0
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_05118.main := by
  intro n hn
  constructor
  · intro hgt
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    simp [harmonic] at hgt
  · intro hn2
    have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hsum_trap : Real.log 2 ≤
        ∑ i ∈ Finset.range n, (1 / ((n : ℝ) + i) + 1 / ((n : ℝ) + i + 1)) / 2 := by
      have htel : ∑ i ∈ Finset.range n,
          Real.log (((n : ℝ) + i + 1) / ((n : ℝ) + i)) = Real.log 2 := by
        have hstep : ∀ m : ℕ, 1 ≤ m →
            ∑ i ∈ Finset.range m, Real.log (((n : ℝ) + i + 1) / ((n : ℝ) + i)) =
              Real.log (((n : ℝ) + m) / (n : ℝ)) := by
          intro m hm
          induction m with
          | zero => omega
          | succ m ih =>
            rcases Nat.eq_zero_or_pos m with rfl | hm_pos
            · simp
            · rw [Finset.sum_range_succ, ih hm_pos]
              have h1 : 0 < ((n : ℝ) + m) / (n : ℝ) := by positivity
              have h2 : 0 < ((n : ℝ) + m + 1) / ((n : ℝ) + m) := by positivity
              rw [← Real.log_mul (ne_of_gt h1) (ne_of_gt h2)]
              congr 1
              have hn0 : (n : ℝ) ≠ 0 := by linarith
              have hnm0 : (n : ℝ) + m ≠ 0 := by positivity
              push_cast
              field_simp
              ring
        rw [hstep n hn]
        congr 1
        have hn0 : (n : ℝ) ≠ 0 := by linarith
        field_simp
        ring
      rw [← htel]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi2 : 2 ≤ n + i + 1 := by omega
      have hle := log_div_le_trapezoid hi2
      have hcast : ((n + i + 1 : ℕ) : ℝ) - 1 = (n : ℝ) + i := by push_cast; ring
      rw [hcast] at hle
      push_cast at hle ⊢
      simpa [add_assoc] using hle
    have hharm : (harmonic (2 * n) : ℝ) - (harmonic n : ℝ) =
        ∑ i ∈ Finset.range n, 1 / ((n : ℝ) + i + 1) := by
      have hdiff : harmonic (2 * n) - harmonic n =
          ∑ i ∈ Finset.range n, (1 : ℚ) / ((n + i + 1 : ℕ) : ℚ) := by
        induction n with
        | zero => simp [harmonic]
        | succ m _ =>
          rw [show 2 * (m + 1) = (m + 1) + (m + 1) by omega]
          clear hn hn2 hn_real hsum_trap
          have hsub : ∀ a b : ℕ, harmonic (a + b) - harmonic a =
              ∑ i ∈ Finset.range b, (1 : ℚ) / ((a + i + 1 : ℕ) : ℚ) := by
            intro a b
            induction b with
            | zero => simp
            | succ b ihb =>
              rw [← Nat.add_assoc, harmonic_succ, Finset.sum_range_succ, ← ihb, one_div]
              ring
          exact hsub (m + 1) (m + 1)
      have := congrArg (fun q : ℚ => (q : ℝ)) hdiff
      push_cast at this
      simpa [add_assoc] using this
    have hharm_succ : (harmonic (2 * n) : ℝ) - (harmonic (n + 1) : ℝ) =
        ((harmonic (2 * n) : ℝ) - (harmonic n : ℝ)) - 1 / ((n : ℝ) + 1) := by
      have h1 : (harmonic (n + 1) : ℝ) = (harmonic n : ℝ) + 1 / ((n : ℝ) + 1) := by
        have := congrArg (fun q : ℚ => (q : ℝ)) (harmonic_succ n)
        push_cast at this
        rw [← one_div] at this
        exact this
      linarith
    have htrap_eq :
        ∑ i ∈ Finset.range n, (1 / ((n : ℝ) + i) + 1 / ((n : ℝ) + i + 1)) / 2 =
          ((harmonic (2 * n) : ℝ) - (harmonic n : ℝ)) + 1 / (4 * (n : ℝ)) := by
      rw [hharm]
      have hsplit : ∑ i ∈ Finset.range n, (1 / ((n : ℝ) + i) + 1 / ((n : ℝ) + i + 1)) / 2 =
          (∑ i ∈ Finset.range n, 1 / ((n : ℝ) + i)) / 2 +
            (∑ i ∈ Finset.range n, 1 / ((n : ℝ) + i + 1)) / 2 := by
        simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_div]
      have hshift : ∑ i ∈ Finset.range n, 1 / ((n : ℝ) + i) =
          (∑ i ∈ Finset.range n, 1 / ((n : ℝ) + i + 1)) + 1 / (n : ℝ) - 1 / (2 * (n : ℝ)) := by
        clear hsplit hsum_trap hharm hharm_succ hn hn2 hn_real
        induction n with
        | zero => simp
        | succ m _ =>
          have hgen : ∀ (a : ℕ) (ha : 0 < a) (b : ℕ),
              ∑ i ∈ Finset.range b, 1 / ((a : ℝ) + i) =
                (∑ i ∈ Finset.range b, 1 / ((a : ℝ) + i + 1)) + 1 / (a : ℝ) -
                  1 / ((a : ℝ) + b) := by
            intro a _ b
            induction b with
            | zero => simp
            | succ b ihb =>
              rw [Finset.sum_range_succ, Finset.sum_range_succ, ihb]
              push_cast
              ring
          have := hgen (m + 1) (Nat.succ_pos m) (m + 1)
          push_cast at this ⊢
          rw [this]
          congr 1
          ring
      rw [hsplit, hshift]
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    rw [htrap_eq] at hsum_trap
    have hlog2 : 11 / 16 < Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hdiff_gt : (n : ℝ) * (1 / (4 * (n : ℝ))) = 1 / 4 := by
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      field_simp
    have hmul_lo : Real.log 2 - 1 / (4 * (n : ℝ)) ≤
        (harmonic (2 * n) : ℝ) - (harmonic n : ℝ) := by linarith
    have h1 : ((n : ℝ) + 1) * (Real.log 2 - 1 / (4 * (n : ℝ))) - 1 ≤
        ((n : ℝ) + 1) * ((harmonic (2 * n) : ℝ) - (harmonic (n + 1) : ℝ)) := by
      rw [hharm_succ]
      have hmul_cancel : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) = 1 := by
        have hnp : (n : ℝ) + 1 ≠ 0 := by linarith
        field_simp
      nlinarith
    have hfrac : ((n : ℝ) + 1) / (4 * (n : ℝ)) ≤ 3 / 8 := by
      have hn0 : 0 < (n : ℝ) := by linarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h2 : ((n : ℝ) - 1) * Real.log 2 <
        ((n : ℝ) + 1) * (Real.log 2 - 1 / (4 * (n : ℝ))) - 1 := by
      have hinv : ((n : ℝ) + 1) * (1 / (4 * (n : ℝ))) = ((n : ℝ) + 1) / (4 * (n : ℝ)) := by ring
      linarith
    exact lt_of_lt_of_le h2 h1
