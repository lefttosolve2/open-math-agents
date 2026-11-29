import OMAReductions.R_Erdos950_erdos_950_parts_i_R1

-- Credit: @Oceanswave
/-! Pure-`ℚ` two-sided reciprocal prime-gap criterion bridging to `EReal` `liminf = 1`
(`Erdos950.erdos_950.parts.i.R1.H1`). -/

open Filter

private lemma f_eq_ratCast (n : ℕ) :
    Erdos950.f n = ((∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℚ) / (n - p : ℚ) : ℚ) : ℝ) := by
  unfold Erdos950.f
  push_cast
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Nat.prime_iff]

theorem OMA.solution : OMA.R_Erdos950_erdos_950_parts_i_R1.H1 := by
  rintro ⟨hlow, hup⟩
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
    cases y with
    | bot => exact absurd hy (not_lt_of_ge bot_le)
    | top => exact le_top
    | coe r =>
      have h1r : (1 : ℝ) < r := by exact_mod_cast hy
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / (r - 1))
      have hm1 : 1 ≤ m := by
        have h1 : (0 : ℝ) < 1 / (r - 1) := by
          have : 0 < r - 1 := by linarith
          positivity
        have h2' : (0 : ℝ) < (m : ℝ) := h1.trans hm
        have : 0 < m := by exact_mod_cast h2'
        omega
      have hfreq : ∃ᶠ n : ℕ in atTop, (Erdos950.f n : EReal) ≤ (r : EReal) := by
        rw [frequently_atTop]
        intro N
        obtain ⟨n, hn, hq⟩ := hup m hm1 N
        refine ⟨n, hn, ?_⟩
        have hfr : Erdos950.f n ≤ 1 + 1 / (m : ℝ) := by
          rw [f_eq_ratCast]
          have hcast : ((∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℚ) / (n - p : ℚ) : ℚ) : ℝ) ≤
              ((1 + 1 / (m : ℚ) : ℚ) : ℝ) := by exact_mod_cast hq
          simpa using hcast
        have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hlt_r : 1 + 1 / (m : ℝ) < r := by
          have h1 := (div_lt_iff₀ (show (0 : ℝ) < r - 1 by linarith)).mp hm
          have h2' : 1 / (m : ℝ) < r - 1 := (div_lt_iff₀ hm_r).mpr (by linarith)
          linarith
        exact_mod_cast (le_of_lt (lt_of_le_of_lt hfr hlt_r))
      exact Filter.liminf_le_of_frequently_le hfreq
  · refine le_of_forall_lt_imp_le_of_dense fun y hy => ?_
    cases y with
    | top => exact absurd hy (not_lt_of_ge le_top)
    | bot => exact bot_le
    | coe r =>
      have hr1 : r < (1 : ℝ) := by exact_mod_cast hy
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - r))
      have hm1 : 1 ≤ m := by
        have h1 : (0 : ℝ) < 1 / (1 - r) := by
          have : 0 < 1 - r := by linarith
          positivity
        have h2' : (0 : ℝ) < (m : ℝ) := h1.trans hm
        have : 0 < m := by exact_mod_cast h2'
        omega
      obtain ⟨N, hN⟩ := hlow m hm1
      have hev : ∀ᶠ n : ℕ in atTop, (r : EReal) ≤ (Erdos950.f n : EReal) := by
        rw [eventually_atTop]
        refine ⟨N, fun n hn => ?_⟩
        have hfr : 1 - 1 / (m : ℝ) ≤ Erdos950.f n := by
          rw [f_eq_ratCast]
          have hcast : ((1 - 1 / (m : ℚ) : ℚ) : ℝ) ≤
              ((∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℚ) / (n - p : ℚ) : ℚ) : ℝ) := by
            exact_mod_cast hN n hn
          simpa using hcast
        have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hr_lt : r < 1 - 1 / (m : ℝ) := by
          have h1 := (div_lt_iff₀ (show (0 : ℝ) < 1 - r by linarith)).mp hm
          have h2' : 1 / (m : ℝ) < 1 - r := (div_lt_iff₀ hm_r).mpr (by linarith)
          linarith
        exact_mod_cast (le_of_lt (lt_of_lt_of_le hr_lt hfr))
      exact Filter.le_liminf_of_le (by isBoundedDefault) hev
