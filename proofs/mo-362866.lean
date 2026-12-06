import OMAStatements.S_mo_362866

open OMA.S_mo_362866 Filter

private lemma one_le_moment (q : ℝ) {n : ℕ} (hn : 0 < n) : 1 ≤ moment q n := by
  unfold moment
  simpa using (Finset.single_le_sum
    (s := Finset.Ico 0 n) (f := fun j => ((j + 1 : ℕ) : ℝ) ^ q)
    (fun j _ => Real.rpow_nonneg (by positivity) q)
    (show 0 ∈ Finset.Ico 0 n by simp [hn]))

private lemma moment_upper {q : ℝ} (hq₁ : -1 < q) (hq₂ : q < 0) {n : ℕ} (hn : 0 < n) :
    moment q n ≤ (n : ℝ) ^ (q + 1) / (q + 1) := by
  unfold moment
  rw [Finset.sum_eq_sum_Ico_succ_bot hn]
  have hanti : AntitoneOn (fun x : ℝ => x ^ q) (Set.Icc ((1 : ℕ) : ℝ) (n : ℝ)) := by
    intro x hx y _ hxy
    have hx₁ : 1 ≤ x := by simpa using hx.1
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx₁) hxy hq₂.le
  have hsum := AntitoneOn.sum_le_integral_Ico (a := 1) (b := n) hn hanti
  rw [integral_rpow (Or.inl hq₁)] at hsum
  norm_num at hsum ⊢
  have hq : 0 < q + 1 := by linarith
  have he : (n : ℝ) ^ (q + 1) / (q + 1) =
      ((n : ℝ) ^ (q + 1) - 1) / (q + 1) + 1 / (q + 1) := by ring
  rw [he]
  have := (le_div_iff₀ hq).mpr (show 1 * (q + 1) ≤ 1 by linarith)
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_362866.main := by
  intro q hq₁ hq₂
  have hq : 0 < q + 1 := by linarith
  have hneg : 0 < -q := by linarith
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (-q)) atTop atTop :=
    (tendsto_rpow_atTop hneg).comp tendsto_natCast_atTop_atTop
  have hexp := (tendsto_exp_mul_div_rpow_atTop (2 / (-q)) (q + 1) hq).comp hpow
  have hdiv : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) < Real.exp ((q + 1) * (n : ℝ) ^ (-q)) / ((n : ℝ) ^ (-q)) ^ (2 / (-q)) :=
    hexp.eventually (eventually_gt_atTop (2 : ℝ))
  have hevent : ∀ᶠ n : ℕ in atTop, Real.exp 1 / (q + 1) ≤ (n : ℝ) ^ (-q) :=
    hpow.eventually (eventually_ge_atTop _)
  have hlarge := hdiv.and hevent
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlarge
  refine ⟨max 2 N, by omega, fun n hn => ?_⟩
  have hn₂ : 2 ≤ n := (le_max_left _ _).trans hn
  have hn₀ : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn₀
  obtain ⟨hgrowth, hlog⟩ := hN n ((le_max_right _ _).trans hn)
  have hd : ((n : ℝ) ^ (-q)) ^ (2 / (-q)) = (n : ℝ) ^ (2 : ℕ) := by
    rw [← Real.rpow_mul hnR.le, mul_div_cancel₀ _ hneg.ne', Real.rpow_two]
  rw [hd] at hgrowth
  have hpowgrowth := (lt_div_iff₀ (by positivity : 0 < (n : ℝ) ^ (2 : ℕ))).mp hgrowth
  have hden := one_le_moment (q - 1) hn₀
  have hnum : 0 < moment q n := zero_lt_one.trans_le (one_le_moment q hn₀)
  have hbound : (q + 1) * (n : ℝ) ^ (-q) ≤ n / lehmer q n := by
    rw [lehmer, div_div_eq_mul_div, le_div_iff₀ hnum]
    calc
      (q + 1) * (n : ℝ) ^ (-q) * moment q n
          ≤ (q + 1) * (n : ℝ) ^ (-q) * ((n : ℝ) ^ (q + 1) / (q + 1)) :=
        mul_le_mul_of_nonneg_left (moment_upper hq₁ hq₂ hn₀) (by positivity)
      _ = (n : ℝ) ^ (-q) * (n : ℝ) ^ (q + 1) := by field_simp
      _ = n := by rw [← Real.rpow_add hnR, show -q + (q + 1) = 1 by ring, Real.rpow_one]
      _ ≤ n * moment (q - 1) n := le_mul_of_one_le_right hnR.le hden
  have hlog₁ : Real.exp 1 ≤ n / lehmer q n := by
    have temp := (div_le_iff₀ hq).mp hlog
    rw [mul_comm] at temp
    exact temp.trans hbound
  have hlog₂ : 1 ≤ Real.log (n / lehmer q n) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hlog₁
  have hσ : (∑ d ∈ n.divisors, (d : ℝ)) ≤ 2 * (n : ℝ) ^ 2 := by
    have hsub : n.divisors ⊆ Finset.range (n + 1) := by
      intro d hdvd
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hn₀
        (Nat.mem_divisors.mp hdvd).1))
    calc
      _ ≤ ∑ d ∈ n.divisors, (n : ℝ) := by
        apply Finset.sum_le_sum
        intro d hdvd
        exact_mod_cast Nat.le_of_dvd hn₀ (Nat.mem_divisors.mp hdvd).1
      _ ≤ ∑ d ∈ Finset.range (n + 1), (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ ≤ _ := by
        simp
        have htwo : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
        have hmul := mul_le_mul_of_nonneg_right
          (show (n : ℝ) + 1 ≤ 2 * n by linarith) hnR.le
        nlinarith
  exact hσ.trans_lt (hpowgrowth.trans_le ((Real.exp_le_exp.mpr hbound).trans
    (le_mul_of_one_le_right (Real.exp_pos _).le hlog₂)))
