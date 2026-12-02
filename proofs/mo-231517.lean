import OMAStatements.S_mo_231517

namespace OMA

open MeasureTheory Filter
open scoped Topology

private def expSeq (r : ℕ) : ℕ := 100 ^ r

private lemma expSeq_pos (r : ℕ) : 0 < expSeq r := by
  dsimp [expSeq]
  positivity

private lemma expSeq_succ (r : ℕ) : expSeq (r + 1) = 100 * expSeq r := by
  simp [expSeq, pow_succ']

private lemma expSeq_mono : StrictMono expSeq := by
  intro a b hab
  exact Nat.pow_lt_pow_right (by norm_num) hab

private noncomputable def counterAlpha : ℝ :=
  ∑' r : ℕ, (2 : ℝ) ^ (-(expSeq r : ℤ))

private lemma summable_counterAlpha : Summable (fun r : ℕ => (2 : ℝ) ^ (-(expSeq r : ℤ))) := by
  refine Summable.of_nonneg_of_le (fun r => by positivity) (fun r => ?_)
    (summable_geometric_two)
  rw [show (1 / 2 : ℝ) ^ r = (2 : ℝ) ^ (-(r : ℤ)) by simp [zpow_neg, one_div]]
  refine zpow_le_zpow_right₀ (by norm_num) ?_
  simp only [neg_le_neg_iff, Int.ofNat_le, expSeq]
  have h1 : ∀ n : ℕ, n ≤ 100 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ k hk =>
      calc k + 1 ≤ 100 ^ k + 1 := by omega
        _ ≤ 100 ^ k * 100 := by
          have : 1 ≤ 100 ^ k := Nat.one_le_pow _ _ (by norm_num)
          omega
        _ = 100 ^ (k + 1) := by ring
  exact h1 r

private lemma tail_bound (R : ℕ) :
    0 < ∑' r : ℕ, (2 : ℝ) ^ (-(expSeq (R + 1 + r) : ℤ)) ∧
      ∑' r : ℕ, (2 : ℝ) ^ (-(expSeq (R + 1 + r) : ℤ)) ≤
        2 * (2 : ℝ) ^ (-(expSeq (R + 1) : ℤ)) := by
  have hs : Summable (fun r : ℕ => (2 : ℝ) ^ (-(expSeq (R + 1 + r) : ℤ))) := by
    have hs0 := summable_counterAlpha
    rw [← summable_nat_add_iff (R + 1)] at hs0
    simpa [Nat.add_comm] using hs0
  constructor
  · refine Summable.tsum_pos hs (fun r => by positivity) 0 (by positivity)
  · have hg : Summable (fun r : ℕ => (2 : ℝ) ^ (-(expSeq (R + 1) : ℤ)) * (1 / 2 : ℝ) ^ r) :=
      summable_geometric_two.mul_left _
    have hle : ∀ r : ℕ,
        (2 : ℝ) ^ (-(expSeq (R + 1 + r) : ℤ)) ≤
          (2 : ℝ) ^ (-(expSeq (R + 1) : ℤ)) * (1 / 2 : ℝ) ^ r := by
      intro r
      rw [show (1 / 2 : ℝ) ^ r = (2 : ℝ) ^ (-(r : ℤ)) by simp [zpow_neg, one_div],
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      refine zpow_le_zpow_right₀ (by norm_num) ?_
      simp only [← neg_add, neg_le_neg_iff]
      norm_cast
      induction r with
      | zero => simp
      | succ k hk =>
        have hlt : expSeq (R + 1 + k) < expSeq (R + 1 + (k + 1)) :=
          expSeq_mono (by omega)
        omega
    calc ∑' r : ℕ, (2 : ℝ) ^ (-(expSeq (R + 1 + r) : ℤ))
        ≤ ∑' r : ℕ, (2 : ℝ) ^ (-(expSeq (R + 1) : ℤ)) * (1 / 2 : ℝ) ^ r :=
          Summable.tsum_le_tsum hle hs hg
      _ = (2 : ℝ) ^ (-(expSeq (R + 1) : ℤ)) * ∑' r : ℕ, (1 / 2 : ℝ) ^ r := tsum_mul_left
      _ = 2 * (2 : ℝ) ^ (-(expSeq (R + 1) : ℤ)) := by
          rw [tsum_geometric_two]
          ring

private lemma irrational_counterAlpha : Irrational counterAlpha := by
  rw [irrational_iff_ne_rational]
  intro p0 q0 hq0 hpq0
  set q : ℕ := q0.natAbs
  set p : ℤ := if 0 < q0 then p0 else -p0
  have hq : q ≠ 0 := Int.natAbs_ne_zero.mpr hq0
  have hpq : counterAlpha = (p : ℝ) / (q : ℝ) := by
    rw [hpq0]
    by_cases hpos : 0 < q0
    · have hq_eq : (q : ℝ) = (q0 : ℝ) := by
        dsimp [q]
        rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg hpos.le]
      simp [p, hpos, hq_eq]
    · have hneg : q0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hq0
      have hq_eq : (q : ℝ) = -(q0 : ℝ) := by
        dsimp [q]
        rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hneg.le, Int.cast_neg]
      simp [p, hpos, hq_eq, neg_div_neg_eq]
  have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
  have h_le_exp : ∀ n : ℕ, n ≤ expSeq n := by
    intro n
    dsimp [expSeq]
    induction n with
    | zero => norm_num
    | succ k hk =>
      have hk1 : 1 ≤ 100 ^ k := Nat.one_le_pow _ _ (by norm_num)
      calc k + 1 ≤ 100 ^ k + 1 := Nat.succ_le_succ hk
        _ ≤ 100 ^ k * 100 := by omega
        _ = 100 ^ (k + 1) := by ring
  obtain ⟨R, hR⟩ : ∃ R : ℕ, 2 * (q : ℝ) < (2 : ℝ) ^ (99 * expSeq R) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * (q : ℝ))
    refine ⟨m, ?_⟩
    have hm1 : (2 * q : ℝ) < (m : ℝ) := hm
    have hm2 : (m : ℝ) ≤ (2 : ℝ) ^ (99 * expSeq m) := by
      have h1 : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
      have h2 : m ≤ 99 * expSeq m := by
        have := h_le_exp m
        omega
      calc (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast h1
        _ ≤ (2 : ℝ) ^ (99 * expSeq m) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) h2
    linarith
  have hsplit : counterAlpha =
      (∑ r ∈ Finset.range (R + 1), (2 : ℝ) ^ (-(expSeq r : ℤ))) +
        ∑' r : ℕ, (2 : ℝ) ^ (-(expSeq (R + 1 + r) : ℤ)) := by
    rw [counterAlpha, ← Summable.sum_add_tsum_nat_add (R + 1) summable_counterAlpha]
    refine congrArg₂ (· + ·) rfl (tsum_congr fun r => ?_)
    simp [Nat.add_comm]
  set scale : ℝ := (q : ℝ) * (2 : ℝ) ^ (expSeq R)
  have hscale_pos : 0 < scale := by positivity
  have hL : scale * counterAlpha = (p : ℝ) * (2 : ℝ) ^ (expSeq R) := by
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    rw [hpq]
    dsimp [scale]
    field_simp
  have hM : ∃ M : ℤ,
      scale * (∑ r ∈ Finset.range (R + 1), (2 : ℝ) ^ (-(expSeq r : ℤ))) = M := by
    refine ⟨(q : ℤ) * ∑ r ∈ Finset.range (R + 1), (2 : ℤ) ^ (expSeq R - expSeq r), ?_⟩
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    have hle : expSeq r ≤ expSeq R := (expSeq_mono.monotone (by omega))
    dsimp [scale]
    rw [← zpow_natCast (2 : ℝ) (expSeq R), ← zpow_natCast (2 : ℝ) (expSeq R - expSeq r)]
    rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 2
    omega
  obtain ⟨M, hM⟩ := hM
  have htail := tail_bound R
  set err : ℝ := scale * ∑' r : ℕ, (2 : ℝ) ^ (-(expSeq (R + 1 + r) : ℤ))
  have herr_pos : 0 < err := mul_pos hscale_pos htail.1
  have herr_lt : err < 1 := by
    have h1 : err ≤ scale * (2 * (2 : ℝ) ^ (-(expSeq (R + 1) : ℤ))) :=
      mul_le_mul_of_nonneg_left htail.2 hscale_pos.le
    have h2 : scale * (2 * (2 : ℝ) ^ (-(expSeq (R + 1) : ℤ))) =
        (2 * (q : ℝ)) / (2 : ℝ) ^ (99 * expSeq R) := by
      dsimp [scale]
      rw [expSeq_succ R]
      rw [← zpow_natCast (2 : ℝ) (expSeq R), ← zpow_natCast (2 : ℝ) (99 * expSeq R)]
      rw [div_eq_mul_inv, ← zpow_neg]
      have hexp : (expSeq R : ℤ) + -(100 * expSeq R : ℤ) = -(99 * expSeq R : ℤ) := by omega
      calc (q : ℝ) * (2 : ℝ) ^ (expSeq R : ℤ) * (2 * (2 : ℝ) ^ (-(100 * expSeq R : ℤ)))
          = 2 * (q : ℝ) * ((2 : ℝ) ^ (expSeq R : ℤ) * (2 : ℝ) ^ (-(100 * expSeq R : ℤ))) := by ring
        _ = 2 * (q : ℝ) * (2 : ℝ) ^ ((expSeq R : ℤ) + -(100 * expSeq R : ℤ)) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        _ = 2 * (q : ℝ) * (2 : ℝ) ^ (-(99 * expSeq R : ℤ)) := by rw [hexp]
    have h3 : (2 * (q : ℝ)) / (2 : ℝ) ^ (99 * expSeq R) < 1 := by
      rw [div_lt_one (by positivity)]
      exact hR
    linarith
  have herr_int : err = ((p * (2 ^ (expSeq R) : ℕ) - M : ℤ) : ℝ) := by
    push_cast
    rw [← hL, ← hM, hsplit, mul_add]
    ring
  rw [herr_int] at herr_pos herr_lt
  norm_cast at herr_pos herr_lt
  omega

private noncomputable def counterF (x : ℝ) : ℝ := Real.cos (2 * Real.pi * x)

private lemma counterF_onePeriodic : S_mo_231517.OnePeriodic counterF := by
  intro x
  dsimp [counterF]
  rw [mul_add, mul_one, Real.cos_add_two_pi]

private lemma counterF_integrableOn : IntegrableOn counterF (Set.Ico (0 : ℝ) 1) := by
  have hc : Continuous counterF := by
    unfold counterF
    continuity
  exact hc.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

private lemma counterF_integral_zero :
    ∫ y in Set.Ico (0 : ℝ) 1, counterF y ∂volume = 0 := by
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y => Real.sin (2 * Real.pi * y) / (2 * Real.pi)) (counterF x) x := by
    intro x _
    have hd : HasDerivAt (fun y => 2 * Real.pi * y) (2 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
    have hdc : HasDerivAt (fun y => Real.sin (2 * Real.pi * y))
        (Real.cos (2 * Real.pi * x) * (2 * Real.pi)) x :=
      (Real.hasDerivAt_sin (2 * Real.pi * x)).comp x hd
    have hdiv := hdc.div_const (2 * Real.pi)
    have hval : Real.cos (2 * Real.pi * x) * (2 * Real.pi) / (2 * Real.pi) = counterF x := by
      unfold counterF
      rw [mul_div_cancel_right₀ _ (by positivity)]
    rwa [hval] at hdiv
  have hcont : Continuous counterF := by unfold counterF; continuity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp [Real.sin_two_pi]

private lemma cos_sq_integral_half (c : ℝ) :
    ∫ x in Set.Ico (0 : ℝ) 1, (counterF (x + c)) ^ 2 ∂volume = 1 / 2 := by
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y => y / 2 + Real.sin (4 * Real.pi * (y + c)) / (8 * Real.pi))
        ((counterF (x + c)) ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun y => y / 2) (1 / 2 : ℝ) x := by
      simpa using (hasDerivAt_id x).div_const (2 : ℝ)
    have harg : HasDerivAt (fun y => 4 * Real.pi * (y + c)) (4 * Real.pi) x := by
      have ha : HasDerivAt (fun y => y + c) 1 x := (hasDerivAt_id x).add_const c
      simpa using ha.const_mul (4 * Real.pi)
    have h2 : HasDerivAt (fun y => Real.sin (4 * Real.pi * (y + c)) / (8 * Real.pi))
        (Real.cos (4 * Real.pi * (x + c)) * (4 * Real.pi) / (8 * Real.pi)) x :=
      ((Real.hasDerivAt_sin (4 * Real.pi * (x + c))).comp x harg).div_const (8 * Real.pi)
    have hadd := h1.add h2
    have hval : 1 / 2 + Real.cos (4 * Real.pi * (x + c)) * (4 * Real.pi) / (8 * Real.pi) =
        (counterF (x + c)) ^ 2 := by
      unfold counterF
      have hcos : Real.cos (4 * Real.pi * (x + c)) = 2 * (Real.cos (2 * Real.pi * (x + c))) ^ 2 - 1 := by
        rw [show 4 * Real.pi * (x + c) = 2 * (2 * Real.pi * (x + c)) by ring, Real.cos_two_mul]
      rw [hcos]
      field_simp [Real.pi_ne_zero]
      ring
    rwa [hval] at hadd
  have hcont : Continuous (fun x => (counterF (x + c)) ^ 2) := by unfold counterF; continuity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hsin : Real.sin (4 * Real.pi * (1 + c)) = Real.sin (4 * Real.pi * (0 + c)) := by
    rw [show 4 * Real.pi * (1 + c) = (4 * Real.pi * (0 + c) + 2 * Real.pi) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_two_pi]
  rw [hsin]
  ring

private lemma coinLaw_ne_zero : S_mo_231517.coinLaw ≠ 0 := by
  have : IsProbabilityMeasure S_mo_231517.coinLaw := by
    dsimp [S_mo_231517.coinLaw]
    infer_instance
  exact IsProbabilityMeasure.ne_zero _

private lemma sum_range_two_pow (n : ℕ) : ∑ k ∈ Finset.range n, 2 ^ k + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ m hm =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma bitPrefix_split (ε : ℕ → Bool) (a i : ℕ) (ha : a ≤ i) :
    S_mo_231517.bitPrefix ε i =
      S_mo_231517.bitPrefix ε a + ∑ k ∈ Finset.Ico a i, if ε k then 2 ^ k else 0 := by
  dsimp [S_mo_231517.bitPrefix]
  rw [← Finset.sum_range_add_sum_Ico _ ha]

private lemma approx_close (ε : ℕ → Bool) (R : ℕ) (x : ℝ) :
    |S_mo_231517.weightedAverage counterAlpha counterF ε x (20 * expSeq R) -
      counterF (x + (S_mo_231517.bitPrefix ε (expSeq R) : ℝ) * counterAlpha)| ≤ 1 / 8 := by
  set A := expSeq R
  set N := 20 * A
  have hA_pos : 0 < A := expSeq_pos R
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  set c := (S_mo_231517.bitPrefix ε A : ℝ) * counterAlpha
  dsimp [S_mo_231517.weightedAverage]
  have hsum_c : (∑ _i ∈ Finset.range N, counterF (x + c)) / (N : ℝ) = counterF (x + c) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hN_pos.ne']
  rw [← hsum_c, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hN_pos]
  rw [div_le_iff₀ hN_pos]
  have hsplit : Finset.sum (Finset.range N) (fun i => counterF (x + (S_mo_231517.bitPrefix ε i : ℝ) * counterAlpha) - counterF (x + c)) =
      Finset.sum (Finset.range A) (fun i => counterF (x + (S_mo_231517.bitPrefix ε i : ℝ) * counterAlpha) - counterF (x + c)) +
      Finset.sum (Finset.Ico A N) (fun i => counterF (x + (S_mo_231517.bitPrefix ε i : ℝ) * counterAlpha) - counterF (x + c)) := by
    rw [Finset.sum_range_add_sum_Ico _ (by omega : A ≤ N)]
  calc |Finset.sum (Finset.range N) (fun i => counterF (x + (S_mo_231517.bitPrefix ε i : ℝ) * counterAlpha) - counterF (x + c))|
      = |Finset.sum (Finset.range A) (fun i => counterF (x + (S_mo_231517.bitPrefix ε i : ℝ) * counterAlpha) - counterF (x + c)) +
         Finset.sum (Finset.Ico A N) (fun i => counterF (x + (S_mo_231517.bitPrefix ε i : ℝ) * counterAlpha) - counterF (x + c))| := by
        rw [hsplit]
    _ ≤ |Finset.sum (Finset.range A) (fun i => counterF (x + (S_mo_231517.bitPrefix ε i : ℝ) * counterAlpha) - counterF (x + c))| +
        |Finset.sum (Finset.Ico A N) (fun i => counterF (x + (S_mo_231517.bitPrefix ε i : ℝ) * counterAlpha) - counterF (x + c))| :=
        abs_add_le _ _
    _ ≤ Finset.sum (Finset.range A) (fun i => |counterF (x + (S_mo_231517.bitPrefix ε i : ℝ) * counterAlpha) - counterF (x + c)|) +
        Finset.sum (Finset.Ico A N) (fun i => |counterF (x + (S_mo_231517.bitPrefix ε i : ℝ) * counterAlpha) - counterF (x + c)|) :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ Finset.sum (Finset.range A) (fun _ => (2 : ℝ)) +
        Finset.sum (Finset.Ico A N) (fun _ => (1 / 100 : ℝ)) := by
        refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_sum fun i hi => ?_)
        · calc |counterF _ - counterF _| ≤ |counterF _| + |counterF _| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
            _ = 2 := by norm_num
        · rw [Finset.mem_Ico] at hi
          rw [bitPrefix_split ε A i hi.1]
          set tailNat := ∑ k ∈ Finset.Ico A i, if ε k then 2 ^ k else 0
          have htailNat_lt : tailNat < 2 ^ i := by
            have hle1 : tailNat ≤ ∑ k ∈ Finset.Ico A i, 2 ^ k := by
              refine Finset.sum_le_sum fun k _ => ?_
              by_cases h : ε k <;> simp [h]
            have hle2 : ∑ k ∈ Finset.Ico A i, 2 ^ k < 2 ^ i := by
              have hle3 : ∑ k ∈ Finset.Ico A i, 2 ^ k ≤ ∑ k ∈ Finset.range i, 2 ^ k := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
                intro k hk
                rw [Finset.mem_Ico] at hk
                rw [Finset.mem_range]
                exact hk.2
              have hsum2 : ∑ k ∈ Finset.range i, 2 ^ k + 1 = 2 ^ i := sum_range_two_pow i
              omega
            omega
          have halpha_split : counterAlpha =
              (∑ r ∈ Finset.range (R + 1), (2 : ℝ) ^ (-(expSeq r : ℤ))) +
                ∑' r : ℕ, (2 : ℝ) ^ (-(expSeq (R + 1 + r) : ℤ)) := by
            rw [counterAlpha, ← Summable.sum_add_tsum_nat_add (R + 1) summable_counterAlpha]
            refine congrArg₂ (· + ·) rfl (tsum_congr fun r => ?_)
            simp [Nat.add_comm]
          have hint : ∃ m : ℤ,
              (tailNat : ℝ) * (∑ r ∈ Finset.range (R + 1), (2 : ℝ) ^ (-(expSeq r : ℤ))) = m := by
            refine ⟨∑ k ∈ Finset.Ico A i, ∑ r ∈ Finset.range (R + 1),
              (if ε k then (2 : ℤ) ^ (k - expSeq r) else 0), ?_⟩
            dsimp [tailNat]
            push_cast
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [Finset.mem_Ico] at hk
            by_cases hεk : ε k = true
            · simp only [hεk, ↓reduceIte, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r hr => ?_
              rw [Finset.mem_range] at hr
              have hle : expSeq r ≤ k := (expSeq_mono.monotone (by omega)).trans hk.1
              push_cast
              rw [← zpow_natCast (2 : ℝ) k, ← zpow_natCast (2 : ℝ) (k - expSeq r)]
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              congr 2
              omega
            · simp [hεk]
          obtain ⟨m, hm⟩ := hint
          set δ := (tailNat : ℝ) * ∑' r : ℕ, (2 : ℝ) ^ (-(expSeq (R + 1 + r) : ℤ))
          have hper : counterF (x + ((S_mo_231517.bitPrefix ε A + tailNat : ℕ) : ℝ) * counterAlpha) =
              counterF (x + c + δ) := by
            have harg : x + ((S_mo_231517.bitPrefix ε A + tailNat : ℕ) : ℝ) * counterAlpha =
                (x + c + δ) + (m : ℝ) := by
              push_cast
              calc x + ((S_mo_231517.bitPrefix ε A : ℝ) + (tailNat : ℝ)) * counterAlpha
                  = x + (S_mo_231517.bitPrefix ε A : ℝ) * counterAlpha + (tailNat : ℝ) * counterAlpha := by ring
                _ = x + c + (tailNat : ℝ) * ((∑ r ∈ Finset.range (R + 1), (2 : ℝ) ^ (-(expSeq r : ℤ))) +
                      ∑' r : ℕ, (2 : ℝ) ^ (-(expSeq (R + 1 + r) : ℤ))) := by
                    dsimp [c]; rw [← halpha_split]
                _ = x + c + ((tailNat : ℝ) * ∑ r ∈ Finset.range (R + 1), (2 : ℝ) ^ (-(expSeq r : ℤ)) + δ) := by
                    dsimp [δ]; ring
                _ = (x + c + δ) + (m : ℝ) := by rw [hm]; ring
            rw [harg]
            dsimp [counterF]
            rw [mul_add, Real.cos_add]
            have hcos_m : Real.cos (2 * Real.pi * (m : ℝ)) = 1 := by
              rw [show 2 * Real.pi * (m : ℝ) = (m : ℝ) * (2 * Real.pi) by ring]
              exact Real.cos_int_mul_two_pi m
            have hsin_m : Real.sin (2 * Real.pi * (m : ℝ)) = 0 := by
              rw [show 2 * Real.pi * (m : ℝ) = ((2 * m : ℤ) : ℝ) * Real.pi by push_cast; ring]
              exact Real.sin_int_mul_pi (2 * m)
            rw [hcos_m, hsin_m]
            ring
          rw [hper]
          dsimp [counterF]
          have hcos := Real.abs_cos_sub_cos_le (2 * Real.pi * (x + c + δ)) (2 * Real.pi * (x + c))
          rw [show 2 * Real.pi * (x + c + δ) - 2 * Real.pi * (x + c) = 2 * Real.pi * δ by ring] at hcos
          have htail := tail_bound R
          have hδ_nonneg : 0 ≤ δ := mul_nonneg (Nat.cast_nonneg _) htail.1.le
          have hδ_le : δ ≤ 2 * (2 : ℝ) ^ (-(80 * (expSeq R : ℤ))) := by
            have h1 : (tailNat : ℝ) ≤ (2 : ℝ) ^ (20 * expSeq R) := by
              have h2 : tailNat < 2 ^ (20 * expSeq R) :=
                lt_of_lt_of_le htailNat_lt (Nat.pow_le_pow_right (by norm_num) hi.2.le)
              exact_mod_cast h2.le
            have h2 : δ ≤ (2 : ℝ) ^ (20 * expSeq R) * (2 * (2 : ℝ) ^ (-(expSeq (R + 1) : ℤ))) :=
              mul_le_mul h1 htail.2 htail.1.le (by positivity)
            refine h2.trans_eq ?_
            rw [expSeq_succ R]
            rw [← zpow_natCast (2 : ℝ) (20 * expSeq R)]
            calc (2 : ℝ) ^ ((20 * expSeq R : ℕ) : ℤ) * (2 * (2 : ℝ) ^ (-((100 * expSeq R : ℕ) : ℤ)))
                = 2 * ((2 : ℝ) ^ ((20 * expSeq R : ℕ) : ℤ) * (2 : ℝ) ^ (-((100 * expSeq R : ℕ) : ℤ))) := by ring
              _ = 2 * (2 : ℝ) ^ (((20 * expSeq R : ℕ) : ℤ) + -((100 * expSeq R : ℕ) : ℤ)) := by
                  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              _ = 2 * (2 : ℝ) ^ (-(80 * (expSeq R : ℤ))) := by
                  congr 2; push_cast; ring
          have hpow_le : (2 : ℝ) ^ (-(80 * (expSeq R : ℤ))) ≤ (2 : ℝ) ^ (-(80 : ℤ)) := by
            refine zpow_le_zpow_right₀ (by norm_num) ?_
            simp only [neg_le_neg_iff]
            have : 1 ≤ expSeq R := expSeq_pos R
            exact_mod_cast (by omega : 80 ≤ 80 * expSeq R)
          have hpi : Real.pi < 4 := Real.pi_lt_four
          calc |Real.cos (2 * Real.pi * (x + c + δ)) - Real.cos (2 * Real.pi * (x + c))|
              ≤ |2 * Real.pi * δ| := hcos
            _ = 2 * Real.pi * δ := abs_of_nonneg (mul_nonneg (by positivity) hδ_nonneg)
            _ ≤ 2 * 4 * (2 * (2 : ℝ) ^ (-(80 : ℤ))) := by
                have := hδ_le.trans (mul_le_mul_of_nonneg_left hpow_le (by norm_num))
                nlinarith [Real.pi_pos]
            _ ≤ 1 / 100 := by norm_num
    _ = 2 * (A : ℝ) + ((N - A : ℕ) : ℝ) * (1 / 100 : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 1 / 8 * (N : ℝ) := by
        have hNA : (N - A : ℕ) = 19 * A := by dsimp [N]; omega
        rw [hNA]
        push_cast
        dsimp [N]
        push_cast
        nlinarith [show (0 : ℝ) ≤ (A : ℝ) by positivity]

end OMA

section
open OMA MeasureTheory Filter
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231517.main) := by
  intro hmain
  have hae := hmain counterAlpha irrational_counterAlpha counterF counterF_onePeriodic
    counterF_integrableOn
  rw [counterF_integral_zero] at hae
  have : (MeasureTheory.ae S_mo_231517.coinLaw).NeBot := MeasureTheory.ae_neBot.mpr coinLaw_ne_zero
  obtain ⟨ε, hε⟩ := hae.exists
  let N : ℕ → ℕ := fun R => 20 * expSeq R
  have hN_tendsto : Tendsto N atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun R hR => ?_⟩
    dsimp [N, expSeq]
    have hRle : ∀ n : ℕ, n ≤ 100 ^ n := by
      intro n
      induction n with
      | zero => norm_num
      | succ k hk =>
        have h1 : 1 ≤ 100 ^ k := Nat.one_le_pow _ _ (by norm_num)
        calc k + 1 ≤ 100 ^ k + 1 := Nat.succ_le_succ hk
          _ ≤ 100 ^ k * 100 := by omega
          _ = 100 ^ (k + 1) := by ring
    have := hRle R
    omega
  let g : ℕ → ℝ → ℝ := fun R x =>
    (S_mo_231517.weightedAverage counterAlpha counterF ε x (N R)) ^ 2
  have hg_cont : ∀ R : ℕ, Continuous (g R) := by
    intro R
    dsimp [g, S_mo_231517.weightedAverage, counterF]
    continuity
  have hg_tendsto : ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      Tendsto (fun R => g R x) atTop (nhds 0) := by
    filter_upwards [hε] with x hx
    have h1 : Tendsto (fun R => S_mo_231517.weightedAverage counterAlpha counterF ε x (N R))
        atTop (nhds 0) := hx.comp hN_tendsto
    simpa [g] using h1.pow 2
  have hg_bound : ∀ R : ℕ, ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      ‖g R x‖ ≤ (1 : ℝ) := by
    intro R
    filter_upwards with x
    dsimp [g]
    have havg : |S_mo_231517.weightedAverage counterAlpha counterF ε x (N R)| ≤ 1 := by
      dsimp [S_mo_231517.weightedAverage]
      have hN_pos : (0 : ℝ) < (N R : ℝ) := by dsimp [N]; have := expSeq_pos R; positivity
      rw [abs_div, abs_of_pos hN_pos, div_le_one hN_pos]
      calc |∑ i ∈ Finset.range (N R), counterF (x + (S_mo_231517.bitPrefix ε i : ℝ) * counterAlpha)|
          ≤ ∑ i ∈ Finset.range (N R), |counterF (x + (S_mo_231517.bitPrefix ε i : ℝ) * counterAlpha)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.range (N R), (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => Real.abs_cos_le_one _
        _ = (N R : ℝ) := by simp
    calc ‖(S_mo_231517.weightedAverage counterAlpha counterF ε x (N R)) ^ 2‖
        = |S_mo_231517.weightedAverage counterAlpha counterF ε x (N R)| ^ 2 := by
          rw [Real.norm_eq_abs, abs_pow]
      _ ≤ 1 := by nlinarith [abs_nonneg (S_mo_231517.weightedAverage counterAlpha counterF ε x (N R))]
  have h1_int : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    continuous_const.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hc32_int : Integrable (fun _ : ℝ => (1 / 32 : ℝ)) (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    continuous_const.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hint_tendsto :
      Tendsto (fun R => ∫ x in Set.Ico (0 : ℝ) 1, g R x ∂volume) atTop (nhds 0) := by
    have hlim := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ : ℝ => (1 : ℝ))
      (fun R => (hg_cont R).aestronglyMeasurable) h1_int hg_bound hg_tendsto
    simpa using hlim
  have hlow : ∀ R : ℕ, (15 / 64 : ℝ) ≤ ∫ x in Set.Ico (0 : ℝ) 1, g R x ∂volume := by
    intro R
    set c := (S_mo_231517.bitPrefix ε (expSeq R) : ℝ) * counterAlpha
    let h : ℝ → ℝ := fun x => (counterF (x + c)) ^ 2
    have hg_int : IntegrableOn (g R) (Set.Ico (0 : ℝ) 1) :=
      (hg_cont R).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
    have hpt : ∀ x : ℝ, h x ≤ 2 * g R x + 1 / 32 := by
      intro x
      have hclose := approx_close ε R x
      rw [abs_le] at hclose
      dsimp [h, g, N]
      have hclose' : -(1 / 8) ≤
          S_mo_231517.weightedAverage counterAlpha counterF ε x (20 * expSeq R) - counterF (x + c) ∧
          S_mo_231517.weightedAverage counterAlpha counterF ε x (20 * expSeq R) - counterF (x + c) ≤ 1 / 8 :=
        hclose
      nlinarith [sq_nonneg (2 * S_mo_231517.weightedAverage counterAlpha counterF ε x (20 * expSeq R) - counterF (x + c))]
    have hle_int : ∫ x in Set.Ico (0 : ℝ) 1, h x ∂volume ≤
        ∫ x in Set.Ico (0 : ℝ) 1, (2 * g R x + 1 / 32 : ℝ) ∂volume := by
      refine integral_mono_of_nonneg ?_ ?_ ?_
      · filter_upwards with x; dsimp [h]; positivity
      · exact (hg_int.const_mul 2).add hc32_int
      · filter_upwards with x; exact hpt x
    have hrhs : ∫ x in Set.Ico (0 : ℝ) 1, (2 * g R x + 1 / 32 : ℝ) ∂volume =
        2 * (∫ x in Set.Ico (0 : ℝ) 1, g R x ∂volume) + 1 / 32 := by
      rw [integral_add (hg_int.const_mul 2) hc32_int,
        integral_const_mul, integral_const]
      simp
    have hlhs : ∫ x in Set.Ico (0 : ℝ) 1, h x ∂volume = 1 / 2 := cos_sq_integral_half c
    linarith
  have hge : (15 / 64 : ℝ) ≤ 0 :=
    ge_of_tendsto hint_tendsto (Filter.Eventually.of_forall hlow)
  norm_num at hge

end