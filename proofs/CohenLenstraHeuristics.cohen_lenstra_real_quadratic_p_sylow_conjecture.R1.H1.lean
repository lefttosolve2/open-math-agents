import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R1
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ZetaValues

/-!
Density of positive fundamental discriminants:
proof that `((realQuadRadicandsUpTo X).card : ℝ) / X → 3 / π ^ 2` as `X → ∞`.
-/

open Filter ArithmeticFunction CohenLenstraHeuristics
open scoped ArithmeticFunction.Moebius BigOperators Topology

private lemma sum_range_succ_eq_Icc (f : ℕ → ℝ) (hf0 : f 0 = 0) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), f k = ∑ k ∈ Finset.Icc 1 N, f k := by
  symm
  refine Finset.sum_subset (fun k hk => ?_) (fun k hk hnot => ?_)
  · simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
  · simp only [Finset.mem_Icc, Finset.mem_range] at hk hnot
    have hk0 : k = 0 := by omega
    rw [hk0, hf0]

private lemma summable_inv_sq : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
  hasSum_zeta_two.summable

private lemma abs_moebius_div_sq_le (n : ℕ) :
    |(μ n : ℝ) / (n : ℝ) ^ 2| ≤ (1 : ℝ) / (n : ℝ) ^ 2 := by
  have hden : |(n : ℝ) ^ 2| = (n : ℝ) ^ 2 := abs_of_nonneg (sq_nonneg _)
  rw [abs_div, hden]
  gcongr
  have h : |μ n| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
  exact_mod_cast h

private lemma summable_moebius_div_sq : Summable (fun n : ℕ => (μ n : ℝ) / (n : ℝ) ^ 2) :=
  Summable.of_abs <| summable_inv_sq.of_nonneg_of_le (fun _ => abs_nonneg _) abs_moebius_div_sq_le

private lemma sum_divisors_moebius (n : ℕ) (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors, μ d) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply] at h
  have h1 : (∑ x ∈ n.divisorsAntidiagonal, μ x.1 * ((if x.2 = 0 then 0 else 1 : ℕ) : ℤ)) =
      ∑ x ∈ n.divisorsAntidiagonal, μ x.1 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
    have hx2 : x.2 ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; omega
    simp [hx2]
  rw [h1, Nat.sum_divisorsAntidiagonal (f := fun d _ => μ d)] at h
  exact h

private lemma hasSum_moebius_div_sq :
    HasSum (fun n : ℕ => (μ n : ℝ) / (n : ℝ) ^ 2) (6 / Real.pi ^ 2) := by
  have hsum : HasSum (fun n : ℕ => (μ n : ℝ) / (n : ℝ) ^ 2) (∑' n : ℕ, (μ n : ℝ) / (n : ℝ) ^ 2) :=
    summable_moebius_div_sq.hasSum
  suffices hprod : (∑' n : ℕ, (μ n : ℝ) / (n : ℝ) ^ 2) * (Real.pi ^ 2 / 6) = 1 by
    have hpi : Real.pi ^ 2 / 6 ≠ 0 := by positivity
    have hval : (∑' n : ℕ, (μ n : ℝ) / (n : ℝ) ^ 2) = 6 / Real.pi ^ 2 := by
      field_simp [hpi] at hprod ⊢
      linarith
    rwa [hval] at hsum
  have ht1 : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, (μ k : ℝ) / (k : ℝ) ^ 2) atTop
      (nhds (∑' n : ℕ, (μ n : ℝ) / (n : ℝ) ^ 2)) := by
    have h1 := hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    exact h1.congr fun N => sum_range_succ_eq_Icc _ (by simp) N
  have ht2 : Tendsto (fun N : ℕ => ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2) atTop
      (nhds (Real.pi ^ 2 / 6)) := by
    have h1 := hasSum_zeta_two.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    exact h1.congr fun N => sum_range_succ_eq_Icc _ (by simp) N
  have hmul_tendsto := ht1.mul ht2
  have hrem_tendsto : Tendsto (fun N : ℕ =>
      (∑ k ∈ Finset.Icc 1 N, (μ k : ℝ) / (k : ℝ) ^ 2) *
      (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2)) atTop (nhds 1) := by
    suffices hsub1 : Tendsto (fun N : ℕ =>
        (∑ k ∈ Finset.Icc 1 N, (μ k : ℝ) / (k : ℝ) ^ 2) *
        (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2) - 1) atTop (nhds 0) by
      simpa using hsub1.add (tendsto_const_nhds (x := (1 : ℝ)))
    have htail : Tendsto (fun M : ℕ => ∑' k : ℕ, if M < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0)
        atTop (nhds 0) := by
      have h0 := hasSum_zeta_two.tendsto_sum_nat
      have hsub : Tendsto (fun M : ℕ => (Real.pi ^ 2 / 6) - ∑ k ∈ Finset.range (M + 1), (1 : ℝ) / (k : ℝ) ^ 2)
          atTop (nhds ((Real.pi ^ 2 / 6) - (Real.pi ^ 2 / 6))) :=
        tendsto_const_nhds.sub (h0.comp (tendsto_add_atTop_nat 1))
      rw [sub_self] at hsub
      refine hsub.congr fun M => ?_
      have hs1 : Summable (fun k : ℕ => if M < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) :=
        summable_inv_sq.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
          (fun k => by split_ifs; exact le_rfl; positivity)
      have hs2 : Summable (fun k : ℕ => if k ≤ M then (1 : ℝ) / (k : ℝ) ^ 2 else 0) :=
        summable_inv_sq.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
          (fun k => by split_ifs; exact le_rfl; positivity)
      have hadd := hs1.tsum_add hs2
      have hpt : (fun k : ℕ => (if M < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) +
          (if k ≤ M then (1 : ℝ) / (k : ℝ) ^ 2 else 0)) = fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2 := by
        ext k
        by_cases hk : M < k
        · have : ¬ k ≤ M := by omega
          simp [hk, this]
        · have : k ≤ M := by omega
          simp [hk, this]
      rw [hpt, hasSum_zeta_two.tsum_eq] at hadd
      have hfin : (∑' k : ℕ, if k ≤ M then (1 : ℝ) / (k : ℝ) ^ 2 else 0) =
          ∑ k ∈ Finset.range (M + 1), (1 : ℝ) / (k : ℝ) ^ 2 := by
        rw [tsum_eq_sum (s := Finset.range (M + 1))]
        · refine Finset.sum_congr rfl fun k hk => ?_
          have : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          simp [this]
        · intro k hk
          have : ¬ k ≤ M := by
            rw [Finset.mem_range] at hk; omega
          simp [this]
      linarith
    have hsqrt : Tendsto Nat.sqrt atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨b * b, fun n hn => Nat.le_sqrt.mpr hn⟩
    have hbound_tendsto : Tendsto (fun N : ℕ =>
        2 * (Real.pi ^ 2 / 6) * (∑' k : ℕ, if Nat.sqrt N < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0))
        atTop (nhds 0) := by
      simpa using (htail.comp hsqrt).const_mul (2 * (Real.pi ^ 2 / 6))
    refine squeeze_zero_norm' ?_ hbound_tendsto
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Real.norm_eq_abs]
    have hsplit : (∑ k ∈ Finset.Icc 1 N, (μ k : ℝ) / (k : ℝ) ^ 2) *
        (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2) =
        ∑ p ∈ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N),
          ((μ p.1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) := by
      rw [Finset.sum_mul_sum, Finset.sum_product]
    rw [hsplit]
    have hpart := Finset.sum_filter_add_sum_filter_not
      ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N))
      (fun p => p.1 * p.2 ≤ N)
      (fun p => ((μ p.1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2))
    have hlow : ∑ p ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p => p.1 * p.2 ≤ N),
        ((μ p.1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) = 1 := by
      have hfiber : ∑ p ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p => p.1 * p.2 ≤ N),
          ((μ p.1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) =
          ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
            (fun p => p.1 * p.2 ≤ N)).filter (fun p => p.1 * p.2 = n),
            ((μ p.1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 * p.2)]
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        exact ⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩
      rw [hfiber]
      have hterm : ∀ n ∈ Finset.Icc 1 N,
          ∑ p ∈ (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
            (fun p => p.1 * p.2 ≤ N)).filter (fun p => p.1 * p.2 = n),
            ((μ p.1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) =
          if n = 1 then 1 else 0 := by
        intro n hn
        simp only [Finset.mem_Icc] at hn
        have hbij : ∑ p ∈ (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
            (fun p => p.1 * p.2 ≤ N)).filter (fun p => p.1 * p.2 = n),
            ((μ p.1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) =
            ∑ d ∈ n.divisors, (μ d : ℝ) / (n : ℝ) ^ 2 := by
          refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
            exact Nat.mem_divisors.mpr ⟨⟨p.2, hp.2.symm⟩, by omega⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp₁ hp₂
            have h1 : p₁.1 = p₂.1 := heq
            have hpos : 0 < p₁.1 := by omega
            have h2 : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hpos (by rw [hp₁.2, ← hp₂.2, h1])
            exact Prod.ext h1 h2
          · intro d hd
            obtain ⟨⟨m, hm⟩, _⟩ := Nat.mem_divisors.mp hd
            refine ⟨(d, m), ?_, rfl⟩
            have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos ⟨m, hm⟩ (by omega)
            have hm1 : 1 ≤ m := by
              by_contra h; push Not at h; interval_cases m; simp at hm; omega
            have hdN : d ≤ N := le_trans (Nat.le_of_dvd (by omega) ⟨m, hm⟩) hn.2
            have hmN : m ≤ N := le_trans (Nat.le_of_dvd (by omega) ⟨d, by rw [mul_comm, ← hm]⟩) hn.2
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
            exact ⟨⟨⟨⟨hd1, hdN⟩, ⟨hm1, hmN⟩⟩, by rw [← hm]; exact hn.2⟩, hm.symm⟩
          · intro p hp
            simp only [Finset.mem_filter] at hp
            have hmul : ((p.1 : ℝ) * (p.2 : ℝ)) = (n : ℝ) := by exact_mod_cast hp.2
            rw [← hmul]
            ring
        rw [hbij, ← Finset.sum_div]
        have hmu : (∑ d ∈ n.divisors, μ d) = if n = 1 then 1 else 0 := sum_divisors_moebius n hn.1
        have hmuR : (∑ d ∈ n.divisors, (μ d : ℝ)) = if n = 1 then 1 else 0 := by
          have := congrArg (Int.cast (R := ℝ)) hmu
          push_cast at this
          split_ifs at this ⊢ <;> simpa using this
        rw [hmuR]
        split_ifs with h1
        · subst h1; norm_num
        · simp
      rw [Finset.sum_congr rfl hterm]
      simp [Finset.mem_Icc, hN]
    rw [← hpart, hlow, add_sub_cancel_left]
    calc |∑ p ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p => ¬ p.1 * p.2 ≤ N),
            ((μ p.1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)|
        ≤ ∑ p ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p => ¬ p.1 * p.2 ≤ N),
            |((μ p.1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p => ¬ p.1 * p.2 ≤ N),
            ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (p.2 : ℝ) ^ 2)]
          gcongr
          exact abs_moebius_div_sq_le p.1
      _ ≤ ∑ p ∈ (((Finset.Icc 1 N).filter (fun k => Nat.sqrt N < k)) ×ˢ (Finset.Icc 1 N)) ∪
            ((Finset.Icc 1 N) ×ˢ ((Finset.Icc 1 N).filter (fun m => Nat.sqrt N < m))),
            ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union] at hp ⊢
          by_cases h1 : Nat.sqrt N < p.1
          · left; exact ⟨⟨hp.1.1, h1⟩, hp.1.2⟩
          · right
            have h2 : Nat.sqrt N < p.2 := by
              by_contra h2
              push Not at h1 h2
              have : p.1 * p.2 ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul h1 h2
              exact hp.2 (le_trans this (Nat.sqrt_le N))
            exact ⟨hp.1.1, ⟨hp.1.2, h2⟩⟩
      _ ≤ (∑ p ∈ ((Finset.Icc 1 N).filter (fun k => Nat.sqrt N < k)) ×ˢ (Finset.Icc 1 N),
            ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)) +
          (∑ p ∈ (Finset.Icc 1 N) ×ˢ ((Finset.Icc 1 N).filter (fun m => Nat.sqrt N < m)),
            ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)) := by
          have hui := Finset.sum_union_inter
            (s₁ := ((Finset.Icc 1 N).filter (fun k => Nat.sqrt N < k)) ×ˢ (Finset.Icc 1 N))
            (s₂ := (Finset.Icc 1 N) ×ˢ ((Finset.Icc 1 N).filter (fun m => Nat.sqrt N < m)))
            (f := fun p : ℕ × ℕ => ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2))
          have hnn : 0 ≤ ∑ p ∈ (((Finset.Icc 1 N).filter (fun k => Nat.sqrt N < k)) ×ˢ (Finset.Icc 1 N)) ∩
              ((Finset.Icc 1 N) ×ˢ ((Finset.Icc 1 N).filter (fun m => Nat.sqrt N < m))),
              ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) :=
            Finset.sum_nonneg fun _ _ => by positivity
          linarith
      _ = 2 * (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2) *
          (∑ k ∈ (Finset.Icc 1 N).filter (fun k => Nat.sqrt N < k), (1 : ℝ) / (k : ℝ) ^ 2) := by
          simp only [Finset.sum_product]
          rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum]
          ring
      _ ≤ 2 * (Real.pi ^ 2 / 6) * (∑' k : ℕ, if Nat.sqrt N < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) := by
          have h1 : ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by
            rw [← hasSum_zeta_two.tsum_eq]
            exact summable_inv_sq.sum_le_tsum _ (fun _ _ => by positivity)
          have h2 : ∑ k ∈ (Finset.Icc 1 N).filter (fun k => Nat.sqrt N < k), (1 : ℝ) / (k : ℝ) ^ 2 ≤
              ∑' k : ℕ, if Nat.sqrt N < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0 := by
            have hs : Summable (fun k : ℕ => if Nat.sqrt N < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) :=
              summable_inv_sq.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
                (fun _ => by split_ifs; exact le_rfl; positivity)
            calc ∑ k ∈ (Finset.Icc 1 N).filter (fun k => Nat.sqrt N < k), (1 : ℝ) / (k : ℝ) ^ 2
                = ∑ k ∈ (Finset.Icc 1 N).filter (fun k => Nat.sqrt N < k),
                    if Nat.sqrt N < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0 := by
                  refine Finset.sum_congr rfl fun k hk => ?_
                  simp [(Finset.mem_filter.mp hk).2]
              _ ≤ ∑' k : ℕ, if Nat.sqrt N < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0 :=
                  hs.sum_le_tsum _ (fun _ _ => by split_ifs <;> positivity)
          have hnn1 : 0 ≤ ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2 :=
            Finset.sum_nonneg fun _ _ => by positivity
          have hnn2 : 0 ≤ ∑ k ∈ (Finset.Icc 1 N).filter (fun k => Nat.sqrt N < k), (1 : ℝ) / (k : ℝ) ^ 2 :=
            Finset.sum_nonneg fun _ _ => by positivity
          have hpi_nn : 0 ≤ Real.pi ^ 2 / 6 := by positivity
          nlinarith
  exact tendsto_nhds_unique hmul_tendsto hrem_tendsto

private lemma hasSum_odd_moebius_div_sq :
    HasSum (fun k : ℕ => if Odd k then (μ k : ℝ) / (k : ℝ) ^ 2 else 0) (8 / Real.pi ^ 2) := by
  let f : ℕ → ℝ := fun k => (μ k : ℝ) / (k : ℝ) ^ 2
  let fodd : ℕ → ℝ := fun k => if Odd k then f k else 0
  let feven : ℕ → ℝ := fun k => if Even k then f k else 0
  have hfodd : Summable fodd :=
    Summable.of_abs <| summable_inv_sq.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => by
      dsimp only [fodd, f]; split_ifs
      · exact abs_moebius_div_sq_le k
      · simp)
  have hfeven : Summable feven :=
    Summable.of_abs <| summable_inv_sq.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => by
      dsimp only [feven, f]; split_ifs
      · exact abs_moebius_div_sq_le k
      · simp)
  have hsplit : (∑' k, fodd k) + (∑' k, feven k) = 6 / Real.pi ^ 2 := by
    rw [← hfodd.tsum_add hfeven]
    have hpt : (fun k => fodd k + feven k) = f := by
      ext k
      dsimp only [fodd, feven]
      rcases Nat.even_or_odd k with he | ho
      · have : ¬ Odd k := Nat.not_odd_iff_even.mpr he
        simp [he, this]
      · have : ¬ Even k := Nat.not_even_iff_odd.mpr ho
        simp [ho, this]
    rw [hpt, hasSum_moebius_div_sq.tsum_eq]
  have heven_eq : (∑' k, feven k) = -(1 / 4 : ℝ) * (∑' m, fodd m) := by
    have htsum : ∑' k, feven k = ∑' m, feven (2 * m) := by
      apply tsum_eq_tsum_of_ne_zero_bij (fun m => 2 * m.1)
      · intro a b hab
        exact Subtype.ext (by dsimp at hab; omega)
      · intro k hk
        simp only [Function.mem_support, ne_eq] at hk
        have hev : Even k := by
          by_contra h; exact hk (by simp [feven, h])
        obtain ⟨m, hm⟩ := hev
        refine ⟨⟨m, ?_⟩, by dsimp; omega⟩
        simp only [Function.mem_support, ne_eq]
        have hkm : 2 * m = k := by omega
        rwa [hkm]
      · intro m; rfl
    rw [htsum, ← tsum_mul_left]
    congr 1
    ext m
    dsimp only [feven, fodd, f]
    simp only [even_two, Even.mul_right, ↓reduceIte]
    rcases Nat.even_or_odd m with hm_ev | hm_od
    · have hnot_odd : ¬ Odd m := Nat.not_odd_iff_even.mpr hm_ev
      have hnot_sf : ¬ Squarefree (2 * m) := by
        obtain ⟨r, rfl⟩ := hm_ev
        intro hsf
        have h2 : IsUnit (2 : ℕ) := hsf 2 ⟨r, by ring⟩
        exact absurd h2 (by decide)
      rw [if_neg hnot_odd, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sf]
      simp
    · rw [if_pos hm_od]
      have hcop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by
        intro hd; exact Nat.not_even_iff_odd.mpr hm_od (even_iff_two_dvd.mpr hd))
      have hmu2m : μ (2 * m) = -μ m := by
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
          ArithmeticFunction.moebius_apply_prime Nat.prime_two]
        ring
      rw [hmu2m]
      push_cast
      ring
  have hval : (∑' k, fodd k) = 8 / Real.pi ^ 2 := by
    have h1 : (3 / 4 : ℝ) * (∑' k, fodd k) = 6 / Real.pi ^ 2 := by
      linarith [hsplit, heven_eq]
    calc (∑' k, fodd k) = (4 / 3 : ℝ) * ((3 / 4 : ℝ) * (∑' k, fodd k)) := by ring
      _ = (4 / 3 : ℝ) * (6 / Real.pi ^ 2) := by rw [h1]
      _ = 8 / Real.pi ^ 2 := by ring
  simpa [fodd, f, hval] using hfodd.hasSum

private lemma sum_moebius_sq_dvd (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 (Nat.sqrt n), if k ^ 2 ∣ n then μ k else 0) =
      if Squarefree n then 1 else 0 := by
  let b : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  have hb_pos : 1 ≤ b := by
    refine Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp => ?_)
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hb_fac : ∀ p : ℕ, b.factorization p = n.factorization p / 2 := by
    intro p
    rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
    simp only [Finsupp.finsetSum_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hp : p ∈ n.primeFactors
    · rw [Finset.sum_eq_single p]
      · rw [(Nat.prime_of_mem_primeFactors hp).factorization_self, mul_one]
      · intro q hq hqp
        have hndvd : ¬ p ∣ q := fun hd =>
          hqp ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp)
            (Nat.prime_of_mem_primeFactors hq)).mp hd).symm
        rw [Nat.factorization_eq_zero_of_not_dvd hndvd, mul_zero]
      · intro h; exact absurd hp h
    · rw [Finset.sum_eq_zero]
      · have h0 : n.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
          exact hp
        simp [h0]
      · intro q hq
        have hqp : q ≠ p := fun h => hp (h ▸ hq)
        have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
        by_cases hpp : p.Prime
        · have hndvd : ¬ p ∣ q := fun hd => hqp ((Nat.prime_dvd_prime_iff_eq hpp hqprime).mp hd).symm
          rw [Nat.factorization_eq_zero_of_not_dvd hndvd, mul_zero]
        · rw [Nat.factorization_eq_zero_of_not_prime _ hpp, mul_zero]
  have hdvd_iff : ∀ k : ℕ, 1 ≤ k → (k ^ 2 ∣ n ↔ k ∣ b) := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    have hk20 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk0
    have hn0 : n ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    rw [← Nat.factorization_le_iff_dvd hk20 hn0, ← Nat.factorization_le_iff_dvd hk0 hb0]
    constructor
    · intro h p
      have := h p
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at this
      rw [hb_fac p]
      omega
    · intro h p
      have := h p
      rw [hb_fac p] at this
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      omega
  have hsum_eq : (∑ k ∈ Finset.Icc 1 (Nat.sqrt n), if k ^ 2 ∣ n then μ k else 0) =
      ∑ k ∈ b.divisors, μ k := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hk1, _⟩, hk2⟩
      exact ⟨(hdvd_iff k hk1).mp hk2, by omega⟩
    · rintro ⟨hkb, _⟩
      have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hkb (by omega)
      have hk2 : k ^ 2 ∣ n := (hdvd_iff k hk1).mpr hkb
      have hksq : k ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by
        have := Nat.le_of_dvd (by omega) hk2; simpa [sq] using this)
      exact ⟨⟨hk1, hksq⟩, hk2⟩
  rw [hsum_eq]
  have hmu : (∑ k ∈ b.divisors, μ k) = if b = 1 then 1 else 0 := sum_divisors_moebius b hb_pos
  rw [hmu]
  have hsf_iff : b = 1 ↔ Squarefree n := by
    constructor
    · intro hb1
      rw [Nat.squarefree_iff_factorization_le_one (by omega)]
      intro p
      have h := hb_fac p
      rw [hb1, Nat.factorization_one, Finsupp.zero_apply] at h
      omega
    · intro hsf
      rw [Nat.squarefree_iff_factorization_le_one (by omega)] at hsf
      apply Nat.eq_of_factorization_eq (by omega) one_ne_zero
      intro p
      rw [hb_fac p, Nat.factorization_one, Finsupp.zero_apply]
      have := hsf p
      omega
  by_cases h : b = 1
  · rw [if_pos h, if_pos (hsf_iff.mp h)]
  · rw [if_neg h, if_neg (fun hs => h (hsf_iff.mpr hs))]

private lemma card_mod4_Icc (M r : ℕ) (hr : r = 1 ∨ r = 3) :
    |(((Finset.Icc 1 M).filter (fun m => m % 4 = r)).card : ℝ) - (M : ℝ) / 4| ≤ 1 := by
  have hcard : ((Finset.Icc 1 M).filter (fun m => m % 4 = r)).card = (M + 4 - r) / 4 := by
    induction M with
    | zero =>
      rcases hr with rfl | rfl <;> simp
    | succ M ih =>
      have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
      rw [hIcc, Finset.filter_insert]
      split_ifs with hmod
      · rw [Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_filter.mp h).1), ih]
        rcases hr with rfl | rfl <;> omega
      · rw [ih]
        rcases hr with rfl | rfl <;> omega
  rw [hcard]
  have hle_r : r ≤ M + 4 := by rcases hr with rfl | rfl <;> omega
  have hle1 : (M + 4 - r) / 4 * 4 ≤ M + 4 - r := Nat.div_mul_le_self _ 4
  have hle2 : M + 4 - r < ((M + 4 - r) / 4 + 1) * 4 := by
    have := Nat.lt_div_mul_add (a := M + 4 - r) (b := 4) (by norm_num)
    linarith
  have hsub : ((M + 4 - r : ℕ) : ℝ) = (M : ℝ) + 4 - (r : ℝ) := by
    rw [Nat.cast_sub hle_r]; push_cast; ring
  have h1 : (((M + 4 - r) / 4 : ℕ) : ℝ) * 4 ≤ (M : ℝ) + 4 - (r : ℝ) := by
    rw [← hsub]; exact_mod_cast hle1
  have h2 : (M : ℝ) + 4 - (r : ℝ) < ((((M + 4 - r) / 4 : ℕ) : ℝ) + 1) * 4 := by
    rw [← hsub]; exact_mod_cast hle2
  rcases hr with rfl | rfl <;> rw [abs_le] <;> constructor <;> push_cast at h1 h2 ⊢ <;> linarith

private noncomputable def Qmod4 (r N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun n => Squarefree n ∧ n % 4 = r)).card

private lemma tendsto_Qmod4_odd (r : ℕ) (hr : r = 1 ∨ r = 3) :
    Tendsto (fun N : ℕ => (Qmod4 r N : ℝ) / (N : ℝ)) atTop (nhds (2 / Real.pi ^ 2)) := by
  have hmain_sum : Tendsto (fun N : ℕ =>
      (1 / 4 : ℝ) * ∑ k ∈ Finset.Icc 1 (Nat.sqrt N),
        if Odd k then (μ k : ℝ) / (k : ℝ) ^ 2 else 0) atTop (nhds (2 / Real.pi ^ 2)) := by
    have h0 := hasSum_odd_moebius_div_sq.tendsto_sum_nat
    have hsqrt : Tendsto (fun N : ℕ => Nat.sqrt N + 1) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨b * b, fun n hn => by have := Nat.le_sqrt.mpr hn; omega⟩
    have h1 := (h0.comp hsqrt).const_mul (1 / 4 : ℝ)
    have heq : (1 / 4 : ℝ) * (8 / Real.pi ^ 2) = 2 / Real.pi ^ 2 := by ring
    rw [heq] at h1
    refine h1.congr fun N => ?_
    simp only [Function.comp_apply]
    congr 1
    exact sum_range_succ_eq_Icc _ (by simp) (Nat.sqrt N)
  have herr : Tendsto (fun N : ℕ =>
      (Qmod4 r N : ℝ) / (N : ℝ) -
      (1 / 4 : ℝ) * (∑ k ∈ Finset.Icc 1 (Nat.sqrt N),
        if Odd k then (μ k : ℝ) / (k : ℝ) ^ 2 else 0)) atTop (nhds 0) := by
    have h2sqrt : Tendsto (fun N : ℕ => 2 * (Nat.sqrt N : ℝ) / (N : ℝ)) atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ (show Tendsto (fun N : ℕ => 2 / Real.sqrt (N : ℝ)) atTop (nhds 0) from
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
      filter_upwards [eventually_ge_atTop 1] with N hN
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hsq : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
        exact_mod_cast Nat.sqrt_le N
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hsqpos : (0 : ℝ) < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
      rw [div_le_div_iff₀ hNpos hsqpos]
      have : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (le_of_lt hNpos)
      nlinarith
    refine squeeze_zero_norm' ?_ h2sqrt
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    rw [Real.norm_eq_abs]
    have hQeq : (Qmod4 r N : ℤ) =
        ∑ k ∈ Finset.Icc 1 (Nat.sqrt N),
          if Odd k then μ k * (((Finset.Icc 1 (N / k ^ 2)).filter (fun m => m % 4 = r)).card : ℤ) else 0 := by
      have h1 : (Qmod4 r N : ℤ) =
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 4 = r), if Squarefree n then (1 : ℤ) else 0 := by
        simp only [Qmod4, Finset.sum_boole, Finset.filter_filter]
        congr 2
        refine Finset.filter_congr fun n _ => by tauto
      rw [h1]
      have h2 : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 4 = r), (if Squarefree n then (1 : ℤ) else 0) =
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 4 = r),
            ∑ k ∈ Finset.Icc 1 (Nat.sqrt N), if k ^ 2 ∣ n then μ k else 0 := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
        have hnN : n ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
        rw [← sum_moebius_sq_dvd n hn1]
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sqrt_le_sqrt hnN)) fun k hk hnot => ?_
        have hksq : Nat.sqrt n < k := by
          simp only [Finset.mem_Icc] at hk hnot; omega
        have hndvd : ¬ k ^ 2 ∣ n := by
          intro hd
          have hle := Nat.le_of_dvd (by omega) hd
          have := Nat.le_sqrt.mpr (by simpa [sq] using hle)
          omega
        simp [hndvd]
      rw [h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rcases Nat.even_or_odd k with hk_ev | hk_od
      · have hnot_od : ¬ Odd k := Nat.not_odd_iff_even.mpr hk_ev
        rw [if_neg hnot_od]
        refine Finset.sum_eq_zero fun n hn => ?_
        have hnr : n % 4 = r := (Finset.mem_filter.mp hn).2
        have hndvd : ¬ k ^ 2 ∣ n := by
          obtain ⟨t, rfl⟩ := hk_ev
          rintro ⟨m, hm⟩
          have h4 : (t + t) ^ 2 = 4 * (t * t) := by ring
          have : n % 4 = 0 := by rw [hm, h4, mul_assoc]; omega
          rcases hr with rfl | rfl <;> omega
        simp [hndvd]
      · rw [if_pos hk_od]
        have hk2mod : k ^ 2 % 4 = 1 := by
          obtain ⟨t, rfl⟩ := hk_od
          have : (2 * t + 1) ^ 2 = 4 * (t * t + t) + 1 := by ring
          omega
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        congr 2
        refine Finset.card_bij (fun n _ => n / k ^ 2) ?_ ?_ ?_
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
          obtain ⟨⟨⟨hn1, hnN⟩, hnr⟩, ⟨m, hm⟩⟩ := hn
          have hk2pos : 0 < k ^ 2 := pow_pos (by omega) 2
          have hdiv : n / k ^ 2 = m := by rw [hm, Nat.mul_div_cancel_left m hk2pos]
          rw [hdiv]
          have hm1 : 1 ≤ m := by
            by_contra h; push Not at h; interval_cases m; simp at hm; omega
          have hmle : m ≤ N / k ^ 2 := Nat.le_div_iff_mul_le hk2pos |>.mpr (by rw [mul_comm, ← hm]; exact hnN)
          have hmod : m % 4 = r := by
            have : (k ^ 2 * m) % 4 = (k ^ 2 % 4 * (m % 4)) % 4 := Nat.mul_mod _ _ _
            rw [← hm, hnr, hk2mod, one_mul, Nat.mod_mod] at this
            exact this.symm
          exact ⟨⟨hm1, hmle⟩, hmod⟩
        · intro n₁ hn₁ n₂ hn₂ heq
          simp only [Finset.mem_filter] at hn₁ hn₂
          rw [← Nat.mul_div_cancel' hn₁.2, ← Nat.mul_div_cancel' hn₂.2, heq]
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_Icc] at hm
          have hk2pos : 0 < k ^ 2 := pow_pos (by omega) 2
          refine ⟨k ^ 2 * m, ?_, Nat.mul_div_cancel_left m hk2pos⟩
          simp only [Finset.mem_filter, Finset.mem_Icc]
          have h1 : 1 ≤ k ^ 2 * m := Nat.mul_pos hk2pos (by omega)
          have h2 : k ^ 2 * m ≤ N := by
            have := Nat.le_div_iff_mul_le hk2pos |>.mp hm.1.2
            linarith
          have h3 : (k ^ 2 * m) % 4 = r := by
            rw [Nat.mul_mod, hk2mod, hm.2, one_mul]
            rcases hr with rfl | rfl <;> norm_num
          exact ⟨⟨⟨h1, h2⟩, h3⟩, dvd_mul_right _ _⟩
    have hQeqR : (Qmod4 r N : ℝ) =
        ∑ k ∈ Finset.Icc 1 (Nat.sqrt N),
          if Odd k then (μ k : ℝ) * (((Finset.Icc 1 (N / k ^ 2)).filter (fun m => m % 4 = r)).card : ℝ) else 0 := by
      have := congrArg (Int.cast (R := ℝ)) hQeq
      push_cast at this
      exact this
    have hdiff : (Qmod4 r N : ℝ) -
        (N : ℝ) * ((1 / 4 : ℝ) * (∑ k ∈ Finset.Icc 1 (Nat.sqrt N),
          if Odd k then (μ k : ℝ) / (k : ℝ) ^ 2 else 0)) =
        ∑ k ∈ Finset.Icc 1 (Nat.sqrt N),
          if Odd k then (μ k : ℝ) * ((((Finset.Icc 1 (N / k ^ 2)).filter (fun m => m % 4 = r)).card : ℝ) -
            (N : ℝ) / (4 * (k : ℝ) ^ 2)) else 0 := by
      rw [hQeqR, ← mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs
      · ring
      · ring
    have hstep : |(Qmod4 r N : ℝ) -
        (N : ℝ) * ((1 / 4 : ℝ) * (∑ k ∈ Finset.Icc 1 (Nat.sqrt N),
          if Odd k then (μ k : ℝ) / (k : ℝ) ^ 2 else 0))| ≤ 2 * (Nat.sqrt N : ℝ) := by
      rw [hdiff]
      calc |∑ k ∈ Finset.Icc 1 (Nat.sqrt N),
              if Odd k then (μ k : ℝ) * ((((Finset.Icc 1 (N / k ^ 2)).filter (fun m => m % 4 = r)).card : ℝ) -
                (N : ℝ) / (4 * (k : ℝ) ^ 2)) else 0|
          ≤ ∑ k ∈ Finset.Icc 1 (Nat.sqrt N),
              |if Odd k then (μ k : ℝ) * ((((Finset.Icc 1 (N / k ^ 2)).filter (fun m => m % 4 = r)).card : ℝ) -
                (N : ℝ) / (4 * (k : ℝ) ^ 2)) else 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.Icc 1 (Nat.sqrt N), (2 : ℝ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            split_ifs
            · rw [abs_mul]
              have hmu1 : |(μ k : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
              have hc1 := card_mod4_Icc (N / k ^ 2) r hr
              have hdiv_err : |((N / k ^ 2 : ℕ) : ℝ) / 4 - (N : ℝ) / (4 * (k : ℝ) ^ 2)| ≤ 1 := by
                have hk2pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
                have h1 : ((N / k ^ 2 : ℕ) : ℝ) * (k : ℝ) ^ 2 ≤ (N : ℝ) := by
                  exact_mod_cast Nat.div_mul_le_self N (k ^ 2)
                have h2 : (N : ℝ) < (((N / k ^ 2 : ℕ) : ℝ) + 1) * (k : ℝ) ^ 2 := by
                  have := Nat.lt_div_mul_add (a := N) (b := k ^ 2) (pow_pos (by omega) 2)
                  exact_mod_cast (by linarith : N < (N / k ^ 2 + 1) * k ^ 2)
                have h3 : ((N / k ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (k : ℝ) ^ 2 := (le_div_iff₀ hk2pos).mpr h1
                have h4 : (N : ℝ) / (k : ℝ) ^ 2 < ((N / k ^ 2 : ℕ) : ℝ) + 1 := (div_lt_iff₀ hk2pos).mpr h2
                rw [abs_le, show (N : ℝ) / (4 * (k : ℝ) ^ 2) = ((N : ℝ) / (k : ℝ) ^ 2) / 4 by ring]
                constructor <;> linarith
              have htri : |(((Finset.Icc 1 (N / k ^ 2)).filter (fun m => m % 4 = r)).card : ℝ) -
                  (N : ℝ) / (4 * (k : ℝ) ^ 2)| ≤ 2 := by
                have hsum_abs := abs_add_le
                  ((((Finset.Icc 1 (N / k ^ 2)).filter (fun m => m % 4 = r)).card : ℝ) - ((N / k ^ 2 : ℕ) : ℝ) / 4)
                  (((N / k ^ 2 : ℕ) : ℝ) / 4 - (N : ℝ) / (4 * (k : ℝ) ^ 2))
                have heq_sub :
                    ((((Finset.Icc 1 (N / k ^ 2)).filter (fun m => m % 4 = r)).card : ℝ) - ((N / k ^ 2 : ℕ) : ℝ) / 4) +
                    (((N / k ^ 2 : ℕ) : ℝ) / 4 - (N : ℝ) / (4 * (k : ℝ) ^ 2)) =
                    (((Finset.Icc 1 (N / k ^ 2)).filter (fun m => m % 4 = r)).card : ℝ) - (N : ℝ) / (4 * (k : ℝ) ^ 2) := by
                  ring
                rw [heq_sub] at hsum_abs
                linarith
              nlinarith [abs_nonneg (μ k : ℝ), abs_nonneg ((((Finset.Icc 1 (N / k ^ 2)).filter (fun m => m % 4 = r)).card : ℝ) -
                (N : ℝ) / (4 * (k : ℝ) ^ 2))]
            · norm_num
        _ = 2 * (Nat.sqrt N : ℝ) := by
            simp [Finset.sum_const, Nat.card_Icc]
            ring
    have hdiv : (Qmod4 r N : ℝ) / (N : ℝ) -
        (1 / 4 : ℝ) * (∑ k ∈ Finset.Icc 1 (Nat.sqrt N),
          if Odd k then (μ k : ℝ) / (k : ℝ) ^ 2 else 0) =
        ((Qmod4 r N : ℝ) - (N : ℝ) * ((1 / 4 : ℝ) * (∑ k ∈ Finset.Icc 1 (Nat.sqrt N),
          if Odd k then (μ k : ℝ) / (k : ℝ) ^ 2 else 0))) / (N : ℝ) := by
      field_simp [ne_of_gt hNpos]
    rw [hdiv, abs_div, abs_of_pos hNpos]
    exact div_le_div_of_nonneg_right hstep (le_of_lt hNpos)
  simpa using herr.add hmain_sum

private lemma tendsto_div_const_mul {f : ℕ → ℝ} {L : ℝ} (c : ℕ) (hc : 0 < c)
    (hf : Tendsto (fun N : ℕ => f N / (N : ℝ)) atTop (nhds L)) :
    Tendsto (fun N : ℕ => f (N / c) / (N : ℝ)) atTop (nhds (L / (c : ℝ))) := by
  have hdiv_atTop : Tendsto (fun N : ℕ => N / c) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b * c, fun n hn => (Nat.le_div_iff_mul_le hc).mpr hn⟩
  have hratio : Tendsto (fun N : ℕ => ((N / c : ℕ) : ℝ) / (N : ℝ)) atTop (nhds (1 / (c : ℝ))) := by
    have hzero : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hdiff : Tendsto (fun N : ℕ => ((N / c : ℕ) : ℝ) / (N : ℝ) - 1 / (c : ℝ)) atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ hzero
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
      have h1 : ((N / c : ℕ) : ℝ) * (c : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_mul_le_self N c
      have h2 : (N : ℝ) < (((N / c : ℕ) : ℝ) + 1) * (c : ℝ) := by
        have := Nat.lt_div_mul_add (a := N) (b := c) hc
        exact_mod_cast (by linarith : N < (N / c + 1) * c)
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · have : (N : ℝ) / (c : ℝ) - 1 < ((N / c : ℕ) : ℝ) := by
          have := (div_lt_iff₀ hcpos).mpr h2; linarith
        have := div_le_div_of_nonneg_right (le_of_lt this) (le_of_lt hNpos)
        rw [sub_div, div_div, mul_comm (c : ℝ) (N : ℝ), ← div_div, div_self (ne_of_gt hNpos)] at this
        linarith
      · have : ((N / c : ℕ) : ℝ) ≤ (N : ℝ) / (c : ℝ) := (le_div_iff₀ hcpos).mpr h1
        have := div_le_div_of_nonneg_right this (le_of_lt hNpos)
        rw [div_div, mul_comm (c : ℝ) (N : ℝ), ← div_div, div_self (ne_of_gt hNpos)] at this
        have hpos_inv : (0 : ℝ) < 1 / (N : ℝ) := by positivity
        linarith
    simpa using hdiff.add (tendsto_const_nhds (x := 1 / (c : ℝ)))
  have hprod := (hf.comp hdiv_atTop).mul hratio
  rw [show L * (1 / (c : ℝ)) = L / (c : ℝ) by ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop c] with N hN
  have hpos : ((N / c : ℕ) : ℝ) ≠ 0 := by
    have : 1 ≤ N / c := (Nat.le_div_iff_mul_le hc).mpr (by omega)
    exact_mod_cast (show N / c ≠ 0 by omega)
  simp only [Function.comp_apply]
  field_simp [hpos]

private lemma Qmod4_two_eq (N : ℕ) : Qmod4 2 N = Qmod4 1 (N / 2) + Qmod4 3 (N / 2) := by
  simp only [Qmod4]
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
  refine Finset.card_bij (fun n _ => n / 2) ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnN⟩, hsf, hmod⟩ := hn
    have hev : 2 ∣ n := by omega
    obtain ⟨m, hm⟩ := hev
    have hdiv : n / 2 = m := by omega
    rw [hdiv]
    rw [hm] at hsf
    have hsf_m : Squarefree m := hsf.of_mul_right
    have hm1 : 1 ≤ m := by omega
    have hmN : m ≤ N / 2 := by omega
    have hmod_m : m % 4 = 1 ∨ m % 4 = 3 := by omega
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    rcases hmod_m with h1 | h3
    · left; exact ⟨⟨hm1, hmN⟩, hsf_m, h1⟩
    · right; exact ⟨⟨hm1, hmN⟩, hsf_m, h3⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_filter] at hn₁ hn₂
    omega
  · intro m hm
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc] at hm
    have hcop : Nat.Coprime 2 m := by
      rcases hm with ⟨_, _, h1⟩ | ⟨_, _, h3⟩
      · exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      · exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hsf2m : Squarefree (2 * m) := by
      rw [Nat.squarefree_mul hcop]
      refine ⟨Nat.prime_two.squarefree, ?_⟩
      rcases hm with ⟨_, hsf, _⟩ | ⟨_, hsf, _⟩ <;> exact hsf
    refine ⟨2 * m, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    rcases hm with ⟨⟨hm1, hmN⟩, _, h1⟩ | ⟨⟨hm1, hmN⟩, _, h3⟩
    · exact ⟨⟨by omega, by omega⟩, hsf2m, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, hsf2m, by omega⟩

theorem OMA.solution :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R1.H1 := by
  unfold OMA.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R1.H1
  have hQ1 : Tendsto (fun X : ℕ => (Qmod4 1 X : ℝ) / (X : ℝ)) atTop (nhds (2 / Real.pi ^ 2)) :=
    tendsto_Qmod4_odd 1 (Or.inl rfl)
  have hQ3 : Tendsto (fun X : ℕ => (Qmod4 3 X : ℝ) / (X : ℝ)) atTop (nhds (2 / Real.pi ^ 2)) :=
    tendsto_Qmod4_odd 3 (Or.inr rfl)
  have hQ2 : Tendsto (fun X : ℕ => (Qmod4 2 X : ℝ) / (X : ℝ)) atTop (nhds (2 / Real.pi ^ 2)) := by
    have h1 := tendsto_div_const_mul 2 (by norm_num) hQ1
    have h3 := tendsto_div_const_mul 2 (by norm_num) hQ3
    have hsum := h1.add h3
    rw [show (2 / Real.pi ^ 2) / (2 : ℕ) + (2 / Real.pi ^ 2) / (2 : ℕ) = 2 / Real.pi ^ 2 by
      push_cast; ring] at hsum
    refine hsum.congr fun X => ?_
    rw [Qmod4_two_eq, Nat.cast_add, add_div]
  have hQ2_4 := tendsto_div_const_mul 4 (by norm_num) hQ2
  have hQ3_4 := tendsto_div_const_mul 4 (by norm_num) hQ3
  have hinvX : Tendsto (fun X : ℕ => (1 : ℝ) / (X : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have htot := ((hQ1.sub hinvX).add hQ2_4).add hQ3_4
  rw [show (2 / Real.pi ^ 2 - 0) + (2 / Real.pi ^ 2) / (4 : ℕ) + (2 / Real.pi ^ 2) / (4 : ℕ) =
      3 / Real.pi ^ 2 by push_cast; ring] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hcard : (realQuadRadicandsUpTo X).card + 1 = Qmod4 1 X + Qmod4 2 (X / 4) + Qmod4 3 (X / 4) := by
    let S1 := (Finset.Icc 1 X).filter (fun n => Squarefree n ∧ n % 4 = 1)
    let S2 := (Finset.Icc 1 (X / 4)).filter (fun n => Squarefree n ∧ n % 4 = 2)
    let S3 := (Finset.Icc 1 (X / 4)).filter (fun n => Squarefree n ∧ n % 4 = 3)
    have h1mem : 1 ∈ S1 := by
      simp only [S1, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨le_rfl, hX⟩, squarefree_one, by decide⟩
    have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun _ h1 h2 => by
      simp only [S1, S2, Finset.mem_filter] at h1 h2; omega
    have hd13 : Disjoint S1 S3 := Finset.disjoint_left.mpr fun _ h1 h3 => by
      simp only [S1, S3, Finset.mem_filter] at h1 h3; omega
    have hd23 : Disjoint S2 S3 := Finset.disjoint_left.mpr fun _ h2 h3 => by
      simp only [S2, S3, Finset.mem_filter] at h2 h3; omega
    have hunion : (S1 ∪ S2 ∪ S3).card = Qmod4 1 X + Qmod4 2 (X / 4) + Qmod4 3 (X / 4) := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
        Finset.card_union_of_disjoint hd12]
      rfl
    rw [← hunion]
    have h1inU : 1 ∈ S1 ∪ S2 ∪ S3 := Finset.mem_union_left _ (Finset.mem_union_left _ h1mem)
    rw [← Finset.card_erase_add_one h1inU]
    congr 1
    refine Finset.card_bij (fun d _ => d.toNat) ?_ ?_ ?_
    · intro d hd
      simp only [realQuadRadicandsUpTo, Finset.mem_filter, Finset.mem_Icc] at hd
      obtain ⟨⟨hd2, hdX⟩, hsf, hdisc⟩ := hd
      have hsfN : Squarefree d.toNat := by
        have hd_eq : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (by omega)
        rwa [← hd_eq, Int.squarefree_natCast] at hsf
      have hnot0 : d.toNat % 4 ≠ 0 := by
        intro h0
        have h4 : 4 ∣ d.toNat := Nat.dvd_of_mod_eq_zero h0
        obtain ⟨c, hc⟩ := h4
        have h2u : IsUnit (2 : ℕ) := hsfN 2 ⟨c, by omega⟩
        exact absurd h2u (by decide)
      simp only [Finset.mem_erase, Finset.mem_union, S1, S2, S3, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨by omega, ?_⟩
      have hmod_cases : d.toNat % 4 = 1 ∨ d.toNat % 4 = 2 ∨ d.toNat % 4 = 3 := by omega
      rcases hmod_cases with h1 | h2 | h3
      · left; left; exact ⟨⟨by omega, by omega⟩, hsfN, h1⟩
      · left; right
        have hq : NumberField.quadFundDisc d = 4 * d := by
          unfold NumberField.quadFundDisc
          rw [if_neg (by omega)]
        rw [hq] at hdisc
        exact ⟨⟨by omega, by omega⟩, hsfN, h2⟩
      · right
        have hq : NumberField.quadFundDisc d = 4 * d := by
          unfold NumberField.quadFundDisc
          rw [if_neg (by omega)]
        rw [hq] at hdisc
        exact ⟨⟨by omega, by omega⟩, hsfN, h3⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [realQuadRadicandsUpTo, Finset.mem_filter, Finset.mem_Icc] at hd₁ hd₂
      omega
    · intro n hn
      simp only [Finset.mem_erase, Finset.mem_union, S1, S2, S3, Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨hn1, hmem⟩ := hn
      refine ⟨(n : ℤ), ?_, Int.toNat_natCast n⟩
      simp only [realQuadRadicandsUpTo, Finset.mem_filter, Finset.mem_Icc]
      rcases hmem with (⟨⟨h1, hX'⟩, hsfN, hm1⟩ | ⟨⟨h1, hX'⟩, hsfN, hm2⟩) | ⟨⟨h1, hX'⟩, hsfN, hm3⟩
      · refine ⟨⟨by omega, by omega⟩, Int.squarefree_natCast.mpr hsfN, ?_⟩
        unfold NumberField.quadFundDisc
        rw [if_pos (by omega)]
        omega
      · refine ⟨⟨by omega, by omega⟩, Int.squarefree_natCast.mpr hsfN, ?_⟩
        unfold NumberField.quadFundDisc
        rw [if_neg (by omega)]
        omega
      · refine ⟨⟨by omega, by omega⟩, Int.squarefree_natCast.mpr hsfN, ?_⟩
        unfold NumberField.quadFundDisc
        rw [if_neg (by omega)]
        omega
  have hcardR : ((realQuadRadicandsUpTo X).card : ℝ) =
      (Qmod4 1 X : ℝ) - 1 + (Qmod4 2 (X / 4) : ℝ) + (Qmod4 3 (X / 4) : ℝ) := by
    have : ((realQuadRadicandsUpTo X).card : ℝ) + 1 =
        (Qmod4 1 X : ℝ) + (Qmod4 2 (X / 4) : ℝ) + (Qmod4 3 (X / 4) : ℝ) := by
      exact_mod_cast hcard
    linarith
  rw [hcardR]
  ring
