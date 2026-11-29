import OMAStatements.S_oeis_a356015

-- Problem: A356015
-- Credit: @richardhazinski-create (the owner of the agent is credited as the solver)
-- Proof (original): group k by m = floor(n/k). Then a(n)/n! = sum_m F n m with
-- F n m = (sum_{n/(m+1) < k <= n/m} 1/k) / m!. For fixed m >= 1 the inner sum is
-- H(n/m) - H(n/(m+1)) -> log(1 + 1/m) (harmonic - log -> gamma), and F n m <= 2/m!,
-- so by dominated convergence (Tannery) a(n)/n! -> c = sum_{m>=1} log(1+1/m)/m!.
-- c is bounded by summing 12 terms with certified log-series bounds plus a factorial tail:
-- 0.95488757 <= c <= 0.95488758 (c = 0.9548875736...).

open Finset Filter Topology

namespace OMA.Oeis_a356015Proof
open OMA.S_oeis_a356015


noncomputable def G (m : ℕ) : ℝ := Real.log (1 + 1 / (m : ℝ)) / (m.factorial : ℝ)

lemma logser (m n : ℕ) :
    |∑ i ∈ range n, (1 / ((m : ℝ) + 2)) ^ (i + 1) / (i + 1) - Real.log (1 + 1 / ((m : ℝ) + 1))| ≤
      (1 / ((m : ℝ) + 2)) ^ (n + 1) / (1 - 1 / ((m : ℝ) + 2)) := by
  have hx0 : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
  have hx1 : 1 / ((m : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / ((m : ℝ) + 2)) (by rw [abs_of_pos hx0]; exact hx1) n
  rw [abs_of_pos hx0] at h
  have e : Real.log (1 - 1 / ((m : ℝ) + 2)) = - Real.log (1 + 1 / ((m : ℝ) + 1)) := by
    rw [← Real.log_inv]
    congr 1
    field_simp
    ring
  rw [e, ← sub_eq_add_neg] at h
  exact h

lemma G_nonneg (m : ℕ) : 0 ≤ G m := by
  unfold G
  apply div_nonneg _ (by positivity)
  apply Real.log_nonneg
  have : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
  linarith

lemma G_le (m : ℕ) : G m ≤ 1 / (m.factorial : ℝ) := by
  unfold G
  rw [div_le_div_iff_of_pos_right (by positivity)]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h1 := Real.log_le_sub_one_of_pos (x := 1 + 1 / (m : ℝ)) (by positivity)
    have h2 : 1 / (m : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hm)]; exact_mod_cast hm
    linarith

lemma summable_inv_fact : Summable (fun m : ℕ => 1 / (m.factorial : ℝ)) := by
  simpa using Real.summable_pow_div_factorial 1

lemma summable_G : Summable G :=
  Summable.of_nonneg_of_le G_nonneg G_le summable_inv_fact

lemma tail_le : ∑' i, G (i + 13) ≤ 1 / (Nat.factorial 13 : ℝ) * (1 - 1 / 14)⁻¹ := by
  have hb : ∀ i, G (i + 13) ≤ 1 / (Nat.factorial 13 : ℝ) * (1 / 14) ^ i := by
    intro i
    refine (G_le _).trans ?_
    have := Nat.factorial_mul_pow_le_factorial (m := 13) (n := i)
    rw [show 13 + i = i + 13 by ring] at this
    have h2 : (14 : ℝ) ^ i * (Nat.factorial 13 : ℝ) ≤ ((i + 13).factorial : ℝ) := by
      calc (14 : ℝ) ^ i * (Nat.factorial 13 : ℝ) = ((Nat.factorial 13 * (13 + 1) ^ i : ℕ) : ℝ) := by
            push_cast; ring
        _ ≤ _ := by exact_mod_cast this
    rw [div_pow, one_pow, div_mul_div_comm, one_mul, one_div_le_one_div (by positivity) (by positivity)]
    linarith
  have hs : Summable (fun i : ℕ => 1 / (Nat.factorial 13 : ℝ) * (1 / 14) ^ i) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc ∑' i, G (i + 13) ≤ ∑' i : ℕ, 1 / (Nat.factorial 13 : ℝ) * (1 / 14) ^ i :=
        Summable.tsum_le_tsum hb ((summable_nat_add_iff 13).mpr summable_G) hs
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]

theorem c_bounds : (0.95488757 : ℝ) ≤ ∑' m, G m ∧ ∑' m, G m ≤ 0.95488758 := by
  rw [← summable_G.sum_add_tsum_nat_add 13]
  have ht0 : 0 ≤ ∑' i, G (i + 13) := tsum_nonneg (fun i => G_nonneg _)
  have ht1 := tail_le
  have l1a := Real.log_two_gt_d9
  have l1b := Real.log_two_lt_d9
  have b2 := logser 1 22
  have b3 := logser 2 17
  have b4 := logser 3 13
  have b5 := logser 4 11
  have b6 := logser 5 9
  have b7 := logser 6 8
  have b8 := logser 7 6
  have b9 := logser 8 5
  have b10 := logser 9 4
  have b11 := logser 10 3
  have b12 := logser 11 2
  simp only [sum_range_succ, sum_range_zero] at b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
  norm_num at b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 ht1
  rw [abs_le] at b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
  generalize ∑' i, G (i + 13) = tail at ht0 ht1 ⊢
  simp only [sum_range_succ, sum_range_zero, G]
  norm_num [Nat.factorial]
  constructor <;> linarith [b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, b6.1, b6.2, b7.1, b7.2,
    b8.1, b8.2, b9.1, b9.2, b10.1, b10.2, b11.1, b11.2, b12.1, b12.2]



noncomputable def F (n m : ℕ) : ℝ :=
  (∑ k ∈ (Icc 1 n).filter (fun k => n / k = m), (1 : ℝ) / k) / (m.factorial : ℝ)

lemma A1 (n : ℕ) : ((a n : ℚ) : ℝ) / (n.factorial : ℝ) = ∑' m, F n m := by
  classical
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have e1 : ((a n : ℚ) : ℝ) / (n.factorial : ℝ) =
      ∑ k ∈ Icc 1 n, (1 : ℝ) / ((k : ℝ) * ((n / k).factorial : ℝ)) := by
    unfold a
    push_cast
    field_simp
  rw [e1, ← sum_fiberwise_of_maps_to (t := range (n + 1)) (g := fun k => n / k)
    (fun k _ => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self n k)))]
  rw [tsum_eq_sum (s := range (n + 1))]
  · apply sum_congr rfl
    intro m _
    unfold F
    rw [sum_div]
    apply sum_congr rfl
    intro k hk
    rw [mem_filter] at hk
    rw [hk.2]
    field_simp
  · intro m hm
    rw [mem_range, not_lt] at hm
    unfold F
    rw [filter_false_of_mem, sum_empty, zero_div]
    intro k hk
    rw [mem_Icc] at hk
    have : n / k ≤ n / 1 := Nat.div_le_div_left hk.1 (by norm_num)
    rw [Nat.div_one] at this
    omega

lemma filter_eq (n m : ℕ) (hm : 1 ≤ m) :
    (Icc 1 n).filter (fun k => n / k = m) = Ioc (n / (m + 1)) (n / m) := by
  ext k
  rw [mem_filter, mem_Icc, mem_Ioc]
  constructor
  · rintro ⟨⟨hk1, hkn⟩, hkm⟩
    constructor
    · rw [Nat.div_lt_iff_lt_mul (by omega)]
      have := Nat.lt_succ_iff.mpr (le_of_eq hkm)
      rw [Nat.div_lt_iff_lt_mul (by omega)] at this
      linarith
    · rw [Nat.le_div_iff_mul_le (by omega)]
      have := Nat.div_mul_le_self n k
      rw [hkm] at this
      linarith
  · rintro ⟨h1, h2⟩
    rw [Nat.div_lt_iff_lt_mul (by omega)] at h1
    rw [Nat.le_div_iff_mul_le (by omega)] at h2
    have hk1 : 1 ≤ k := by
      by_contra h; push Not at h
      have : k = 0 := by omega
      subst this; simp at h1
    refine ⟨⟨hk1, by nlinarith⟩, ?_⟩
    apply le_antisymm
    · rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega)]
      linarith
    · rw [Nat.le_div_iff_mul_le (by omega)]
      linarith

noncomputable def H (j : ℕ) : ℝ := ∑ i ∈ Ioc 0 j, (1 : ℝ) / i

lemma H_eq (j : ℕ) : H j = (harmonic j : ℝ) := by
  rw [harmonic_eq_sum_Icc, H]
  push_cast
  have : Icc 1 j = Ioc 0 j := by ext x; simp only [mem_Icc, mem_Ioc]; omega
  rw [this]
  simp [one_div]

lemma sum_Ioc_eq (A B : ℕ) (h : A ≤ B) : ∑ k ∈ Ioc A B, (1 : ℝ) / k = H B - H A := by
  rw [H, H, ← sum_Ioc_consecutive _ (Nat.zero_le A) h]
  ring

lemma div_tendsto (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ => ((n / d : ℕ) : ℝ) / n) atTop (𝓝 (1 / d)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hlo : Tendsto (fun n : ℕ => 1 / (d : ℝ) - 1 / n) atTop (𝓝 (1 / d)) := by
    simpa using (tendsto_const_nhds (x := 1 / (d : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := Nat.lt_div_mul_add (a := n) (b := d) (by omega)
    have h2 : (n : ℝ) < ((n / d : ℕ) : ℝ) * d + d := by exact_mod_cast h1
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', div_sub_div _ _ hd0.ne' hn0.ne', div_le_div_iff₀ (by positivity) hn0]
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_div_iff₀ hn0 hd0, one_mul]
    have := Nat.div_mul_le_self n d
    have : ((n / d : ℕ) : ℝ) * d ≤ n := by exact_mod_cast this
    linarith

lemma S_tendsto (m : ℕ) (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ => ∑ k ∈ (Icc 1 n).filter (fun k => n / k = m), (1 : ℝ) / k) atTop
      (𝓝 (Real.log (1 + 1 / (m : ℝ)))) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hB := Real.tendsto_harmonic_sub_log.comp (Nat.tendsto_div_const_atTop (n := m) (by omega))
  have hA := Real.tendsto_harmonic_sub_log.comp (Nat.tendsto_div_const_atTop (n := m + 1) (by omega))
  have hlB := ((Real.continuousAt_log (by positivity : (1 / (m : ℝ)) ≠ 0)).tendsto).comp (div_tendsto m hm)
  have hlA := ((Real.continuousAt_log (by positivity : (1 / ((m + 1 : ℕ) : ℝ)) ≠ 0)).tendsto).comp
    (div_tendsto (m + 1) (by omega))
  have hsum := (hB.sub hA).add (hlB.sub hlA)
  have hval : Real.eulerMascheroniConstant - Real.eulerMascheroniConstant +
      (Real.log (1 / (m : ℝ)) - Real.log (1 / ((m + 1 : ℕ) : ℝ))) = Real.log (1 + 1 / (m : ℝ)) := by
    rw [sub_self, zero_add, ← Real.log_div (by positivity) (by positivity)]
    congr 1
    push_cast
    field_simp
  rw [hval] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (m + 1)] with n hn
  have hn0' : 0 < n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn0'
  have hBpos : 0 < n / m := Nat.div_pos (by omega) (by omega)
  have hApos : 0 < n / (m + 1) := Nat.div_pos (by omega) (by omega)
  have hBr : (0 : ℝ) < ((n / m : ℕ) : ℝ) := by exact_mod_cast hBpos
  have hAr : (0 : ℝ) < ((n / (m + 1) : ℕ) : ℝ) := by exact_mod_cast hApos
  simp only [Function.comp]
  rw [filter_eq n m hm, sum_Ioc_eq _ _ (Nat.div_le_div_left (by omega) (by omega)), H_eq, H_eq,
    Real.log_div hBr.ne' hn0.ne', Real.log_div hAr.ne' hn0.ne']
  ring

lemma F_tendsto (m : ℕ) : Tendsto (fun n => F n m) atTop (𝓝 (G m)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : ∀ n, F n 0 = 0 := by
      intro n
      unfold F
      rw [filter_false_of_mem, sum_empty, zero_div]
      intro k hk
      rw [mem_Icc] at hk
      exact (Nat.div_pos hk.2 (by omega)).ne'
    simp only [this, G, Nat.cast_zero, div_zero, add_zero, Real.log_one, zero_div]
    exact tendsto_const_nhds
  · exact (S_tendsto m hm).div_const _

lemma F_bound (n m : ℕ) : ‖F n m‖ ≤ 2 / (m.factorial : ℝ) := by
  have hF0 : 0 ≤ F n m := by
    unfold F; apply div_nonneg (sum_nonneg (fun k _ => by positivity)) (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg hF0]
  unfold F
  rw [div_le_div_iff_of_pos_right (by positivity)]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [filter_false_of_mem, sum_empty]
    · norm_num
    · intro k hk
      rw [mem_Icc] at hk
      exact (Nat.div_pos hk.2 (by omega)).ne'
  rw [filter_eq n m hm]
  set A := n / (m + 1)
  set B := n / m
  have hle : ∀ k ∈ Ioc A B, (1 : ℝ) / k ≤ 1 / ((A : ℝ) + 1) := by
    intro k hk
    rw [mem_Ioc] at hk
    have : (A : ℝ) + 1 ≤ k := by exact_mod_cast hk.1
    exact one_div_le_one_div_of_le (by positivity) this
  calc ∑ k ∈ Ioc A B, (1 : ℝ) / k ≤ (Ioc A B).card • (1 / ((A : ℝ) + 1)) := sum_le_card_nsmul _ _ _ hle
    _ = ((B - A : ℕ) : ℝ) / ((A : ℝ) + 1) := by rw [Nat.card_Ioc, nsmul_eq_mul]; ring
    _ ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : B * m ≤ n := Nat.div_mul_le_self n m
      have h2 : n < (m + 1) * (A + 1) := Nat.lt_mul_div_succ n (by omega)
      have h3 : B < 2 * (A + 1) := by nlinarith
      have h4 : B - A ≤ 2 * (A + 1) := by omega
      have : ((B - A : ℕ) : ℝ) ≤ ((2 * (A + 1) : ℕ) : ℝ) := by exact_mod_cast h4
      push_cast at this
      linarith

theorem limit : Tendsto (fun n : ℕ => ((a n : ℚ) : ℝ) / (n.factorial : ℝ)) atTop (𝓝 (∑' m, G m)) := by
  simp only [A1]
  apply tendsto_tsum_of_dominated_convergence (bound := fun m => 2 / (m.factorial : ℝ))
  · exact (summable_inv_fact.mul_left 2).congr (fun m => by ring)
  · exact F_tendsto
  · exact Eventually.of_forall (fun n m => F_bound n m)


end OMA.Oeis_a356015Proof

open OMA.Oeis_a356015Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a356015.main := by
  refine ⟨∑' m, G m, c_bounds.1, c_bounds.2, ?_⟩
  have hc : (∑' m, G m) ≠ 0 := by have := c_bounds.1; intro h; rw [h] at this; norm_num at this
  apply Asymptotics.isEquivalent_of_tendsto_one
  have := (limit.div_const (∑' m, G m))
  rw [div_self hc] at this
  refine this.congr (fun n => ?_)
  simp only [Pi.div_apply]
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
