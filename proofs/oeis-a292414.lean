import OMAStatements.S_oeis_a292414

namespace A292414
open PowerSeries Filter Finset Asymptotics
open scoped PowerSeries PowerSeries.WithPiTopology Topology Asymptotics

private lemma min_wt (s : Finset ℕ) : s.card * (s.card + 1) ≤ 2 * ∑ i ∈ s, (i + 1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s hi ih =>
    have hni : i ∉ s := fun h => Nat.lt_irrefl _ (hi i h)
    have : s.card ≤ i := by simpa using card_le_card (fun x hx => mem_range.mpr (hi x hx))
    rw [card_insert_of_notMem hni, sum_insert hni]; nlinarith

private lemma wt_range (k : ℕ) : 2 * ∑ i ∈ range k, (i + 1) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ]; nlinarith

private lemma a_eq (n : ℕ) :
    OMA.S_oeis_a292414.a n = ∑ s ∈ (range n).powerset, if n = ∑ i ∈ s, (i + 1) then 2 ^ (n * s.card) else 0 := by
  have hmul : Multipliable (fun i : ℕ => (1 + C (2 ^ n : ℕ) * X ^ (i + 1) : ℕ⟦X⟧)) := by
    apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop b] with i hi
    exact lt_of_lt_of_le (show (b : ℕ∞) < (i + 1 : ℕ) by exact_mod_cast Nat.lt_succ_of_le hi)
      (le_trans (le_trans (order_X_pow (i + 1) : order ((X : ℕ⟦X⟧) ^ (i + 1)) = _).ge le_add_self) (le_order_mul _ _))
  have hstab : ∀ N, n ≤ N → coeff n (∏ i ∈ range N, (1 + C (2 ^ n : ℕ) * X ^ (i + 1) : ℕ⟦X⟧)) =
      coeff n (∏ i ∈ range n, (1 + C (2 ^ n : ℕ) * X ^ (i + 1) : ℕ⟦X⟧)) := fun N h => by
    induction N, h using Nat.le_induction with
    | base => rfl
    | succ N h ih =>
      rw [prod_range_succ, mul_add, mul_one, map_add, ← mul_assoc, coeff_mul_X_pow',
        if_neg (by omega), add_zero]; exact ih
  have ha : OMA.S_oeis_a292414.a n = coeff n (∏ i ∈ range n, (1 + C (2 ^ n : ℕ) * X ^ (i + 1) : ℕ⟦X⟧)) :=
    tendsto_nhds_unique
      ((WithPiTopology.continuous_coeff ℕ n).continuousAt.tendsto.comp hmul.hasProd.tendsto_prod_nat)
      (tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop n] with N hN using (hstab N hN).symm))
  rw [ha, prod_one_add, map_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_mul_distrib, prod_const, prod_pow_eq_pow_sum, ← map_pow, coeff_C_mul_X_pow, ← pow_mul]

theorem solve : type_of% @OMA.S_oeis_a292414.main := by
  refine isEquivalent_of_tendsto_one ?_
  let e : ℕ → ℝ := fun n => 2 / Real.sqrt (2 * n)
  have he : Tendsto e atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0 : ℝ) < 2 by norm_num)))
    simpa [e, div_eq_mul_inv, Function.comp_def] using h.const_mul 2
  have hb (n : ℕ) (hn : 2 ≤ n) :
      1 - e n ≤ Real.log (OMA.S_oeis_a292414.a n) / (Real.sqrt 2 * Real.log 2 * (n : ℝ) ^ (3 / 2 : ℝ)) ∧
      Real.log (OMA.S_oeis_a292414.a n) / (Real.sqrt 2 * Real.log 2 * (n : ℝ) ^ (3 / 2 : ℝ)) ≤ 1 + e n := by
    let m := (2 * n).sqrt
    have hm : 2 ≤ m := Nat.le_sqrt.mpr (by omega)
    have hlo := Nat.sqrt_le' (2 * n)
    have hlo_a : 2 ^ (n * (m - 1)) ≤ OMA.S_oeis_a292414.a n := by
      have hw := wt_range (m - 2)
      let w := ∑ i ∈ range (m - 2), (i + 1)
      have hle : w + (m - 1) ≤ n := by
        have : 2 * w = (m - 2) * (m - 1) := by rw [show m - 1 = m - 2 + 1 by omega]; exact hw
        nlinarith [show m - 2 + 2 = m by omega, Nat.sub_le m 1, show m * m ≤ 2 * n by simpa [sq] using hlo]
      let j := n - w - 1
      have hj : j ∉ range (m - 2) := by simp [j]; omega
      have hs : insert j (range (m - 2)) ∈ (range n).powerset :=
        mem_powerset.mpr (insert_subset (mem_range.mpr (by omega)) (range_mono (by omega)))
      have hwt : ∑ i ∈ insert j (range (m - 2)), (i + 1) = n := by rw [sum_insert hj]; dsimp [j, w]; omega
      have hcard : (insert j (range (m - 2))).card = m - 1 := by simp [hj]; omega
      rw [a_eq]
      simpa [hwt, hcard] using Finset.single_le_sum (f := fun u : Finset ℕ =>
        if n = ∑ i ∈ u, (i + 1) then 2 ^ (n * u.card) else 0) (fun _ _ => Nat.zero_le _) hs
    have hhi_a : OMA.S_oeis_a292414.a n ≤ 2 ^ (n * (m + 1)) := by
      rw [a_eq]
      calc _ ≤ ∑ _s ∈ (range n).powerset, 2 ^ (n * m) := sum_le_sum fun s _ => by
            split_ifs with he
            · exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.le_sqrt.mpr (by linarith [min_wt s])))
            · exact Nat.zero_le _
        _ = 2 ^ (n * (m + 1)) := by
            simp only [sum_const, card_powerset, card_range, nsmul_eq_mul, Nat.cast_id]
            rw [← pow_add]; congr 1; ring
    have hmle : (m : ℝ) ≤ Real.sqrt (2 * n) := (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hlo)
    have hmlt : Real.sqrt (2 * n) < (m : ℝ) + 1 := (Real.sqrt_lt' (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_sqrt' (2 * n))
    have hL : (2 : ℝ) ^ (n * (m - 1)) ≤ OMA.S_oeis_a292414.a n := by exact_mod_cast hlo_a
    have hU : (OMA.S_oeis_a292414.a n : ℝ) ≤ (2 : ℝ) ^ (n * (m + 1)) := by exact_mod_cast hhi_a
    have hl' := Real.log_le_log (by positivity) hL
    have hu' := Real.log_le_log (lt_of_lt_of_le (by positivity) hL) hU
    rw [Real.log_pow] at hl' hu'
    simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, Nat.cast_add] at hl' hu'
    have hpos : (0 : ℝ) < n := by positivity
    have hs : 0 < Real.sqrt (2 * n) := Real.sqrt_pos.mpr (by positivity)
    have hg : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hmain : Real.sqrt 2 * Real.log 2 * (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt (2 * n) * Real.log 2 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
        ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]; ring
    rw [hmain, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    have h1 : (1 - e n) * (n * Real.sqrt (2 * n) * Real.log 2) = n * (Real.sqrt (2 * n) - 2) * Real.log 2 := by
      dsimp [e]; field_simp [hs.ne']
    have h2 : (1 + e n) * (n * Real.sqrt (2 * n) * Real.log 2) = n * (Real.sqrt (2 * n) + 2) * Real.log 2 := by
      dsimp [e]; field_simp [hs.ne']
    exact ⟨by rw [h1]; exact le_trans (by nlinarith) hl', by rw [h2]; exact le_trans hu' (by nlinarith)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub he)
    (by simpa using tendsto_const_nhds.add he) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn using (hb n hn).1
  · filter_upwards [eventually_ge_atTop 2] with n hn using (hb n hn).2

end A292414

theorem OMA.solution : type_of% @OMA.S_oeis_a292414.main := A292414.solve
