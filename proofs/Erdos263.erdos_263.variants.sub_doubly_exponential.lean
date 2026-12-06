import FormalConjectures.ErdosProblems.«263»

open Filter Topology

theorem OMA.solution : type_of% @Erdos263.erdos_263.variants.sub_doubly_exponential := by
  rintro a ha' ha'' ha''' ⟨hpos, -, hirr⟩
  let A (n : ℕ) : ℝ := a n
  have hA1 n : 1 ≤ A n := Nat.one_le_cast.2 (hpos n)
  have hA0 n : 0 < A n := by linarith [hA1 n]
  let t n : ℝ := ∑' k, 1 / A (k + n)
  have ht_step n : t n = 1 / A n + t (n + 1) := by
    simpa [t, add_assoc, add_comm 1] using ((summable_nat_add_iff n).2 ha'').tsum_eq_zero_add
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ha'''.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  let S : ℝ := ∑ k ∈ Finset.range N, 1 / A k
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show S + t N < S + t N + 1 / A N by linarith [one_div_pos.2 (hA0 N)])
  let bf n (x : ℝ) : ℕ := if n < N then a n else ⌈1 / (x - t (n + 1))⌉₊
  let R : ℕ → ℝ := Nat.rec (q : ℝ) fun k x => x - 1 / (bf k x : ℝ)
  let b n : ℕ := bf n (R n)
  let e n : ℝ := R n - t n
  have hpartial n : ∑ k ∈ Finset.range n, 1 / (b k : ℝ) = (q : ℝ) - R n := by
    induction n with
    | zero => simp [R]
    | succ n ih => rw [Finset.sum_range_succ, ih]; change _ = (q : ℝ) - (R n - 1 / (b n : ℝ)); ring
  have hbefore n (hn : n ≤ N) : R n = (q : ℝ) - ∑ k ∈ Finset.range n, 1 / A k := by
    induction n with
    | zero => simp [R]
    | succ n ih =>
      change R n - 1 / (bf n (R n) : ℝ) = _
      rw [show bf n (R n) = a n from if_pos (by omega), ih (by omega), Finset.sum_range_succ]; ring
  have hinv (m : ℕ) : 0 ≤ e (N + m) ∧ e (N + m) ≤ 1 / A (N + m) ∧
      (1 ≤ m → e (N + m) ≤ 4 / A (N + m - 1) ^ 2) := by
    induction m with
    | zero => exact ⟨by dsimp [e]; rw [hbefore N le_rfl]; linarith, by dsimp [e]; rw [hbefore N le_rfl]; linarith, by omega⟩
    | succ m ih =>
      set n := N + m; set D := R n - t (n + 1)
      have hD : D = e n + 1 / A n := by dsimp [D, e]; rw [ht_step n]; ring
      have hDpos : 0 < D := by linarith [ih.1, one_div_pos.2 (hA0 n)]
      have h1 : 1 / D ≤ (⌈1 / D⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈1 / D⌉₊ : ℝ) < 1 / D + 1 := Nat.ceil_lt_add_one (by positivity)
      have hc : (0 : ℝ) < ⌈1 / D⌉₊ := lt_of_lt_of_le (by positivity) h1
      have h1' : 1 ≤ (⌈1 / D⌉₊ : ℝ) * D := (div_le_iff₀ hDpos).1 h1
      have h2' : (⌈1 / D⌉₊ : ℝ) * D < 1 + D := by have := mul_lt_mul_of_pos_right h2 hDpos; field_simp at this; linarith
      have he' : e (n + 1) = D - 1 / (⌈1 / D⌉₊ : ℝ) := by
        change (R n - 1 / (bf n (R n) : ℝ)) - t (n + 1) = _; rw [show bf n (R n) = ⌈1 / D⌉₊ from if_neg (by omega)]; ring
      have hc1 : 0 ≤ e (n + 1) := by rw [he', sub_nonneg, div_le_iff₀ hc]; linarith
      have hc2 : e (n + 1) ≤ D ^ 2 := by
        rw [he', sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hc]; nlinarith
      have hsq : D ^ 2 ≤ 4 / A n ^ 2 := by
        simpa [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using pow_le_pow_left₀ hDpos.le (show D ≤ 2 / A n by linarith [ih.2.1, hD, show 1 / A n + 1 / A n = 2 / A n by ring]) 2
      have hgrow : 4 / A n ^ 2 ≤ 1 / A (n + 1) := by
        have := (div_le_iff₀ (pow_pos (hA0 n) 2)).1 (hN n (by omega))
        rw [div_le_div_iff₀ (pow_pos (hA0 n) 2) (hA0 _)]; linarith
      rw [show N + (m + 1) = n + 1 by omega]
      exact ⟨hc1, by linarith, fun _ => by rw [show n + 1 - 1 = n by omega]; linarith⟩
  have htail (n : ℕ) (hn : N ≤ n) : 0 ≤ e n ∧ 0 < R n - t (n + 1) ∧ (b n : ℝ) = ⌈1 / (R n - t (n + 1))⌉₊ := by
    obtain ⟨m, rfl⟩ : ∃ m, n = N + m := ⟨n - N, by omega⟩
    have he := (hinv m).1
    exact ⟨he, by dsimp [e] at he; rw [ht_step] at he; linarith [one_div_pos.2 (hA0 (N + m))],
      by simp [b, bf, show ¬ N + m < N by omega]⟩
  have hbpos n : b n > 0 := by
    by_cases hn : n < N
    · simpa [b, bf, hn] using hpos n
    · have := htail n (by omega); exact_mod_cast (by rw [this.2.2]; exact_mod_cast Nat.ceil_pos.2 (one_div_pos.2 this.2.1) : (0 : ℝ) < b n)
  have hAe : Tendsto (fun m => A (m + (N + 1)) * e (m + (N + 1))) atTop (𝓝 0) := by
    have hup : Tendsto (fun m => 4 * (A (N + m + 1) / A (N + m) ^ 2)) atTop (𝓝 0) := by
      simpa [Function.comp, add_comm] using (ha'''.comp (tendsto_add_atTop_nat N)).const_mul 4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hup.congr fun m => by rw [show N + m + 1 = m + (N + 1) by omega])
      (fun m => mul_nonneg (hA0 _).le (htail (m + (N + 1)) (by omega)).1) fun m => ?_
    have h3 := (hinv (m + 1)).2.2 (by omega)
    rw [show N + (m + 1) = m + (N + 1) by omega, show m + (N + 1) - 1 = N + m by omega] at h3
    calc _ ≤ A (m + (N + 1)) * (4 / A (N + m) ^ 2) := mul_le_mul_of_nonneg_left h3 (hA0 _).le
      _ = _ := by ring
  have hratio : Tendsto (fun n => (a n : ℝ) / (b n : ℝ)) atTop (𝓝 1) := by
    rw [← tendsto_add_atTop_iff_nat (N + 1)]
    have hAtop : Tendsto (fun m => A (m + (N + 1))) atTop atTop :=
      (tendsto_atTop_mono (fun n => Nat.cast_le.2 (ha'.le_apply (x := n))) tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat _)
    have hlow : Tendsto (fun m => A (m + (N + 1)) / (A (m + (N + 1)) + 1)) atTop (𝓝 1) := by
      have h2 := tendsto_const_nhds (x := (1 : ℝ)).sub (tendsto_atTop_add_const_right _ 1 hAtop).inv_tendsto_atTop
      rw [sub_zero] at h2; exact h2.congr fun m => by have := hA0 (m + (N + 1)); simp only [Pi.inv_apply]; field_simp; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow (by simpa using tendsto_const_nhds (x := (1 : ℝ)).add hAe)
      (fun m => ?_) fun m => ?_ <;> (
      set n := m + (N + 1); obtain ⟨he, hDpos, hbn⟩ := htail n (by omega)
      have hD : R n - t (n + 1) = e n + 1 / A n := by dsimp [e]; rw [ht_step n]; ring
      have hbp : (0 : ℝ) < b n := by exact_mod_cast hbpos n)
    · have hinvD : 1 / (R n - t (n + 1)) ≤ A n := by rw [div_le_iff₀ hDpos, hD, mul_add, mul_one_div_cancel (hA0 n).ne']; nlinarith [hA0 n]
      have hblt : (b n : ℝ) < A n + 1 := by rw [hbn]; linarith [Nat.ceil_lt_add_one (show 0 ≤ 1 / (R n - t (n + 1)) by positivity)]
      rw [div_le_div_iff₀ (by linarith [hA0 n]) hbp]; exact mul_le_mul_of_nonneg_left hblt.le (hA0 n).le
    · have hbge : 1 ≤ (R n - t (n + 1)) * b n := by rw [mul_comm, ← div_le_iff₀ hDpos, hbn]; exact Nat.le_ceil _
      rw [div_le_iff₀ hbp]
      have hAD : A n * (R n - t (n + 1)) = 1 + A n * e n := by rw [hD, mul_add, mul_one_div_cancel (hA0 n).ne', add_comm]
      nlinarith [hA0 n]
  have hR_lim : Tendsto R atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat (N + 1)]
    have he0 : Tendsto (fun m => e (m + (N + 1))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hAe
        (fun m => (htail (m + (N + 1)) (by omega)).1) fun m => le_mul_of_one_le_left (htail (m + (N + 1)) (by omega)).1 (hA1 _)
    simpa [e, t, one_div] using he0.add ((tendsto_sum_nat_add fun k => 1 / A k).comp (tendsto_add_atTop_nat (N + 1)))
  have hsum : HasSum (fun n => 1 / (b n : ℝ)) q := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun _ => by positivity]
    simpa only [hpartial, sub_zero] using (tendsto_const_nhds (x := (q : ℝ))).sub hR_lim
  exact q.not_irrational (hsum.tsum_eq ▸ hirr b ⟨hbpos, hratio⟩)
