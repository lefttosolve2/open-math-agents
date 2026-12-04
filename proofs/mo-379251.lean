import OMAStatements.S_mo_379251
import Mathlib

-- Cauchy estimate by averaging over N-th roots of unity, then letting N grow.

open Filter Topology

namespace MO379251

theorem charsum (N : ℕ) (hN : N ≠ 0) (m : ℕ) :
    ∑ a : Fin N, (Complex.exp (2 * Real.pi * Complex.I / N)) ^ ((a : ℕ) * m) =
      if N ∣ m then (N : ℂ) else 0 := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN
  have e : ∀ a : Fin N, ζ ^ ((a : ℕ) * m) = (ζ ^ m) ^ (a : ℕ) := fun a => by
    rw [← pow_mul, mul_comm]
  simp only [e]
  rw [Fin.sum_univ_eq_sum_range (fun a => (ζ ^ m) ^ a) N]
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd m).mpr h]
    simp
  · have hne : ζ ^ m ≠ 1 := fun h' => h ((hζ.pow_eq_one_iff_dvd m).mp h')
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
      zero_div]

theorem core (d : ℕ) (ρ : Fin d → ℝ) (f : (Fin d → ℂ) → ℂ) (c : (Fin d → ℕ) → ℂ) (M : ℝ)
    (hsum : ∀ z : Fin d → ℂ, (∀ k, ‖z k‖ < ρ k) →
      HasSum (fun i : Fin d → ℕ => c i * ∏ k, z k ^ i k) (f z))
    (hM : ∀ z : Fin d → ℂ, (∀ k, ‖z k‖ < ρ k) → ‖f z‖ ≤ M)
    (r : Fin d → ℝ) (hr0 : ∀ k, 0 < r k) (hr : ∀ k, r k < ρ k) (i : Fin d → ℕ) :
    ‖c i‖ * ∏ k, r k ^ i k ≤ M := by
  set x : (Fin d → ℕ) → ℂ := fun j => c j * ∏ k, ((r k : ℂ)) ^ j k with hxdef
  have hx : Summable x := (hsum (fun k => (r k : ℂ)) (fun k => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr0 k)]; exact hr k)).summable
  have hg : Summable (fun j => ‖x j‖) := summable_norm_iff.mpr hx
  have hxi : ‖x i‖ = ‖c i‖ * ∏ k, r k ^ i k := by
    simp only [hxdef, norm_mul, norm_prod, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    congr 1
    exact Finset.prod_congr rfl fun k _ => by rw [abs_of_pos (hr0 k)]
  set B : ℕ → Finset (Fin d → ℕ) := fun N => Fintype.piFinset fun _ => Finset.range N with hBdef
  have hB : Tendsto B atTop atTop := by
    apply tendsto_atTop_finset_of_monotone
    · intro a b hab j hj
      simp only [hBdef, Fintype.mem_piFinset, Finset.mem_range] at hj ⊢
      exact fun k => lt_of_lt_of_le (hj k) hab
    · intro j
      refine ⟨Finset.univ.sup j + 1, ?_⟩
      simp only [hBdef, Fintype.mem_piFinset, Finset.mem_range]
      exact fun k => Nat.lt_succ_of_le (Finset.le_sup (f := j) (Finset.mem_univ k))
  have htail : Tendsto (fun N => ∑' j : {j // j ∉ B N}, ‖x j‖) atTop (𝓝 0) :=
    (tendsto_tsum_compl_atTop_zero (fun j => ‖x j‖)).comp hB
  have hmain : ∀ N : ℕ, (∀ k, i k < N) → 0 < N →
      ‖x i‖ ≤ M + ∑' j : {j // j ∉ B N}, ‖x j‖ := by
    intro N hN hN0
    have hN0' : N ≠ 0 := hN0.ne'
    set ζ := Complex.exp (2 * Real.pi * Complex.I / N) with hζdef
    have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN0'
    have hζn : ‖ζ‖ = 1 := hζ.norm'_eq_one hN0'
    set z : (Fin d → Fin N) → Fin d → ℂ := fun a k => (r k : ℂ) * ζ ^ (a k : ℕ) with hzdef
    have hz : ∀ a k, ‖z a k‖ < ρ k := by
      intro a k
      simp only [hzdef, norm_mul, norm_pow, hζn, one_pow, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (hr0 k)]
      exact hr k
    set W : (Fin d → Fin N) → ℂ := fun a => ∏ k, ζ ^ ((a k : ℕ) * (N - i k)) with hWdef
    have hW : ∀ a, ‖W a‖ = 1 := by
      intro a; simp [hWdef, norm_prod, norm_pow, hζn]
    set D : (Fin d → ℕ) → ℂ := fun j => ∏ k, (if N ∣ j k + (N - i k) then (N : ℂ) else 0)
      with hDdef
    have hDn : ∀ j, ‖D j‖ ≤ (N : ℝ) ^ d := by
      intro j
      simp only [hDdef, norm_prod]
      calc ∏ k, ‖(if N ∣ j k + (N - i k) then (N : ℂ) else 0)‖ ≤ ∏ _k : Fin d, (N : ℝ) := by
            apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
            intro k _
            split_ifs <;> simp
        _ = (N : ℝ) ^ d := by simp
    -- the averaged sum
    have hbound : ‖∑ a, W a * f (z a)‖ ≤ (N : ℝ) ^ d * M := by
      calc ‖∑ a, W a * f (z a)‖ ≤ ∑ a : Fin d → Fin N, M := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
            rw [norm_mul, hW, one_mul]; exact hM _ (hz a)
        _ = (N : ℝ) ^ d * M := by simp
    have hexp : ∑ a, W a * f (z a) = ∑' j, x j * D j := by
      have h1 : ∀ a, W a * f (z a) = ∑' j, W a * (c j * ∏ k, z a k ^ j k) := by
        intro a; rw [tsum_mul_left, (hsum (z a) (hz a)).tsum_eq]
      simp only [h1]
      rw [← Summable.tsum_finsetSum (fun a _ => ((hsum (z a) (hz a)).summable.mul_left (W a)))]
      congr 1
      funext j
      have h2 : ∀ a : Fin d → Fin N, W a * (c j * ∏ k, z a k ^ j k) =
          x j * ∏ k, ζ ^ ((a k : ℕ) * (j k + (N - i k))) := by
        intro a
        simp only [hWdef, hzdef, hxdef, mul_pow, Finset.prod_mul_distrib, ← pow_mul]
        have : ∏ k, ζ ^ ((a k : ℕ) * (j k + (N - i k))) =
            (∏ k, ζ ^ ((a k : ℕ) * j k)) * ∏ k, ζ ^ ((a k : ℕ) * (N - i k)) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun k _ => by rw [← pow_add, mul_add]
        rw [this]; ring
      simp only [h2, ← Finset.mul_sum]
      congr 1
      have hc : ∀ m, ∑ a : Fin N, ζ ^ ((a : ℕ) * m) = if N ∣ m then (N : ℂ) else 0 :=
        charsum N hN0'
      show _ = ∏ k, (if N ∣ j k + (N - i k) then (N : ℂ) else 0)
      simp only [← hc]
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    set E : (Fin d → ℕ) → ℂ := fun j => if j = i then (N : ℂ) ^ d else 0 with hEdef
    have hiB : i ∈ B N := by simp [hBdef, Fintype.mem_piFinset, hN]
    have hDi : D i = (N : ℂ) ^ d := by
      simp only [hDdef]
      rw [Finset.prod_congr rfl (g := fun _ => (N : ℂ))]
      · simp
      · intro k _
        rw [if_pos]
        rw [Nat.add_sub_cancel' (hN k).le]
    have hD0 : ∀ j ∈ B N, j ≠ i → D j = 0 := by
      intro j hj hji
      obtain ⟨k, hk⟩ : ∃ k, j k ≠ i k := by
        by_contra h
        apply hji
        funext k
        by_contra h'
        exact h ⟨k, h'⟩
      have hjk : j k < N := by
        simp only [hBdef, Fintype.mem_piFinset, Finset.mem_range] at hj
        exact hj k
      apply Finset.prod_eq_zero (Finset.mem_univ k)
      rw [if_neg]
      rintro ⟨q, hq⟩
      have hik := hN k
      have hlt : N * q < N * 2 := by rw [← hq]; omega
      have hq2 : q < 2 := Nat.lt_of_mul_lt_mul_left hlt
      interval_cases q
      · omega
      · omega
    have hpt : ∀ j, ‖x j * (D j - E j)‖ ≤
        Set.indicator {j | j ∉ B N} (fun j => (N : ℝ) ^ d * ‖x j‖) j := by
      intro j
      by_cases hj : j ∈ B N
      · rw [Set.indicator_of_notMem (by simpa using hj)]
        by_cases hji : j = i
        · subst hji; simp [hEdef, hDi]
        · simp [hEdef, hji, hD0 j hj hji]
      · rw [Set.indicator_of_mem (by simpa using hj)]
        have hji : j ≠ i := fun h => hj (h ▸ hiB)
        simp only [hEdef, hji, if_false, sub_zero, norm_mul]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hDn j) (norm_nonneg _)
    have hsD : Summable (fun j => x j * D j) := by
      refine Summable.of_norm_bounded (hg.mul_left ((N : ℝ) ^ d)) (fun j => ?_)
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hDn j) (norm_nonneg _)
    have hsE' : HasSum (fun j => x j * E j) (x i * E i) :=
      hasSum_single i (fun j hj => by simp [hEdef, hj])
    have hsplit : ∑' j, x j * D j = x i * (N : ℂ) ^ d + ∑' j, x j * (D j - E j) := by
      have : ∑' j, x j * (D j - E j) = ∑' j, x j * D j - ∑' j, x j * E j := by
        rw [← Summable.tsum_sub hsD hsE'.summable]
        congr 1; funext j; ring
      rw [this, hsE'.tsum_eq]
      simp [hEdef]
    have herr : ‖∑' j, x j * (D j - E j)‖ ≤ (N : ℝ) ^ d * ∑' j : {j // j ∉ B N}, ‖x j‖ := by
      have hsI : Summable (Set.indicator {j | j ∉ B N} (fun j => (N : ℝ) ^ d * ‖x j‖)) :=
        (hg.mul_left _).indicator _
      have hsN : Summable (fun j => ‖x j * (D j - E j)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hsI
      calc ‖∑' j, x j * (D j - E j)‖ ≤ ∑' j, ‖x j * (D j - E j)‖ := norm_tsum_le_tsum_norm hsN
        _ ≤ ∑' j, Set.indicator {j | j ∉ B N} (fun j => (N : ℝ) ^ d * ‖x j‖) j :=
          Summable.tsum_le_tsum hpt hsN hsI
        _ = (N : ℝ) ^ d * ∑' j : {j // j ∉ B N}, ‖x j‖ := by
          rw [← tsum_subtype, tsum_mul_left]
          rfl
    have key : (N : ℝ) ^ d * ‖x i‖ ≤ (N : ℝ) ^ d * (M + ∑' j : {j // j ∉ B N}, ‖x j‖) := by
      have e1 : (N : ℝ) ^ d * ‖x i‖ = ‖x i * (N : ℂ) ^ d‖ := by
        simp only [norm_mul, norm_pow, Complex.norm_natCast]
        ring
      rw [e1, mul_add]
      have : x i * (N : ℂ) ^ d = (∑ a, W a * f (z a)) - ∑' j, x j * (D j - E j) := by
        rw [hexp, hsplit]; ring
      rw [this]
      exact (norm_sub_le _ _).trans (add_le_add hbound herr)
    have hNpos : (0 : ℝ) < (N : ℝ) ^ d := by positivity
    exact le_of_mul_le_mul_left key hNpos
  have hlim : Tendsto (fun N => M + ∑' j : {j // j ∉ B N}, ‖x j‖) atTop (𝓝 M) := by
    simpa using htail.const_add M
  rw [← hxi]
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (Finset.univ.sup i + 1)] with N hN
  exact hmain N (fun k => lt_of_le_of_lt (Finset.le_sup (f := i) (Finset.mem_univ k)) (by omega))
    (by omega)

end MO379251

open MO379251 in
theorem OMA.solution : type_of% @OMA.S_mo_379251.main := by
  intro d ρ f c M hρ _ hsum hM i
  set P := ∏ k, ρ k ^ i k with hPdef
  have hP : 0 < P := Finset.prod_pos fun k _ => pow_pos (hρ k) _
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (fun k => by simpa using hρ k))
  have hle : ‖c i‖ * P ≤ M := by
    have hcont : Continuous (fun t : ℝ => ‖c i‖ * ∏ k, (t * ρ k) ^ i k) := by fun_prop
    have ht : Tendsto (fun t : ℝ => ‖c i‖ * ∏ k, (t * ρ k) ^ i k) (𝓝[<] 1) (𝓝 (‖c i‖ * P)) := by
      have := hcont.tendsto 1
      simp only [one_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    apply le_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact core d ρ f c M hsum hM (fun k => t * ρ k) (fun k => mul_pos ht.1 (hρ k))
      (fun k => by nlinarith [hρ k, ht.2]) i
  have h1 : ‖c i‖ ≤ P⁻¹ * M := by
    rw [inv_mul_eq_div, le_div_iff₀ hP]; exact hle
  have h2 : (1 : ℝ) ≤ (2 * Real.pi) ^ d := one_le_pow₀ (by linarith [Real.pi_gt_three])
  calc ‖c i‖ ≤ P⁻¹ * M := h1
    _ ≤ (2 * Real.pi) ^ d * (P⁻¹ * M) := le_mul_of_one_le_left (by positivity) h2
    _ = _ := by ring
