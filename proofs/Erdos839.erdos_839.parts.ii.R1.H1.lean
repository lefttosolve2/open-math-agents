import OMAReductions.R_Erdos839_erdos_839_parts_ii_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos839_erdos_839_parts_ii_R1.H1 := by
  intro h a ha1 hmono hfree
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℕ, ∀ n, S n = ∑ l ∈ Finset.range n, a l := ⟨_, fun _ => rfl⟩
  have hS0 : S 0 = 0 := by rw [hS]; simp
  have hSs : ∀ n, S (n + 1) = S n + a n := by
    intro n; rw [hS, hS, Finset.sum_range_succ]
  have hd : ∀ n, S (n + 1) - S n = a n := by intro n; rw [hSs]; omega
  have hblock : ∀ j k, j ≤ k → S k = S j + ∑ l ∈ Finset.Ico j k, a l := by
    intro j k hjk
    rw [hS, hS, Finset.sum_range_add_sum_Ico _ hjk]
  have h1 : ∀ n, S n < S (n + 1) := by
    intro n; rw [hSs]; have := ha1 n; omega
  have h2 : ∀ n, S (n + 1) - S n < S (n + 2) - S (n + 1) := by
    intro n; rw [hd, hd]; exact hmono (Nat.lt_succ_self n)
  have h3 : ∀ i j k : ℕ, j < k → k ≤ i → S (i + 1) + S j ≠ S i + S k := by
    intro i j k hjk hki heq
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    apply hfree i j k' (by omega) (by omega)
    have hb := hblock j (k' + 1) (by omega)
    have hIcc : Finset.Icc j k' = Finset.Ico j (k' + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc]
    have := hSs i
    omega
  have key := h S hS0 h1 h2 h3
  simp only [hd] at key
  have himg : ∀ (N : ℕ) [DecidablePred (fun k => k ∈ Set.range a)],
      (Finset.Iic N).filter (fun k => k ∈ Set.range a)
        = ((Finset.range (N + 1)).filter (fun i => a i ≤ N)).image a := by
    intro N _
    ext k
    simp only [Finset.mem_filter, Finset.mem_Iic, Set.mem_range, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨hk, i, rfl⟩
      have := hmono.le_apply (x := i)
      exact ⟨i, ⟨by omega, hk⟩, rfl⟩
    · rintro ⟨i, ⟨_, hi⟩, rfl⟩
      exact ⟨hi, i, rfl⟩
  unfold Set.HasLogDensity
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (ε * Real.log 2))
  have hmpos : (0 : ℝ) < m := lt_trans (by positivity) hm
  obtain ⟨N₀, hN₀⟩ := key m (by exact_mod_cast hmpos)
  refine ⟨max N₀ 2, fun n hn => ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hk := hN₀ n hn0
  have hk' : (m : ℝ) * (∑ i ∈ (Finset.range (n + 1)).filter (fun i => a i ≤ n),
      (1 : ℝ) / (a i : ℝ)) ≤ (Nat.log 2 n : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr hk
    push_cast at this
    exact this
  have hlogn : (0 : ℝ) < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  have hnl : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
    have := Real.natLog_le_logb n 2
    simpa [Real.logb] using this
  rw [← Finset.sum_div, himg, Finset.sum_image (fun x _ y _ hxy => hmono.injective hxy)]
  have hT0 : 0 ≤ ∑ i ∈ (Finset.range (n + 1)).filter (fun i => a i ≤ n), ((a i : ℕ) : ℝ)⁻¹ :=
    Finset.sum_nonneg (fun i _ => by positivity)
  have hk2 : (m : ℝ) * (∑ i ∈ (Finset.range (n + 1)).filter (fun i => a i ≤ n),
      ((a i : ℕ) : ℝ)⁻¹) ≤ Real.log n / Real.log 2 := by
    refine le_trans ?_ hnl
    simpa [one_div] using hk'
  generalize (∑ i ∈ (Finset.range (n + 1)).filter (fun i => a i ≤ n), ((a i : ℕ) : ℝ)⁻¹) = T
    at hT0 hk2 ⊢
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hT0 hlogn.le), div_lt_iff₀ hlogn]
  have h1' : 1 < m * (ε * Real.log 2) := by
    rwa [div_lt_iff₀ (by positivity)] at hm
  have h5 : m * T * Real.log 2 ≤ Real.log n := by rwa [le_div_iff₀ hl2] at hk2
  rcases hT0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · calc T < T * (m * (ε * Real.log 2)) := by nlinarith
      _ = ε * (m * T * Real.log 2) := by ring
      _ ≤ ε * Real.log n := by gcongr
