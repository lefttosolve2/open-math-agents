import OMAReductions.R_Erdos839_erdos_839_parts_ii_R1

-- Step Erdos839.erdos_839.parts.ii.R1.H1: hypothesis H1 of reduction Erdos839.erdos_839.parts.ii.R1
-- Credit: @shtorin
-- H1 := (∀ S : ℕ → ℕ, S 0 = 0 → (∀ n, S n < S (n + 1)) →       (∀ n, S (n + 1) - S n < S (n + 2) - S (n + 1)) →       (∀ i j k : ℕ, j < k → k ≤ i → S (i + 1) + S j ≠ S i + S k) →       ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →         (m : ℚ) * (∑ i ∈ (Finset.range (N + 1)).filter (fun i => S (i + 1) - S i ≤ N),           (1 : ℚ) / ((S (i + 1) - S i : ℕ) : ℚ)) ≤ (Nat.log 2 N : ℚ)) →   ∀ (a : ℕ → ℕ), (∀ n, 1 ≤ a n) → StrictMono a → Erdos839.SumOfConsecutiveFree a →     Set.HasLogDensity (Set.range a) 0

open Filter Topology

lemma oma839_succ_sub (a : ℕ → ℕ) (n : ℕ) :
    (∑ l ∈ Finset.range (n + 1), a l) - (∑ l ∈ Finset.range n, a l) = a n := by
  rw [Finset.sum_range_succ]; omega

lemma oma839_chord (a : ℕ → ℕ) (ha : Erdos839.SumOfConsecutiveFree a) (i j k : ℕ)
    (hjk : j < k) (hki : k ≤ i) :
    (∑ l ∈ Finset.range (i + 1), a l) + (∑ l ∈ Finset.range j, a l) ≠
      (∑ l ∈ Finset.range i, a l) + (∑ l ∈ Finset.range k, a l) := by
  intro h
  rw [Finset.sum_range_succ] at h
  have hsplit : ∑ l ∈ Finset.range k, a l =
      ∑ l ∈ Finset.range j, a l + ∑ l ∈ Finset.Icc j (k - 1), a l := by
    rw [← Finset.sum_range_add_sum_Ico _ hjk.le]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext x; simp; omega
  exact ha i j (k - 1) (by omega) (by omega) (by omega)

open scoped Classical in
lemma oma839_sum_eq (a : ℕ → ℕ) (ha : StrictMono a) (N : ℕ) :
    (∑ k ∈ Finset.Iic N with k ∈ Set.range a, (k : ℝ)⁻¹) =
      ∑ i ∈ (Finset.range (N + 1)).filter (fun i => a i ≤ N), ((a i : ℝ))⁻¹ := by
  have himg : (Finset.Iic N).filter (fun k => k ∈ Set.range a) =
      ((Finset.range (N + 1)).filter (fun i => a i ≤ N)).image a := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Iic, Set.mem_range, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨hk, i, rfl⟩
      exact ⟨i, ⟨by have h' : i ≤ a i := ha.id_le i; omega, hk⟩, rfl⟩
    · rintro ⟨i, ⟨_, hi⟩, rfl⟩
      exact ⟨hi, i, rfl⟩
  rw [himg, Finset.sum_image (fun x _ y _ h => ha.injective h)]

theorem OMA.solution : OMA.R_Erdos839_erdos_839_parts_ii_R1.H1 := by
  intro hS a ha1 ha hfree
  have hd : ∀ n, (∑ l ∈ Finset.range (n + 1), a l) - (∑ l ∈ Finset.range n, a l) = a n :=
    oma839_succ_sub a
  have key := hS (fun n => ∑ l ∈ Finset.range n, a l) (by simp)
    (fun n => by have h1 := hd n; have h2 := ha1 n; omega)
    (fun n => by simp only [hd]; exact ha (Nat.lt_succ_self _))
    (oma839_chord a hfree)
  simp only [hd] at key
  unfold Set.HasLogDensity
  simp_rw [← Finset.sum_div, oma839_sum_eq a ha]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (ε * Real.log 2))
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < 1 / (ε * Real.log 2) := by positivity
    exact_mod_cast (show (0 : ℝ) < m by linarith)
  obtain ⟨N₀, hN₀⟩ := key m hm1
  refine ⟨max N₀ 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have hq := hN₀ n (le_of_max_le_left hn)
  set T := ∑ i ∈ (Finset.range (n + 1)).filter (fun i => a i ≤ n), ((a i : ℝ))⁻¹ with hT
  have hTR : (m : ℝ) * T ≤ (Nat.log 2 n : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hq
    push_cast at h
    simpa [hT, one_div] using h
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun i _ => by positivity)
  have hlogn : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlogpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  rw [div_lt_iff₀ hlogpos]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have h1 : 1 < (m : ℝ) * (ε * Real.log 2) := by
    rwa [div_lt_iff₀ (by positivity)] at hm
  by_contra hcon
  push_neg at hcon
  have e1 : (m : ℝ) * T * Real.log 2 ≤ Real.log n :=
    le_trans (mul_le_mul_of_nonneg_right hTR hlog2.le) hlogn
  have e2 : (m : ℝ) * (ε * Real.log n) * Real.log 2 ≤ (m : ℝ) * T * Real.log 2 := by
    gcongr
  have e3 : Real.log n < (m : ℝ) * (ε * Real.log 2) * Real.log n := by
    nlinarith
  nlinarith
