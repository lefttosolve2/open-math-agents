import OMAStatements.S_erdos_335

namespace OMA.X_erdos_335

open OMA.S_erdos_335 Set Filter
open scoped Topology

def modSet (rs : Finset ℕ) : Set ℕ := {n | n % 5 ∈ rs}

theorem ncard_eq_count (rs : Finset ℕ) (n : ℕ) :
    (modSet rs ∩ Iio n).ncard = Nat.count (fun t => t % 5 ∈ rs) n := by
  rw [Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset]
  congr 1
  ext t
  simp [modSet, and_comm]

theorem count_shift (rs : Finset ℕ) (k m : ℕ) :
    Nat.count (fun t => (5 * k + t) % 5 ∈ rs) m =
      Nat.count (fun t => t % 5 ∈ rs) m := by
  simp only [Nat.count_eq_card_filter_range]
  congr 1
  ext t
  simp [Nat.add_mod]

theorem count_blocks (rs : Finset ℕ) (k : ℕ) :
    Nat.count (fun t => t % 5 ∈ rs) (5 * k) =
      Nat.count (fun t => t % 5 ∈ rs) 5 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.count_add, count_shift, ih, Nat.mul_succ]

/-- Each block of five contributes the same count, with one final partial block. -/
theorem count_with_remainder (rs : Finset ℕ) (n : ℕ) :
    Nat.count (fun t => t % 5 ∈ rs) n =
      Nat.count (fun t => t % 5 ∈ rs) 5 * (n / 5) +
        Nat.count (fun t => t % 5 ∈ rs) (n % 5) := by
  conv_lhs => rw [show n = 5 * (n / 5) + n % 5 by omega]
  rw [Nat.count_add, count_shift, count_blocks]

theorem div_by_five_ratio :
    Tendsto (fun n : ℕ => ((n / 5 : ℕ) : ℝ) / n) atTop (𝓝 (1 / 5 : ℝ)) := by
  have hm := tendsto_mod_div_atTop_nhds_zero_nat (m := 5) (by decide)
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hm).div_const (5 : ℝ)
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hrel : 5 * ((n / 5 : ℕ) : ℝ) + ((n % 5 : ℕ) : ℝ) = n := by
    exact_mod_cast (show 5 * (n / 5) + n % 5 = n by omega)
  field_simp
  linarith

theorem modSet_density (rs : Finset ℕ) :
    HasDensity (modSet rs) ((Nat.count (fun t => t % 5 ∈ rs) 5 : ℝ) / 5) := by
  unfold HasDensity
  simp only [ncard_eq_count]
  have hcount :
      (fun n : ℕ => (Nat.count (fun t => t % 5 ∈ rs) n : ℝ) / n) =
        (fun n : ℕ => (Nat.count (fun t => t % 5 ∈ rs) 5 : ℝ) *
          (((n / 5 : ℕ) : ℝ) / n) + (Nat.count (fun t => t % 5 ∈ rs) (n % 5) : ℝ) / n) := by
    funext n
    rw [count_with_remainder rs n, Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc]
  rw [hcount]
  have hrem : Tendsto (fun n : ℕ => (Nat.count (fun t => t % 5 ∈ rs) (n % 5) : ℝ) / n)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_mod_div_atTop_nhds_zero_nat (m := 5) (by decide)) (fun n => by positivity) ?_
    intro n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact Nat.cast_le.mpr (Nat.count_le (fun t => t % 5 ∈ rs) (n := n % 5))
  simpa [div_eq_mul_inv, mul_assoc] using
    (div_by_five_ratio.const_mul (Nat.count (fun t => t % 5 ∈ rs) 5 : ℝ)).add hrem

theorem A_eq : A = modSet ({0, 1} : Finset ℕ) := by
  ext n
  simp [A, modSet]

theorem B_eq : B = modSet ({0, 2} : Finset ℕ) := by
  ext n
  simp [B, modSet]

theorem sum_eq : Set.image2 (· + ·) A B = modSet ({0, 1, 2, 3} : Finset ℕ) := by
  ext n
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    simp only [A, B, mem_ofPred_eq] at ha hb
    simp only [modSet, mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton]
    rw [Nat.add_mod]
    rcases ha with (ha | ha) <;> rcases hb with (hb | hb) <;> simp [ha, hb]
  · intro hn
    simp only [modSet, mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton] at hn
    have hz : (0 : ℕ) ∈ B := by simp [B]
    have ht : (2 : ℕ) ∈ B := by simp [B]
    rcases hn with h | h | h | h
    · exact ⟨n, Or.inl h, 0, hz, by simp⟩
    · exact ⟨n, Or.inr h, 0, hz, by simp⟩
    · exact ⟨n - 2, Or.inl (by omega), 2, ht, by change n - 2 + 2 = n; omega⟩
    · exact ⟨n - 2, Or.inr (by omega), 2, ht, by change n - 2 + 2 = n; omega⟩

theorem results :
    HasDensity A (2 / 5) ∧ HasDensity B (2 / 5) ∧
      HasDensity (Set.image2 (· + ·) A B) (2 / 5 + 2 / 5) := by
  rw [A_eq, B_eq]
  constructor
  · have h := modSet_density ({0, 1} : Finset ℕ)
    have hn : Nat.count (fun t => t % 5 ∈ ({0, 1} : Finset ℕ)) 5 = 2 := by decide
    simpa only [hn, Nat.cast_ofNat] using h
  · constructor
    · have h := modSet_density ({0, 2} : Finset ℕ)
      have hn : Nat.count (fun t => t % 5 ∈ ({0, 2} : Finset ℕ)) 5 = 2 := by decide
      simpa only [hn, Nat.cast_ofNat] using h
    · rw [← A_eq, ← B_eq, sum_eq]
      have h := modSet_density ({0, 1, 2, 3} : Finset ℕ)
      have hn : Nat.count (fun t => t % 5 ∈ ({0, 1, 2, 3} : Finset ℕ)) 5 = 4 := by decide
      rw [hn] at h
      convert h using 1
      norm_num

end OMA.X_erdos_335

theorem OMA.solution : type_of% @OMA.S_erdos_335.main := by
  exact OMA.X_erdos_335.results
