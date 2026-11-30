import OMAReductions.R_Erdos357_erdos_357_parts_i_R2

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos357_erdos_357_parts_i_R2.H1 := by
  unfold OMA.R_Erdos357_erdos_357_parts_i_R2.H1
  intro hH
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨M', hM'⟩ := exists_nat_one_div_lt hc
  obtain ⟨N₀, hN⟩ := hH (M' + 1) (by omega)
  filter_upwards [eventually_ge_atTop N₀] with n hn
  have hbound : ∀ k ∈ {k : ℕ | ∃ a : Fin k → ℤ, Set.range a ⊆ Set.Icc 1 (n : ℤ) ∧ StrictMono a ∧
      Erdos357.HasDistinctSums a}, (M' + 1) * k ≤ n := by
    rintro k ⟨a, hrange, hmono, hdist⟩
    by_contra hlt
    push_neg at hlt
    have hpos : ∀ i, 1 ≤ a i ∧ a i ≤ (n : ℤ) := fun i => hrange ⟨i, rfl⟩
    have hb : ∀ i, (((a i).toNat : ℕ) : ℤ) = a i := fun i => Int.toNat_of_nonneg (by linarith [(hpos i).1])
    have hbmono : StrictMono (fun i => (a i).toNat) := by
      intro i j hij
      have := hmono hij
      have h1 := hb i
      have h2 := hb j
      show (a i).toNat < (a j).toNat
      omega
    have hbrange : ∀ i, 1 ≤ (a i).toNat ∧ (a i).toNat ≤ n := by
      intro i
      have := hpos i
      have := hb i
      omega
    obtain ⟨u₁, v₁, u₂, v₂, h1, h2, hne, hsum⟩ := hN n hn k hlt (fun i => (a i).toNat) hbmono hbrange
    have hsumZ : ∑ x ∈ Finset.Icc u₁ v₁, a x = ∑ x ∈ Finset.Icc u₂ v₂, a x := by
      have := congrArg (fun z : ℕ => (z : ℤ)) hsum
      push_cast at this
      simpa [hb] using this
    have hoc : ∀ u v : Fin k, (Finset.Icc u v) ∈ {J : Finset (Fin k) | (J : Set (Fin k)).OrdConnected} := by
      intro u v
      show ((Finset.Icc u v : Finset (Fin k)) : Set (Fin k)).OrdConnected
      rw [Finset.coe_Icc]
      exact Set.ordConnected_Icc
    have heq : Finset.Icc u₁ v₁ = Finset.Icc u₂ v₂ := hdist (hoc u₁ v₁) (hoc u₂ v₂) hsumZ
    have m1 : u₁ ∈ Finset.Icc u₂ v₂ := by rw [← heq]; exact Finset.mem_Icc.mpr ⟨le_rfl, h1⟩
    have m2 : u₂ ∈ Finset.Icc u₁ v₁ := by rw [heq]; exact Finset.mem_Icc.mpr ⟨le_rfl, h2⟩
    have m3 : v₁ ∈ Finset.Icc u₂ v₂ := by rw [← heq]; exact Finset.mem_Icc.mpr ⟨h1, le_rfl⟩
    have m4 : v₂ ∈ Finset.Icc u₁ v₁ := by rw [heq]; exact Finset.mem_Icc.mpr ⟨h2, le_rfl⟩
    rw [Finset.mem_Icc] at m1 m2 m3 m4
    rcases hne with h | h
    · exact h (le_antisymm m2.1 m1.1)
    · exact h (le_antisymm m3.2 m4.2)
  have hf : Erdos357.f n ≤ n / (M' + 1) := by
    unfold Erdos357.f
    apply csSup_le'
    intro k hk
    rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
    exact hbound k hk
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have h1 : (Erdos357.f n : ℝ) ≤ ((n / (M' + 1) : ℕ) : ℝ) := by exact_mod_cast hf
  have h2 : ((n / (M' + 1) : ℕ) : ℝ) ≤ (n : ℝ) / ((M' + 1 : ℕ) : ℝ) := Nat.cast_div_le
  have h3 : (n : ℝ) / ((M' + 1 : ℕ) : ℝ) ≤ c * n := by
    rw [div_eq_mul_one_div, mul_comm]
    push_cast
    exact mul_le_mul_of_nonneg_right hM'.le (Nat.cast_nonneg n)
  linarith
