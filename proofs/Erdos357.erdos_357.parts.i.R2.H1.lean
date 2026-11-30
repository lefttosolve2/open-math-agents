import OMAReductions.R_Erdos357_erdos_357_parts_i_R2

/-!
# Proof of `OMA.R_Erdos357_erdos_357_parts_i_R2.H1`

Shows that any `a : Fin k → ℤ` with range in `[1, n]` and `StrictMono a` yields
a strictly increasing `a' : Fin k → ℕ` in `[1, n]` (forcing `k ≤ n`), derives
`M * Erdos357.f n ≤ n` from `H2` by showing equal `Finset.Icc` sums violate
`HasDistinctSums`, and concludes `IsLittleO`.
-/

private lemma card_le_of_strictMono_Icc {n k : ℕ} {a : Fin k → ℤ}
    (hrange : Set.range a ⊆ Set.Icc (1 : ℤ) (n : ℤ)) (hmono : StrictMono a) :
    k ≤ n := by
  let b : Fin k → ℕ := fun i => (a i).toNat
  have hb_mem : ∀ i : Fin k, b i ∈ Finset.Icc 1 n := by
    intro i
    have hmem := hrange (Set.mem_range_self i)
    rw [Set.mem_Icc] at hmem
    rw [Finset.mem_Icc]
    dsimp only [b]
    omega
  have hb_inj : Function.Injective b := by
    intro i j hij
    have hi := hrange (Set.mem_range_self i)
    have hj := hrange (Set.mem_range_self j)
    rw [Set.mem_Icc] at hi hj
    dsimp only [b] at hij
    have haeq : a i = a j := by omega
    exact hmono.injective haeq
  have hsub : Finset.univ.image b ⊆ Finset.Icc 1 n := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact hb_mem i
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_fin,
    Nat.card_Icc] at hcard
  omega

theorem OMA.solution : OMA.R_Erdos357_erdos_357_parts_i_R2.H1 := by
  intro hH2
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / c)
  have hM1 : 1 ≤ M := by
    have : (0 : ℝ) < (M : ℝ) := lt_trans (div_pos one_pos hc) hM
    have : 0 < M := by exact_mod_cast this
    omega
  obtain ⟨N₀, hN₀⟩ := hH2 M hM1
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun n hn => ?_⟩
  have hf_le : M * Erdos357.f n ≤ n := by
    have hle_div : Erdos357.f n ≤ n / M := by
      unfold Erdos357.f
      apply csSup_le'
      rintro k ⟨a, hrange, hmono, hDS⟩
      by_contra hgt
      have hMk : n < M * k := by
        have h1 : n / M + 1 ≤ k := by omega
        have h2 : n < M * (n / M + 1) := by
          have hdm := Nat.div_add_mod n M
          have hmod := Nat.mod_lt n (by omega : 0 < M)
          have : M * (n / M + 1) = M * (n / M) + M := by ring
          omega
        have h3 : M * (n / M + 1) ≤ M * k := Nat.mul_le_mul_left M h1
        omega
      let a' : Fin k → ℕ := fun i => (a i).toNat
      have ha'_mono : StrictMono a' := by
        intro i j hij
        have hi := hrange (Set.mem_range_self i)
        have hj := hrange (Set.mem_range_self j)
        rw [Set.mem_Icc] at hi hj
        have hlt := hmono hij
        dsimp only [a']
        omega
      have ha'_bd : ∀ i : Fin k, 1 ≤ a' i ∧ a' i ≤ n := by
        intro i
        have hi := hrange (Set.mem_range_self i)
        rw [Set.mem_Icc] at hi
        dsimp only [a']
        omega
      obtain ⟨u₁, v₁, u₂, v₂, h1, h2, hne, hsum⟩ := hN₀ n hn k hMk a' ha'_mono ha'_bd
      have hord1 : ((Finset.Icc u₁ v₁ : Finset (Fin k)) : Set (Fin k)).OrdConnected := by
        rw [Finset.coe_Icc]; exact Set.ordConnected_Icc
      have hord2 : ((Finset.Icc u₂ v₂ : Finset (Fin k)) : Set (Fin k)).OrdConnected := by
        rw [Finset.coe_Icc]; exact Set.ordConnected_Icc
      have hsum_int : (∑ i ∈ Finset.Icc u₁ v₁, a i) = ∑ i ∈ Finset.Icc u₂ v₂, a i := by
        have hcast : ∀ s : Finset (Fin k), ((∑ i ∈ s, a' i : ℕ) : ℤ) = ∑ i ∈ s, a i := by
          intro s
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hi := hrange (Set.mem_range_self i)
          rw [Set.mem_Icc] at hi
          dsimp only [a']
          omega
        rw [← hcast, ← hcast, hsum]
      have hIcc_eq : Finset.Icc u₁ v₁ = Finset.Icc u₂ v₂ := hDS hord1 hord2 hsum_int
      have hu1_mem : u₁ ∈ Finset.Icc u₂ v₂ := hIcc_eq ▸ Finset.mem_Icc.mpr ⟨le_rfl, h1⟩
      have hu2_mem : u₂ ∈ Finset.Icc u₁ v₁ := hIcc_eq.symm ▸ Finset.mem_Icc.mpr ⟨le_rfl, h2⟩
      have hv1_mem : v₁ ∈ Finset.Icc u₂ v₂ := hIcc_eq ▸ Finset.mem_Icc.mpr ⟨h1, le_rfl⟩
      have hv2_mem : v₂ ∈ Finset.Icc u₁ v₁ := hIcc_eq.symm ▸ Finset.mem_Icc.mpr ⟨h2, le_rfl⟩
      have hu : u₁ = u₂ := le_antisymm (Finset.mem_Icc.mp hu2_mem).1 (Finset.mem_Icc.mp hu1_mem).1
      have hv : v₁ = v₂ := le_antisymm (Finset.mem_Icc.mp hv1_mem).2 (Finset.mem_Icc.mp hv2_mem).2
      rcases hne with h | h
      · exact h hu
      · exact h hv
    exact (Nat.mul_le_mul_left M hle_div).trans (Nat.mul_div_le n M)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hreal : (M : ℝ) * (Erdos357.f n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hf_le
  have h1c : 1 ≤ c * (M : ℝ) := by linarith [(div_lt_iff₀ hc).mp hM]
  have hmul : (M : ℝ) * (Erdos357.f n : ℝ) ≤ (M : ℝ) * (c * (n : ℝ)) := by
    have : (n : ℝ) ≤ c * (M : ℝ) * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right h1c (Nat.cast_nonneg n)
      linarith
    linarith
  exact le_of_mul_le_mul_left hmul hMpos
