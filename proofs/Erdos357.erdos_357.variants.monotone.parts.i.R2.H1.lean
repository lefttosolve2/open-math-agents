import OMAReductions.R_Erdos357_erdos_357_variants_monotone_parts_i_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R2.H1 := by
  intro hyp
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  have hM0 : (0:ℝ) < M := lt_trans (by positivity) hM
  have hM1 : 1 ≤ M := by
    have : 0 < M := by exact_mod_cast hM0
    omega
  obtain ⟨N₀, hN⟩ := hyp M hM1
  rw [eventually_atTop]
  refine ⟨N₀, fun n hn => ?_⟩
  have hbound : ∀ k ∈ {k : ℕ | ∃ a : Fin k → ℤ, Set.range a ⊆ Set.Icc 1 n ∧ Monotone a ∧
      Erdos357.HasDistinctSums a}, M * k ≤ n := by
    rintro k ⟨a, hrange, hmono, hdist⟩
    by_contra hlt
    push_neg at hlt
    have ha : ∀ i, 1 ≤ a i ∧ a i ≤ n := fun i => hrange ⟨i, rfl⟩
    obtain ⟨u₁, v₁, u₂, v₂, h1, h2, hne, hsum⟩ := hN n hn k hlt (fun i => (a i).toNat)
      (fun i j hij => by
        have := hmono hij
        exact Int.toNat_le_toNat this)
      (fun i => by
        obtain ⟨hl, hr⟩ := ha i
        constructor <;> omega)
    have hcast : ∀ i, ((a i).toNat : ℤ) = a i := fun i => Int.toNat_of_nonneg (by linarith [(ha i).1])
    have hsumZ : ∑ x ∈ Finset.Icc u₁ v₁, a x = ∑ x ∈ Finset.Icc u₂ v₂, a x := by
      have := congrArg (fun t : ℕ => (t : ℤ)) hsum
      simp only [Nat.cast_sum, hcast] at this
      exact this
    have hJ := hdist (show Finset.Icc u₁ v₁ ∈ {J : Finset (Fin k) | (J : Set (Fin k)).OrdConnected} by
        simp only [Set.mem_setOf_eq, Finset.coe_Icc]; exact Set.ordConnected_Icc)
      (show Finset.Icc u₂ v₂ ∈ {J : Finset (Fin k) | (J : Set (Fin k)).OrdConnected} by
        simp only [Set.mem_setOf_eq, Finset.coe_Icc]; exact Set.ordConnected_Icc) hsumZ
    have hu₁ : u₁ ∈ Finset.Icc u₂ v₂ := hJ ▸ Finset.mem_Icc.2 ⟨le_refl _, h1⟩
    have hv₁ : v₁ ∈ Finset.Icc u₂ v₂ := hJ ▸ Finset.mem_Icc.2 ⟨h1, le_refl _⟩
    have hu₂ : u₂ ∈ Finset.Icc u₁ v₁ := hJ.symm ▸ Finset.mem_Icc.2 ⟨le_refl _, h2⟩
    have hv₂ : v₂ ∈ Finset.Icc u₁ v₁ := hJ.symm ▸ Finset.mem_Icc.2 ⟨h2, le_refl _⟩
    rw [Finset.mem_Icc] at hu₁ hv₁ hu₂ hv₂
    rcases hne with h | h
    · exact h (le_antisymm hu₂.1 hu₁.1)
    · exact h (le_antisymm hv₁.2 hv₂.2)
  have hne : ({k : ℕ | ∃ a : Fin k → ℤ, Set.range a ⊆ Set.Icc 1 n ∧ Monotone a ∧
      Erdos357.HasDistinctSums a}).Nonempty := by
    refine ⟨0, fun i => i.elim0, ?_, ?_, ?_⟩
    · rintro x ⟨i, -⟩
      exact i.elim0
    · intro i
      exact i.elim0
    · intro J₁ _ J₂ _ _
      exact Subsingleton.elim _ _
  have hle : Erdos357.h n ≤ n / M := by
    unfold Erdos357.h
    refine csSup_le hne fun k hk => ?_
    rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
    exact hbound k hk
  have hnn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hnn]
  have hMε : 1 / (M:ℝ) ≤ ε := by
    rw [div_le_iff₀ hM0]
    rw [div_lt_iff₀ hε] at hM
    linarith
  calc (Erdos357.h n : ℝ) ≤ ((n / M : ℕ) : ℝ) := by exact_mod_cast hle
    _ ≤ (n : ℝ) / M := Nat.cast_div_le
    _ = 1 / (M:ℝ) * n := by ring
    _ ≤ ε * n := mul_le_mul_of_nonneg_right hMε hnn
