import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R4

/-! Integer density and ordered representations for the weaker Erdős 40 variant. -/

-- Credit: @DanielZagaynov
-- R4 is the natural-number reformulation introduced by @Oceanswave.
-- The eventual bound from the finite limsup is also used in @NicholasWierenga's R1.

open Filter AdditiveCombinatorics
open scoped Classical

private theorem erdos40_count_eq (A : Set ℕ) (n : ℕ) :
    ((Finset.range (n+1)).filter fun a => a ∈ A ∧ n-a ∈ A).card = sumRep A n := by
  rw [sumRep_def]
  apply Finset.card_bij (fun a _ => (a, n - a))
  · intro a ha
    obtain ⟨hr, h₁, h₂⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr
      (Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hr))), h₁, h₂⟩
  · intro a ha b hb hab
    exact congrArg Prod.fst hab
  · rintro ⟨a, b⟩ hab
    obtain ⟨hdiag, ha, hb⟩ := Finset.mem_filter.mp hab
    have heq : a+b=n := Finset.HasAntidiagonal.mem_antidiagonal.mp hdiag
    have hsub : n-a=b := by omega
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ha, hsub ▸ hb⟩, ?_⟩
    simp [hsub]

theorem OMA.solution : OMA.R_Erdos40_erdos_40_variants_weaker_R4.H1 := by
  classical
  rintro ⟨g, hpos, ht, hrep⟩
  have ht' : Tendsto g atTop atTop :=
    tendsto_atTop.mpr (fun M => eventually_atTop.mpr (ht M))
  refine ⟨fun n => (g n : ℝ), tendsto_natCast_atTop_atTop.comp ht', ?_⟩
  intro A hO
  obtain ⟨C, hCpos, hc⟩ := hO.exists_pos
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hc.bound

  have hdensity : ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ n ≥ N₀,
      n ≤ (C * g n * ((Finset.Icc 1 n).filter (· ∈ A)).card)^2 := by
    obtain ⟨c, hc⟩ := exists_nat_gt C
    refine ⟨c,N₀,?_,?_⟩
    · have hcpos : 0 < (c : ℝ) := hCpos.trans hc
      exact_mod_cast hcpos
    intro n hn
    have hcard : (A ∩ Set.Icc 1 n).ncard = ((Finset.Icc 1 n).filter (· ∈ A)).card := by
      have heq : ((↑((Finset.Icc 1 n).filter (· ∈ A))) : Set ℕ) = A ∩ Set.Icc 1 n := by
        ext x
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_inter_iff, Set.mem_Icc]
        tauto
      rw [← heq, Set.ncard_coe_finset]
    have hg : 0 < (g n : ℝ) := by exact_mod_cast (show 0 < g n from hpos n)
    have hN := hN₀ n hn
    simp only [Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hg.le), Real.norm_natCast, hcard] at hN
    have hroot := (div_le_iff₀ hg).mp hN
    have hlarge : Real.sqrt (n : ℝ) ≤ (c : ℝ) * (g n : ℝ) * (((Finset.Icc 1 n).filter (· ∈ A)).card : ℝ) := by
      calc
        _ ≤ (C * (((Finset.Icc 1 n).filter (· ∈ A)).card : ℝ)) * (g n : ℝ) := hroot
        _ ≤ ((c : ℝ) * (((Finset.Icc 1 n).filter (· ∈ A)).card : ℝ)) * (g n : ℝ) := by gcongr
        _ = _ := by ring
    have := (Real.sqrt_le_iff.mp hlarge).2
    exact_mod_cast this
  by_contra hlim
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp hlim
  have hlt : limsup (fun n => (sumRep A n : ℕ∞)) atTop < ((b + 1 : ℕ) : ℕ∞) := by
    rw [← hb]
    exact_mod_cast Nat.lt_succ_self b
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hlt)
  let B := max b ((Finset.range N).sup (sumRep A))
  obtain ⟨n, hn⟩ := hrep A hdensity (B+1)
  rw [erdos40_count_eq] at hn
  by_cases h : N ≤ n
  · have hsmall : sumRep A n < b + 1 := by exact_mod_cast hN n h
    have : b ≤ B := le_max_left _ _
    omega
  · have hsmall := Finset.le_sup (f := sumRep A) (Finset.mem_range.mpr (by omega : n < N))
    have : (Finset.range N).sup (sumRep A) ≤ B := le_max_right _ _
    omega
