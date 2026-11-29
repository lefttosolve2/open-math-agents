import OMAReductions.R_Erdos25_erdos_25_R1

-- Step Erdos25.erdos_25.R1.H1
-- Credit: @xor2k

open Filter Finset Real Nat Set
open scoped Topology Classical

theorem OMA.solution : OMA.R_Erdos25_erdos_25_R1.H1 := by
  intro h seq_n seq_a hpos hmono
  let r : ℕ → ℕ := fun i => (seq_a i % (seq_n i : ℤ)).toNat
  have hr_cast : ∀ i, (r i : ℤ) = seq_a i % (seq_n i : ℤ) := fun i =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (hpos i))))
  have hr_lt : ∀ i, r i < seq_n i := fun i => by
    have hlt : seq_a i % (seq_n i : ℤ) < (seq_n i : ℤ) :=
      Int.emod_lt_of_pos _ (Int.natCast_pos.mpr (hpos i))
    rw [← hr_cast i] at hlt
    exact_mod_cast hlt
  have hmod_iff : ∀ (x i : ℕ), ((x : ℤ) ≡ seq_a i [ZMOD (seq_n i : ℤ)]) ↔ x % seq_n i = r i := by
    intro x i
    rw [Int.ModEq, ← hr_cast i, ← Int.natCast_emod]
    exact Int.ofNat_inj
  have hset_eq : ∀ m : ℕ,
      ((Finset.Iic m).filter (fun x => x ∈ {x : ℕ | ∀ i, (x : ℤ) < seq_n i ∨
        ¬((x : ℤ) ≡ seq_a i [ZMOD (seq_n i : ℤ)])})) =
      ((Finset.Iic m).filter (fun x => ∀ i, x < seq_n i ∨ x % seq_n i ≠ r i)) := by
    intro m
    ext x
    simp only [Finset.mem_filter, Set.mem_setOf_eq, Int.ofNat_lt, hmod_iff]
  have hcauchy : CauchySeq (fun m : ℕ =>
      ∑ k ∈ (Finset.Iic m).filter (fun x => ∀ i, x < seq_n i ∨ x % seq_n i ≠ r i),
        (k : ℝ)⁻¹ / Real.log m) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    have hK_pos : 1 ≤ K := by
      have hposK : (0 : ℝ) < (K : ℝ) := lt_trans (by positivity) hK
      exact Nat.succ_le_of_lt (by exact_mod_cast hposK : 0 < K)
    obtain ⟨N, hN⟩ := h seq_n r hpos hmono hr_lt K hK_pos
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have h1 := hN m n hm hn
    have h2 : 1 / (K : ℝ) < ε := by
      rw [div_lt_iff₀ (by exact_mod_cast (by omega : 0 < K))]
      have := (div_lt_iff₀ hε).mp hK
      linarith
    exact lt_of_le_of_lt h1 h2
  obtain ⟨d, hd⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨d, ?_⟩
  unfold Set.HasLogDensity
  have hfun_eq : (fun m : ℕ => ∑ k ∈ (Finset.Iic m).filter (fun x =>
      x ∈ {x : ℕ | ∀ i, (x : ℤ) < seq_n i ∨ ¬((x : ℤ) ≡ seq_a i [ZMOD (seq_n i : ℤ)])}),
      (k : ℝ)⁻¹ / Real.log m) =
      (fun m : ℕ => ∑ k ∈ (Finset.Iic m).filter (fun x => ∀ i, x < seq_n i ∨ x % seq_n i ≠ r i),
      (k : ℝ)⁻¹ / Real.log m) := by
    ext m
    rw [hset_eq m]
  simpa only [hfun_eq] using hd
