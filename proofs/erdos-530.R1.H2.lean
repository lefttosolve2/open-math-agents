import OMAReductions.R_erdos_530_R1

-- Step erdos-530.R1.H2: hypothesis H2 of reduction erdos-530.R1
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_erdos_530_R1.H2 := by
  classical
  intro A
  let T := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
    (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.1 + p.1.2 - p.2.1 - p.2.2 ≠ 0)
  obtain ⟨φ, hφ⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ) (M := ℝ)
    (fun p : T => p.1.1.1 + p.1.1.2 - p.1.2.1 - p.1.2.2)
    (fun p => (Finset.mem_filter.mp p.2).2)
  let N : ℕ := ∏ a ∈ A, (φ a).den
  have hint : ∀ a ∈ A, ((⌊(N : ℚ) * φ a⌋ : ℤ) : ℚ) = N * φ a := by
    intro a ha
    have hNa : (N : ℚ) = ((∏ b ∈ A.erase a, (φ b).den : ℕ) : ℚ) * ((φ a).den : ℚ) := by
      rw [← Nat.cast_mul, Finset.prod_erase_mul _ _ ha]
    rw [hNa, mul_assoc, mul_comm ((φ a).den : ℚ), Rat.mul_den_eq_num,
      ← Int.cast_natCast (R := ℚ), ← Int.cast_mul, Int.floor_intCast]
  have hN : (N : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun a _ => (φ a).den_nz)
  refine ⟨fun x => ⌊(N : ℚ) * φ x⌋, fun a ha b hb c hc d hd => ?_⟩
  have hcast : (⌊(N : ℚ) * φ a⌋ + ⌊(N : ℚ) * φ b⌋ = ⌊(N : ℚ) * φ c⌋ + ⌊(N : ℚ) * φ d⌋) ↔
      (N : ℚ) * φ (a + b - c - d) = 0 := by
    rw [← @Int.cast_inj ℚ]
    push_cast
    rw [hint a ha, hint b hb, hint c hc, hint d hd, map_sub, map_sub, map_add]
    constructor <;> intro h <;> linarith
  show a + b = c + d ↔ _
  rw [hcast]
  constructor
  · intro h
    have : a + b - c - d = 0 := by linarith
    rw [this, map_zero, mul_zero]
  · intro h
    by_contra hne
    have hne' : a + b - c - d ≠ 0 := fun h0 => hne (by linarith)
    have hmem : ((a, b), (c, d)) ∈ T := by
      simp only [T, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨ha, hb⟩, hc, hd⟩, hne'⟩
    exact hφ ⟨_, hmem⟩ ((mul_eq_zero.mp h).resolve_left hN)
