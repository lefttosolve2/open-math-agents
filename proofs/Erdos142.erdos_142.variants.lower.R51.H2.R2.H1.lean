import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H2_R2

-- Step Erdos142.erdos_142.variants.lower.R51.H2.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R51.H2.R2
-- Credit: @tarnhold

/-! Pigeonhole extraction of a large reflection-symmetric subset via pair-sum fibers. -/

open scoped Classical

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R2.H1 := by
  intro N hN A hA
  let S : Finset ℕ := Finset.Icc 2 (2 * N)
  let fib : ℕ → Finset (ℕ × ℕ) := fun s => (A ×ˢ A).filter (fun p => p.1 + p.2 = s)
  have hS_card : S.card ≤ 2 * N := by
    dsimp [S]
    rw [Nat.card_Icc]
    omega
  have hS_ne : S.Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hmaps : ∀ p ∈ A ×ˢ A, p.1 + p.2 ∈ S := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    have h1' := Finset.mem_Icc.mp (hA h1)
    have h2' := Finset.mem_Icc.mp (hA h2)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum : ∑ s ∈ S, (fib s).card = A.card ^ 2 := by
    have h := Finset.card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => p.1 + p.2) (s := A ×ˢ A) (t := S) hmaps
    rw [Finset.card_product, ← sq] at h
    exact h.symm
  obtain ⟨s0, hs0S, hmax⟩ := Finset.exists_max_image S (fun s => (fib s).card) hS_ne
  have hbound : A.card ^ 2 ≤ (2 * N) * (fib s0).card := by
    calc
      A.card ^ 2 = ∑ s ∈ S, (fib s).card := hsum.symm
      _ ≤ ∑ _s ∈ S, (fib s0).card := Finset.sum_le_sum fun s hs => hmax s hs
      _ = S.card * (fib s0).card := by simp
      _ ≤ (2 * N) * (fib s0).card := Nat.mul_le_mul_right _ hS_card
  let B : Finset ℕ := (fib s0).image Prod.fst
  have hBA : B ⊆ A := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hinj : Set.InjOn Prod.fst (fib s0 : Set (ℕ × ℕ)) := by
    intro p1 hp1 p2 hp2 hfst
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    ext
    · exact hfst
    · omega
  have hBcard : B.card = (fib s0).card := Finset.card_image_of_injOn hinj
  refine ⟨B, hBA, ⟨s0, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hpAA, hps⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpAA
    refine ⟨p.2, ?_, hps⟩
    exact Finset.mem_image.mpr ⟨(p.2, p.1),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, by omega⟩, rfl⟩
  · rw [hBcard]
    exact hbound
