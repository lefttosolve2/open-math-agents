import OMAStatements.S_mo_187065
import Mathlib

open OMA.S_mo_187065 in
theorem OMA.solution : type_of% @OMA.S_mo_187065.main := by
  refine ⟨?_, ?_⟩
  · intro P _
    have hi : (0:ℤ) ≤ (i P : ℤ) := Int.natCast_nonneg _
    have hv : (0:ℤ) ≤ (v P : ℤ) := Int.natCast_nonneg _
    refine ⟨?_, ?_⟩
    · unfold invariant
      constructor
      · intro h
        by_contra h0
        have h1 : (1:ℤ) ≤ (i P : ℤ) := by
          have : 0 < i P := Nat.pos_of_ne_zero h0
          exact_mod_cast this
        nlinarith [mul_nonneg hv hi]
      · intro h
        rw [h]
        simp
    · unfold invariant
      nlinarith [mul_nonneg hv hi]
  · intro N
    set P : Set Plane := Set.Icc (0:ℝ) (N+1) ×ˢ Set.Icc (0:ℝ) 1 with hPdef
    have hN : (0:ℝ) ≤ (N:ℝ) + 1 := by positivity
    have hint : interior P = Set.Ioo (0:ℝ) (N+1) ×ˢ Set.Ioo (0:ℝ) 1 := by
      rw [hPdef, interior_prod_eq, interior_Icc, interior_Icc]
    have hclosed : IsClosed P := isClosed_Icc.prod isClosed_Icc
    have hi0 : i P = 0 := by
      unfold i
      rw [hint]
      have : lattice ⁻¹' (Set.Ioo (0:ℝ) (N+1) ×ˢ Set.Ioo (0:ℝ) 1) = ∅ := by
        ext z
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioo, lattice, Set.mem_empty_iff_false,
          iff_false]
        rintro ⟨_, h1, h2⟩
        have h1' : (0:ℤ) < z.2 := by exact_mod_cast h1
        have h2' : z.2 < (1:ℤ) := by exact_mod_cast h2
        omega
      rw [this, Set.ncard_empty]
    refine ⟨P, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [hint]
      refine ⟨((1/2:ℝ), (1/2:ℝ)), ?_⟩
      refine ⟨⟨by norm_num, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩
    · refine ⟨({0, (N+1:ℤ)} : Finset ℤ) ×ˢ ({0, 1} : Finset ℤ), ?_⟩
      rw [Finset.coe_product]
      have : lattice = fun p : ℤ × ℤ => (((fun a : ℤ => (a:ℝ)) p.1), ((fun a : ℤ => (a:ℝ)) p.2)) := rfl
      rw [this, ← Set.prod_image_image_eq, convexHull_prod]
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_pair, convexHull_pair]
      rw [hPdef]
      push_cast
      rw [segment_eq_Icc hN, segment_eq_Icc zero_le_one]
    · unfold invariant
      rw [hi0]
      simp
    · unfold v
      rw [hclosed.frontier_eq, hint]
      have hfin : (lattice ⁻¹' (P \ Set.Ioo (0:ℝ) (N+1) ×ˢ Set.Ioo (0:ℝ) 1)).Finite := by
        refine Set.Finite.subset ((Set.finite_Icc (0:ℤ) (N+1)).prod (Set.finite_Icc (0:ℤ) 1)) ?_
        rintro z ⟨hz, _⟩
        simp only [hPdef, Set.mem_prod, Set.mem_Icc, lattice] at hz
        obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hz
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · exact_mod_cast a1
        · exact_mod_cast a2
        · exact_mod_cast b1
        · exact_mod_cast b2
      have hsub : (fun k : ℕ => ((k:ℤ), (0:ℤ))) '' ((Finset.range N : Finset ℕ) : Set ℕ) ⊆
          lattice ⁻¹' (P \ Set.Ioo (0:ℝ) (N+1) ×ˢ Set.Ioo (0:ℝ) 1) := by
        rintro _ ⟨k, hk, rfl⟩
        have hk' : k < N := by simpa using hk
        have hk2 : (k:ℝ) < N := by exact_mod_cast hk'
        refine ⟨?_, ?_⟩
        · simp only [hPdef, Set.mem_prod, Set.mem_Icc, lattice]
          push_cast
          refine ⟨⟨by positivity, by linarith⟩, le_refl _, zero_le_one⟩
        · simp only [Set.mem_prod, Set.mem_Ioo, lattice]
          push_cast
          rintro ⟨_, h, _⟩
          exact lt_irrefl _ h
      have hcard := Set.ncard_le_ncard hsub hfin
      rw [Set.ncard_image_of_injective _ (by
        intro a b hab
        simp only [Prod.mk.injEq, and_true] at hab
        exact_mod_cast hab), Set.ncard_coe_finset, Finset.card_range] at hcard
      exact hcard
    · rw [hPdef, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
        Real.volume_Icc, Real.volume_Icc]
      simp only [sub_zero, ENNReal.ofReal_one, mul_one]
      calc (N:ENNReal) = ENNReal.ofReal (N:ℝ) := (ENNReal.ofReal_natCast N).symm
        _ ≤ ENNReal.ofReal ((N:ℝ)+1) := ENNReal.ofReal_le_ofReal (by linarith)
