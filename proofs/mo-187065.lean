import OMAStatements.S_mo_187065

namespace OMA.P_mo_187065

open OMA.S_mo_187065

theorem solution : type_of% @OMA.S_mo_187065.main := by
  constructor
  · intro P _
    unfold invariant
    have hi : (0 : ℤ) ≤ (i P : ℤ) := Int.natCast_nonneg _
    have hv : (0 : ℤ) ≤ (v P : ℤ) := Int.natCast_nonneg _
    constructor
    · constructor
      · intro h
        by_contra hne
        have hi1 : (1 : ℤ) ≤ (i P : ℤ) := by omega
        nlinarith
      · intro h
        rw [h]
        norm_num
    · nlinarith
  · intro N
    let M : ℕ := N + 1
    let P : Set Plane := Set.Icc (0 : ℝ) (M : ℝ) ×ˢ Set.Icc (0 : ℝ) 1
    let A : Finset (ℤ × ℤ) := {(0, 0), ((M : ℤ), 0), (0, 1), ((M : ℤ), 1)}
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hP_eq : P = convexHull ℝ (lattice '' (A : Set (ℤ × ℤ))) := by
      apply Set.Subset.antisymm
      · rintro ⟨x, y⟩ ⟨⟨hx0, hxM⟩, ⟨hy0, hy1⟩⟩
        let a : ℝ := x / (M : ℝ)
        have ha0 : 0 ≤ a := div_nonneg hx0 hM_pos.le
        have ha1 : a ≤ 1 := (div_le_one hM_pos).mpr hxM
        have hmem : ∀ z ∈ A, lattice z ∈ convexHull ℝ (lattice '' (A : Set (ℤ × ℤ))) :=
          fun z hz => subset_convexHull ℝ _ ⟨z, hz, rfl⟩
        have hconv := convex_convexHull ℝ (lattice '' (A : Set (ℤ × ℤ)))
        have hbot : ((1 - a) • lattice (0, 0) + a • lattice ((M : ℤ), 0)) ∈
            convexHull ℝ (lattice '' (A : Set (ℤ × ℤ))) :=
          hconv (hmem (0, 0) (by simp [A])) (hmem ((M : ℤ), 0) (by simp [A]))
            (by linarith) ha0 (by ring)
        have htop : ((1 - a) • lattice (0, 1) + a • lattice ((M : ℤ), 1)) ∈
            convexHull ℝ (lattice '' (A : Set (ℤ × ℤ))) :=
          hconv (hmem (0, 1) (by simp [A])) (hmem ((M : ℤ), 1) (by simp [A]))
            (by linarith) ha0 (by ring)
        have hmix := hconv hbot htop (a := 1 - y) (b := y) (by linarith) hy0 (by ring)
        have hxy_eq : (x, y) =
            (1 - y) • ((1 - a) • lattice (0, 0) + a • lattice ((M : ℤ), 0)) +
            y • ((1 - a) • lattice (0, 1) + a • lattice ((M : ℤ), 1)) := by
          ext <;> simp only [lattice, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul, Int.cast_zero, Int.cast_one, Int.cast_natCast, a]
          · field_simp [hM_pos.ne']
            ring
          · ring
        rw [hxy_eq]
        exact hmix
      · refine convexHull_min ?_ ((convex_Icc (0 : ℝ) (M : ℝ)).prod (convex_Icc (0 : ℝ) 1))
        rintro p ⟨z, hz, rfl⟩
        simp only [A, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;>
          simp [P, lattice, hM_pos.le, Int.cast_natCast]
    have hint_eq : interior P = Set.Ioo (0 : ℝ) (M : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1 := by
      dsimp only [P]
      rw [interior_prod_eq, interior_Icc, interior_Icc]
    have hpoly : IsLatticePolygon P := by
      refine ⟨⟨(1 / 2, 1 / 2), ?_⟩, A, hP_eq⟩
      rw [hint_eq]
      exact ⟨⟨by norm_num, by
        have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_pos N
        linarith⟩, ⟨by norm_num, by norm_num⟩⟩
    have hi0 : i P = 0 := by
      unfold i
      have hempty : lattice ⁻¹' interior P = ∅ := by
        ext ⟨x, y⟩
        simp only [Set.mem_preimage, hint_eq, Set.mem_prod, Set.mem_Ioo, lattice,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, hy0, hy1⟩
        have hy0' : (0 : ℤ) < y := by exact_mod_cast hy0
        have hy1' : y < (1 : ℤ) := by exact_mod_cast hy1
        omega
      rw [hempty, Set.ncard_empty]
    have hinv : invariant P = -1 := by
      unfold invariant
      rw [hi0]
      norm_num
    have hv_ge : N ≤ v P := by
      unfold v
      have hfin : (lattice ⁻¹' frontier P).Finite := by
        have hsub : lattice ⁻¹' frontier P ⊆
            (Finset.Icc (0 : ℤ) (M : ℤ) ×ˢ Finset.Icc (0 : ℤ) 1 : Finset (ℤ × ℤ)) := by
          rintro ⟨x, y⟩ hxy
          have hcl : IsClosed P := isClosed_Icc.prod isClosed_Icc
          have hmemP : lattice (x, y) ∈ P := by
            have := frontier_subset_closure hxy
            rwa [hcl.closure_eq] at this
          simp only [P, lattice, Set.mem_prod, Set.mem_Icc] at hmemP
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
          exact ⟨⟨by exact_mod_cast hmemP.1.1, by exact_mod_cast hmemP.1.2⟩,
            ⟨by exact_mod_cast hmemP.2.1, by exact_mod_cast hmemP.2.2⟩⟩
        exact (Finset.finite_toSet _).subset hsub
      let B : Finset (ℤ × ℤ) := (Finset.range N).image fun k : ℕ => ((k : ℤ), (0 : ℤ))
      have hB_sub : (B : Set (ℤ × ℤ)) ⊆ lattice ⁻¹' frontier P := by
        intro z hz
        simp only [B, Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hz
        rcases hz with ⟨k, hk, rfl⟩
        have hmemP : lattice ((k : ℤ), 0) ∈ P := by
          simp only [P, lattice, Set.mem_prod, Set.mem_Icc, Int.cast_natCast, Int.cast_zero]
          exact ⟨⟨Nat.cast_nonneg k, by exact_mod_cast (show k ≤ M by omega)⟩,
            ⟨le_rfl, zero_le_one⟩⟩
        have hnotint : lattice ((k : ℤ), 0) ∉ interior P := by
          rw [hint_eq]
          simp [lattice]
        have hcl : IsClosed P := isClosed_Icc.prod isClosed_Icc
        exact ⟨by rwa [hcl.closure_eq], hnotint⟩
      have hB_card : B.card = N := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_range N
        · intro a b h
          have h1 := congrArg Prod.fst h
          dsimp only at h1
          exact_mod_cast h1
      calc
        N = B.card := hB_card.symm
        _ = (B : Set (ℤ × ℤ)).ncard := (Set.ncard_coe_finset B).symm
        _ ≤ (lattice ⁻¹' frontier P).ncard := Set.ncard_le_ncard hB_sub hfin
    have hvol : (N : ENNReal) ≤ MeasureTheory.volume P := by
      have hprod : MeasureTheory.volume P =
          MeasureTheory.volume (Set.Icc (0 : ℝ) (M : ℝ)) *
          MeasureTheory.volume (Set.Icc (0 : ℝ) 1) := by
        dsimp only [P]
        rw [MeasureTheory.Measure.volume_eq_prod]
        exact MeasureTheory.Measure.prod_prod _ _
      rw [hprod, Real.volume_Icc, Real.volume_Icc]
      simp only [sub_zero, ENNReal.ofReal_one, mul_one, ENNReal.ofReal_natCast]
      exact_mod_cast (show N ≤ M by omega)
    exact ⟨P, hpoly, hinv, hv_ge, hvol⟩

end OMA.P_mo_187065

theorem OMA.solution : type_of% @OMA.S_mo_187065.main :=
  OMA.P_mo_187065.solution
