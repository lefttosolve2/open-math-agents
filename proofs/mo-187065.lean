import OMAStatements.S_mo_187065
import Mathlib

namespace OMA.S_mo_187065_Proof

open OMA.S_mo_187065

private lemma part1 (P : Set Plane) (_ : IsLatticePolygon P) :
    (invariant P = -1 ↔ i P = 0) ∧
    (i P : ℤ) ^ 2 + 3 * (i P : ℤ) ≤ invariant P + 1 := by
  unfold invariant
  constructor
  · constructor
    · intro h
      have hnonneg : (0 : ℤ) ≤ (v P : ℤ) := Nat.cast_nonneg _
      have hi0 : (i P : ℤ) = 0 := by nlinarith
      exact Nat.cast_eq_zero.mp hi0
    · intro h
      simp [h]
  · have h1 : (0 : ℤ) ≤ (i P : ℤ) := Nat.cast_nonneg _
    have h2 : (0 : ℤ) ≤ (v P : ℤ) := Nat.cast_nonneg _
    nlinarith

private lemma rect_eq_convexHull (M : ℕ) (hM : 1 ≤ M) :
    (Set.Icc (0 : ℝ) (M : ℝ) ×ˢ Set.Icc (0 : ℝ) (1 : ℝ)) =
      convexHull ℝ (lattice ''
        (({(0, 0), ((M : ℤ), 0), (0, 1), ((M : ℤ), 1)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) := by
  set A : Finset (ℤ × ℤ) := {(0, 0), ((M : ℤ), 0), (0, 1), ((M : ℤ), 1)}
  set P : Set Plane := Set.Icc (0 : ℝ) (M : ℝ) ×ˢ Set.Icc (0 : ℝ) (1 : ℝ)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := le_of_lt hMpos
  apply Set.Subset.antisymm
  · rintro ⟨x, y⟩ ⟨⟨hx0, hxM⟩, ⟨hy0, hy1⟩⟩
    have hc : Convex ℝ (convexHull ℝ (lattice '' (A : Set (ℤ × ℤ)))) := convex_convexHull ℝ _
    have h00 : ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ (lattice '' (A : Set (ℤ × ℤ))) :=
      subset_convexHull ℝ _ ⟨(0, 0), by simp [A], by simp [lattice]⟩
    have hM0_mem : ((M : ℝ), (0 : ℝ)) ∈ convexHull ℝ (lattice '' (A : Set (ℤ × ℤ))) :=
      subset_convexHull ℝ _ ⟨((M : ℤ), 0), by simp [A], by simp [lattice]⟩
    have h01 : ((0 : ℝ), (1 : ℝ)) ∈ convexHull ℝ (lattice '' (A : Set (ℤ × ℤ))) :=
      subset_convexHull ℝ _ ⟨(0, 1), by simp [A], by simp [lattice]⟩
    have hM1 : ((M : ℝ), (1 : ℝ)) ∈ convexHull ℝ (lattice '' (A : Set (ℤ × ℤ))) :=
      subset_convexHull ℝ _ ⟨((M : ℤ), 1), by simp [A], by simp [lattice]⟩
    set s : ℝ := x / (M : ℝ)
    have hs0 : 0 ≤ s := div_nonneg hx0 hM0
    have hs1 : s ≤ 1 := (div_le_one hMpos).mpr hxM
    have hbot : (x, (0 : ℝ)) ∈ convexHull ℝ (lattice '' (A : Set (ℤ × ℤ))) := by
      have hcomb := hc h00 hM0_mem (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 s)
      have heq : (1 - s) • ((0 : ℝ), (0 : ℝ)) + s • ((M : ℝ), (0 : ℝ)) = (x, 0) := by
        apply Prod.ext
        · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, mul_zero, zero_add]
          dsimp [s]
          exact div_mul_cancel₀ x (ne_of_gt hMpos)
        · simp
      rwa [heq] at hcomb
    have htop : (x, (1 : ℝ)) ∈ convexHull ℝ (lattice '' (A : Set (ℤ × ℤ))) := by
      have hcomb := hc h01 hM1 (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 s)
      have heq : (1 - s) • ((0 : ℝ), (1 : ℝ)) + s • ((M : ℝ), (1 : ℝ)) = (x, 1) := by
        apply Prod.ext
        · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, mul_zero, zero_add]
          dsimp [s]
          exact div_mul_cancel₀ x (ne_of_gt hMpos)
        · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, mul_one]
          ring
      rwa [heq] at hcomb
    have hcomb := hc hbot htop (sub_nonneg.mpr hy1) hy0 (sub_add_cancel 1 y)
    have heq : (1 - y) • (x, (0 : ℝ)) + y • (x, (1 : ℝ)) = (x, y) := by
      apply Prod.ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
        ring
      · simp
    rwa [heq] at hcomb
  · refine convexHull_min ?_ ((convex_Icc (0 : ℝ) (M : ℝ)).prod (convex_Icc (0 : ℝ) (1 : ℝ)))
    rintro p ⟨z, hz, rfl⟩
    simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl <;>
      simp [P, lattice, hM0]

private lemma part2 (N : ℕ) :
    ∃ P, IsLatticePolygon P ∧ invariant P = -1 ∧
      N ≤ v P ∧ (N : ENNReal) ≤ MeasureTheory.volume P := by
  let M : ℕ := max N 1
  have hM1 : 1 ≤ M := le_max_right N 1
  have hMN : N ≤ M := le_max_left N 1
  let P : Set Plane := Set.Icc (0 : ℝ) (M : ℝ) ×ˢ Set.Icc (0 : ℝ) (1 : ℝ)
  have hint_eq : interior P = Set.Ioo (0 : ℝ) (M : ℝ) ×ˢ Set.Ioo (0 : ℝ) (1 : ℝ) := by
    change interior (Set.Icc (0 : ℝ) (M : ℝ) ×ˢ Set.Icc (0 : ℝ) (1 : ℝ)) = _
    rw [interior_prod_eq, interior_Icc, interior_Icc]
  have hclosed : IsClosed P := isClosed_Icc.prod isClosed_Icc
  have hfront_eq : frontier P = P \ interior P := hclosed.frontier_eq
  have hpoly : IsLatticePolygon P := by
    refine ⟨?_, ⟨{(0, 0), ((M : ℤ), 0), (0, 1), ((M : ℤ), 1)}, rect_eq_convexHull M hM1⟩⟩
    rw [hint_eq]
    refine ⟨((1 : ℝ) / 2, (1 : ℝ) / 2), ?_, ?_⟩
    · refine ⟨by norm_num, ?_⟩
      change (1 : ℝ) / 2 < (M : ℝ)
      have hM1' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      linarith
    · constructor <;> norm_num
  have hi0 : i P = 0 := by
    unfold i
    have hempty : lattice ⁻¹' interior P = ∅ := by
      ext ⟨a, b⟩
      simp only [Set.mem_preimage, hint_eq, Set.mem_prod, Set.mem_Ioo, Set.mem_empty_iff_false,
        iff_false, lattice]
      rintro ⟨_, hb0, hb1⟩
      have hb0' : (0 : ℤ) < b := by exact_mod_cast hb0
      have hb1' : b < (1 : ℤ) := by exact_mod_cast hb1
      omega
    rw [hempty, Set.ncard_empty]
  have hinv : invariant P = -1 := by
    unfold invariant
    simp [hi0]
  have hv : N ≤ v P := by
    unfold v
    let B : Finset (ℤ × ℤ) := (Finset.range N).image (fun k : ℕ => ((k : ℤ), (0 : ℤ)))
    have hB_card : B.card = N := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range N
      · intro a b hab
        have h1 : (a : ℤ) = (b : ℤ) := congrArg Prod.fst hab
        exact Nat.cast_injective h1
    have hB_sub : (B : Set (ℤ × ℤ)) ⊆ lattice ⁻¹' frontier P := by
      intro z hz
      simp only [B, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hz
      rcases hz with ⟨k, hkN, rfl⟩
      rw [Set.mem_preimage, hfront_eq, Set.mem_sdiff, hint_eq]
      refine ⟨?_, ?_⟩
      · simp only [P, lattice, Set.mem_prod, Set.mem_Icc, Int.cast_natCast, Int.cast_zero]
        refine ⟨⟨Nat.cast_nonneg k, ?_⟩, ⟨le_refl 0, zero_le_one⟩⟩
        exact_mod_cast le_trans (le_of_lt hkN) hMN
      · simp [lattice]
    have hfin : (lattice ⁻¹' frontier P).Finite := by
      let box : Finset (ℤ × ℤ) := Finset.Icc (0 : ℤ) (M : ℤ) ×ˢ Finset.Icc (0 : ℤ) (1 : ℤ)
      have hbox : lattice ⁻¹' frontier P ⊆ (box : Set (ℤ × ℤ)) := by
        rintro ⟨a, b⟩ hz
        rw [Set.mem_preimage, hfront_eq] at hz
        rcases hz.1 with ⟨⟨ha0, haM⟩, ⟨hb0, hb1⟩⟩
        dsimp only [lattice] at ha0 haM hb0 hb1
        simp only [box, Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · exact_mod_cast ha0
        · exact_mod_cast haM
        · exact_mod_cast hb0
        · exact_mod_cast hb1
      exact box.finite_toSet.subset hbox
    calc N = B.card := hB_card.symm
      _ = (B : Set (ℤ × ℤ)).ncard := (Set.ncard_coe_finset B).symm
      _ ≤ (lattice ⁻¹' frontier P).ncard := Set.ncard_le_ncard hB_sub hfin
  have hvol : (N : ENNReal) ≤ MeasureTheory.volume P := by
    have hvol_eq : MeasureTheory.volume P = (M : ENNReal) := by
      change MeasureTheory.volume (Set.Icc (0 : ℝ) (M : ℝ) ×ˢ Set.Icc (0 : ℝ) (1 : ℝ)) = (M : ENNReal)
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
        Real.volume_Icc, Real.volume_Icc]
      simp
    rw [hvol_eq]
    exact_mod_cast hMN
  exact ⟨P, hpoly, hinv, hv, hvol⟩

end OMA.S_mo_187065_Proof

theorem OMA.solution : type_of% @OMA.S_mo_187065.main :=
  ⟨OMA.S_mo_187065_Proof.part1, OMA.S_mo_187065_Proof.part2⟩
