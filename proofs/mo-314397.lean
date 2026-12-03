import OMAStatements.S_mo_314397
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Tactic.Linarith

namespace OMA.S_mo_314397

open Set Filter MeasureTheory Asymptotics
open scoped ENNReal Topology RestrictedProduct symmDiff

private theorem isOpen_localIntegers (p : FinitePlace) :
    IsOpen (localIntegers p : Set (completion p)) := by
  have h := IsUltrametricDist.isOpen_closedBall (0 : completion p) (r := 1) one_ne_zero
  convert h using 1
  ext x
  simp [dist_zero_right]

local instance : Fact (∀ p, IsOpen (localIntegers p : Set (completion p))) :=
  ⟨isOpen_localIntegers⟩

private instance : MeasurableAdd RatAdele where
  measurable_const_add c :=
    ((measurable_const_add c.1).comp measurable_fst).prodMk
      ((measurable_const_add c.2).comp measurable_snd)
  measurable_add_const c :=
    ((measurable_add_const c.1).comp measurable_fst).prodMk
      ((measurable_add_const c.2).comp measurable_snd)

private theorem measurableSet_integralFinite : MeasurableSet integralFinite := by
  apply IsOpen.measurableSet
  exact RestrictedProduct.isOpen_forall_mem
    (R := completion) (A := fun p => (localIntegers p : Set (completion p))) isOpen_localIntegers

private theorem integral_sub_int_iff (x : FiniteRatAdele) (z : ℤ) :
    x - (z : FiniteRatAdele) ∈ integralFinite ↔ x ∈ integralFinite := by
  unfold integralFinite
  apply forall_congr'
  intro p
  let ev : FiniteRatAdele →+* completion p := RestrictedProduct.evalRingHom completion p
  change ev (x - (z : FiniteRatAdele)) ∈ localIntegers p ↔ ev x ∈ localIntegers p
  rw [map_sub, map_intCast]
  have hz : (z : completion p) ∈ localIntegers p := intCast_mem _ _
  refine ⟨fun h => ?_, fun h => sub_mem h hz⟩
  simpa only [sub_add_cancel] using add_mem h hz

private theorem tile_standard_iff {m : ℕ} {x : AdelicSpace m} {z : Fin m → ℤ} :
    x ∈ tile (univ.pi (fun _ : Fin m => standardCell)) z ↔
      x ∈ integralPart m ∧ (fun i => ⌊(x i).1⌋) = z := by
  change (∀ i ∈ (univ : Set (Fin m)),
    ((x i).1 - (z i : ℝ), (x i).2 - (z i : FiniteRatAdele)) ∈ standardCell) ↔ _
  simp only [mem_univ, forall_const, standardCell, mem_prod, integral_sub_int_iff]
  constructor
  · intro hx
    refine ⟨fun i => (hx i).2, funext fun i => Int.floor_eq_iff.mpr ?_⟩
    have hi := (hx i).1
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  · rintro ⟨hx, hfloor⟩ i
    have hi := Int.floor_eq_iff.mp (congrFun hfloor i)
    exact ⟨⟨by linarith [hi.1], by linarith [hi.2]⟩, hx i⟩

private theorem standard_isCell (m : ℕ) :
    IsCell (univ.pi (fun _ : Fin m => standardCell)) := by
  refine ⟨MeasurableSet.univ_pi (fun _ => measurableSet_Ico.prod measurableSet_integralFinite),
    ?_, ?_, ?_⟩
  · intro i _
    change ((0 : ℝ), (0 : FiniteRatAdele)) ∈ standardCell
    exact ⟨⟨le_rfl, zero_lt_one⟩, fun v => (localIntegers v).zero_mem⟩
  · ext x
    simp only [mem_iUnion, tile_standard_iff]
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨_, hx, rfl⟩⟩
  · intro z w hzw
    refine disjoint_left.mpr fun x hx hy => hzw ?_
    exact (tile_standard_iff.mp hx).2.symm.trans (tile_standard_iff.mp hy).2

private theorem cutoff_measurable {m : ℕ} {E : Set (AdelicSpace m)}
    (hE : MeasurableSet E) (B : ℝ) : MeasurableSet (cutoff E B) := by
  refine hE.inter ?_
  rw [show {x : AdelicSpace m | ∀ i, |(x i).1| ≤ B} =
    ⋂ i : Fin m, {x : AdelicSpace m | |(x i).1| ≤ B} by ext x; simp]
  refine MeasurableSet.iInter fun i => ?_
  have hcoord : Measurable (fun x : AdelicSpace m => (x i).1) := (measurable_pi_apply i).fst
  rw [show {x : AdelicSpace m | |(x i).1| ≤ B} =
      {x | -B ≤ (x i).1} ∩ {x | (x i).1 ≤ B} by ext x; simp [abs_le]]
  exact (measurableSet_le (measurable_const (a := -B)) hcoord).inter
    (measurableSet_le hcoord (measurable_const (a := B)))

private theorem lattice_cutoff_finite {m : ℕ} (E : Set (AdelicSpace m)) (B : ℝ) :
    (diagonal ⁻¹' cutoff E B).Finite := by
  refine (Set.Finite.pi' (fun _ : Fin m => finite_Icc ⌊-B⌋ ⌊B⌋)).subset ?_
  intro z hz i
  have hi : |(z i : ℝ)| ≤ B := hz.2 i
  obtain ⟨hl, hu⟩ := abs_le.mp hi
  exact ⟨by simpa using Int.floor_mono hl, by simpa using Int.floor_mono hu⟩

private def selectedTiles {m : ℕ} (F S : Set (AdelicSpace m)) : Set (AdelicSpace m) :=
  ⋃ z : {z // diagonal z ∈ S}, tile F z

private theorem measurableSet_tile {m : ℕ} {F : Set (AdelicSpace m)}
    (hF : MeasurableSet F) (z : Fin m → ℤ) : MeasurableSet (tile F z) := by
  exact hF.preimage (measurable_sub_const' _)

private theorem measurableSet_selectedTiles {m : ℕ} {F S : Set (AdelicSpace m)}
    (hF : MeasurableSet F) : MeasurableSet (selectedTiles F S) := by
  exact MeasurableSet.iUnion fun z => measurableSet_tile hF z

private theorem measure_selectedTiles {m : ℕ} {F S : Set (AdelicSpace m)}
    {ν : Measure (AdelicSpace m)} [ν.IsAddLeftInvariant]
    (hF : IsCell F) (hmass : ν F = 1) (hfinite : (diagonal ⁻¹' S).Finite) :
    ν (selectedTiles F S) = ((diagonal ⁻¹' S).ncard : ℝ≥0∞) := by
  rw [selectedTiles, measure_iUnion]
  · have heach (z : {z // diagonal z ∈ S}) : ν (tile F z) = 1 := by
      simpa only [tile, sub_eq_neg_add, measure_preimage_add] using hmass
    simp only [heach]
    change (∑' _ : ↥(diagonal ⁻¹' S), (1 : ℝ≥0∞)) = _
    rw [ENNReal.tsum_set_one, ← hfinite.cast_ncard_eq]
    rfl
  · exact fun z w hzw => hF.2.2.2 (fun h => hzw (Subtype.ext h))
  · exact fun z => measurableSet_tile hF.1 z

private theorem symmDiff_subset_boundary {m : ℕ} {F S : Set (AdelicSpace m)}
    (hF : IsCell F) : selectedTiles F S ∆ S ⊆ boundaryRegion F S := by
  have hcenter (z : Fin m → ℤ) : diagonal z ∈ tile F z := by
    simpa only [tile, mem_preimage, sub_self] using hF.2.1
  rw [Set.symmDiff_def]
  rintro x (⟨hx, hxS⟩ | ⟨hxS, hx⟩)
  · obtain ⟨z, hz⟩ := mem_iUnion.mp hx
    exact Or.inr ⟨z, hz, ⟨diagonal z, hcenter z, z.property⟩, ⟨x, hz, hxS⟩⟩
  · by_cases hxG : x ∈ integralPart m
    · rw [← hF.2.2.1] at hxG
      obtain ⟨z, hz⟩ := mem_iUnion.mp hxG
      have hzS : diagonal z ∉ S := fun h => hx (mem_iUnion.mpr ⟨⟨z, h⟩, hz⟩)
      exact Or.inr ⟨z, hz, ⟨x, hz, hxS⟩, ⟨diagonal z, hcenter z, hzS⟩⟩
    · exact Or.inl ⟨hxS, hxG⟩

end OMA.S_mo_314397

open OMA.S_mo_314397
open Set Filter MeasureTheory Asymptotics
open scoped ENNReal symmDiff

theorem OMA.solution : type_of% @OMA.S_mo_314397.main := by
  constructor
  · intro m μ _
    refine ⟨standard_isCell m, fun h => ?_⟩
    rw [productHaar, Measure.pi_pi, h]
    exact Finset.prod_const_one
  · intro m _ μ _ _ E hE ⟨F, hF, hmass, hvol, hboundary⟩
    let ν := productHaar m μ
    have hinvariant : ν.IsAddLeftInvariant := Measure.pi.isAddLeftInvariant (fun _ : Fin m => μ)
    change (fun B : ℝ => |((diagonal ⁻¹' cutoff E B).ncard : ℝ) - ν.real (cutoff E B)|)
      =o[atTop] (fun B : ℝ => ν.real (cutoff E B))
    rw [isLittleO_iff]
    intro ε hε
    filter_upwards [hvol, hboundary ε hε] with B hB hbad
    let S := cutoff E B
    have hcount : ν (selectedTiles F S) = ((diagonal ⁻¹' S).ncard : ℝ≥0∞) :=
      @measure_selectedTiles m F S ν hinvariant hF hmass (lattice_cutoff_finite E B)
    have hcountReal : ν.real (selectedTiles F S) = ((diagonal ⁻¹' S).ncard : ℝ) := by
      simp [Measure.real, hcount]
    have hbound : ν (boundaryRegion F S) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB.2.ne) hbad
    have hdiscrepancy := abs_measureReal_sub_le_measureReal_symmDiff'
      (μ := ν) (measurableSet_selectedTiles hF.1).nullMeasurableSet
      (cutoff_measurable hE B).nullMeasurableSet
      (hcount.symm ▸ ENNReal.natCast_ne_top _) hB.2.ne
    rw [Real.norm_eq_abs, abs_abs, Real.norm_of_nonneg measureReal_nonneg, ← hcountReal]
    calc
      _ ≤ ν.real (selectedTiles F S ∆ S) := hdiscrepancy
      _ ≤ ν.real (boundaryRegion F S) :=
        measureReal_mono (symmDiff_subset_boundary hF) hbound
      _ ≤ ε * ν.real S := by
        have h := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB.2.ne) hbad
        simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le] using h
