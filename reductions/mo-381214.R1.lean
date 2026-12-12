import OMAStatements.S_mo_381214
import Mathlib

/-!
A finite-configuration criterion for accumulation on the segment. Each
sample has a compact region that stays a positive distance from the
segment. A fixed finite set of rational options for each pair makes its
distance constraint closed. Finite consistency then gives a global
configuration by compactness, and every solution gives singleton options.
-/

namespace OMA.R_mo_381214_R1

open Set Metric OMA.S_mo_381214

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev Index := ℕ × ℕ

private theorem segment_nonempty : X.Nonempty := ⟨0, by simp [X]⟩

private theorem segment_closed : IsClosed X := by
  change IsClosed ((fun z : E => z 0) ⁻¹' Icc (0 : ℝ) 1 ∩ (fun z : E => z 1) ⁻¹' {0})
  exact (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).inter
    (isClosed_singleton.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1))

private noncomputable def center (i : Index) : E :=
  letI : Nonempty X := segment_nonempty.to_subtype
  TopologicalSpace.denseSeq X i.1

private theorem center_mem (i : Index) : center i ∈ X := by
  let : Nonempty X := segment_nonempty.to_subtype
  exact (TopologicalSpace.denseSeq X i.1).property

private noncomputable def radius (i : Index) : ℝ := 1 / ((i.2 : ℝ) + 1)

private theorem radius_pos (i : Index) : 0 < radius i := by
  unfold radius
  positivity

private def region (clearance : Index → ℝ) (i : Index) : Set E :=
  closedBall (center i) (radius i) ∩ {z | clearance i ≤ infDist z X}

private theorem region_compact (clearance : Index → ℝ) (i : Index) :
    IsCompact (region clearance i) :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (continuous_infDist_pt X))

private theorem realize {clearance : Index → ℝ} {allowed : Index → Index → Finset ℚ}
    (hfinite : ∀ F : Finset Index, ∃ p : (↥F : Type) → E,
      (∀ i : ↥F, p i ∈ region clearance i) ∧
      ∀ i j : ↥F, ∃ q ∈ allowed i j, dist (p i) (p j) = (q : ℝ)) :
    ∃ p : Index → E, (∀ i, p i ∈ region clearance i) ∧
      ∀ i j, ∃ q ∈ allowed i j, dist (p i) (p j) = (q : ℝ) := by
  classical
  have hregion (i : Index) : (region clearance i).Nonempty := by
    obtain ⟨p, hp, _⟩ := hfinite {i}
    exact ⟨_, hp ⟨i, Finset.mem_singleton_self i⟩⟩
  choose fallback hfallback using hregion
  let C : Set (Index → E) := {p | ∀ i, p i ∈ region clearance i}
  have hC : IsCompact C := isCompact_pi_infinite (region_compact clearance)
  let D (ij : Index × Index) : Set (Index → E) :=
    (fun p => dist (p ij.1) (p ij.2)) ⁻¹' ((fun q : ℚ => (q : ℝ)) '' ↑(allowed ij.1 ij.2))
  have hD (ij : Index × Index) : IsClosed (D ij) :=
    ((allowed ij.1 ij.2).finite_toSet.image _).isClosed.preimage
      ((continuous_apply ij.1).dist (continuous_apply ij.2))
  obtain ⟨p, hp, hpairs⟩ := hC.inter_iInter_nonempty D hD (by
    intro U
    let F := U.image Prod.fst ∪ U.image Prod.snd
    obtain ⟨u, hlocal, hpairs⟩ := hfinite F
    let p (i : Index) := if hi : i ∈ F then u ⟨i, hi⟩ else fallback i
    refine ⟨p, ?_, mem_iInter₂.mpr ?_⟩
    · intro i
      by_cases hi : i ∈ F
      · simpa only [p, dif_pos hi] using hlocal ⟨i, hi⟩
      · simpa only [p, dif_neg hi] using hfallback i
    · intro ij hij
      have hi : ij.1 ∈ F := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hij)
      have hj : ij.2 ∈ F := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hij)
      obtain ⟨q, hq, hdist⟩ := hpairs ⟨ij.1, hi⟩ ⟨ij.2, hj⟩
      exact ⟨q, hq, by simpa only [p, dif_pos hi, dif_pos hj] using hdist.symm⟩)
  refine ⟨p, hp, ?_⟩
  intro i j
  obtain ⟨q, hq, hdist⟩ := mem_iInter.mp hpairs (i, j)
  exact ⟨q, hq, hdist.symm⟩

private theorem accumulates {p : Index → E} {clearance : Index → ℝ}
    (hp : ∀ i, p i ∈ region clearance i) : X ⊆ closure (range p) := by
  let : Nonempty X := segment_nonempty.to_subtype
  intro x hx
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq X) ⟨x, hx⟩ _ hhalf
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hhalf
  have hm' : dist x (center (m, n)) < ε / 2 := hm
  have hn' : radius (m, n) < ε / 2 := hn
  have hdist := (hp (m, n)).1
  refine ⟨p (m, n), mem_range_self _, ?_⟩
  calc
    dist x (p (m, n)) ≤ dist x (center (m, n)) + dist (p (m, n)) (center (m, n)) :=
      dist_triangle_right _ _ _
    _ < ε := by linarith [mem_closedBall.mp hdist]

/-- A fixed set of clearances and rational distance options permits arbitrarily accurate
realizations of every finite demand on the dense sequence. -/
def H1 : Prop :=
  ∃ (clearance : Index → ℝ) (allowed : Index → Index → Finset ℚ),
    (∀ i, 0 < clearance i) ∧ (∀ i j, (allowed i j).Nonempty) ∧
    ∀ (F : Finset Index) (ε : ℝ), 0 < ε → ∃ p : (↥F : Type) → E,
      (∀ i : ↥F, p i ∈ region clearance i) ∧
      ∀ i j : ↥F, infDist (dist (p i) (p j)) ((fun q : ℚ => (q : ℝ)) '' ↑(allowed i j)) ≤ ε

/-- A finite distance realization in compact coordinate regions can be made exact when
its errors relative to fixed rational menus are arbitrarily small. -/
def H2 : Prop :=
  ∀ (F : Finset Index) (K : (↥F : Type) → Set E) (A : (↥F : Type) → (↥F : Type) → Finset ℚ),
    (∀ i, IsCompact (K i)) → (∀ i j, (A i j).Nonempty) →
    (∀ ε : ℝ, 0 < ε → ∃ p : (↥F : Type) → E, (∀ i, p i ∈ K i) ∧
      ∀ i j, infDist (dist (p i) (p j)) ((fun q : ℚ => (q : ℝ)) '' ↑(A i j)) ≤ ε) →
    ∃ p : (↥F : Type) → E, (∀ i, p i ∈ K i) ∧
      ∀ i j, ∃ q ∈ A i j, dist (p i) (p j) = (q : ℝ)

theorem exact_of_approximate : H2 := by
  intro F K A hK hA happrox
  let B (i j : (↥F : Type)) : Set ℝ := (fun q : ℚ => (q : ℝ)) '' ↑(A i j)
  let C : Set ((↥F : Type) → E) := {p | ∀ i, p i ∈ K i}
  have hC : IsCompact C := isCompact_pi_infinite hK
  let T (n : ℕ) : Set ((↥F : Type) → E) :=
    C ∩ ⋂ i, ⋂ j, {p | infDist (dist (p i) (p j)) (B i j) ≤ 1 / ((n : ℝ) + 1)}
  have hclosed (n : ℕ) : IsClosed (T n) := hC.isClosed.inter <|
    isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le ((continuous_infDist_pt _).comp ((continuous_apply i).dist (continuous_apply j)))
        continuous_const
  have hmono (n : ℕ) : T (n + 1) ⊆ T n := by
    intro p hp
    refine ⟨hp.1, mem_iInter₂.mpr fun i j => ?_⟩
    have step : 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      linarith
    have bound : infDist (dist (p i) (p j)) (B i j) ≤ 1 / (((n + 1 : ℕ) : ℝ) + 1) :=
      mem_iInter₂.mp hp.2 i j
    exact bound.trans step
  have hne (n : ℕ) : (T n).Nonempty := by
    obtain ⟨p, hp, hd⟩ := happrox (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨p, hp, mem_iInter₂.mpr hd⟩
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T hmono hne
    (hC.of_isClosed_subset (hclosed 0) inter_subset_left) hclosed
  refine ⟨p, (mem_iInter.mp hp 0).1, fun i j => ?_⟩
  have hz : infDist (dist (p i) (p j)) (B i j) = 0 := by
    refine le_antisymm (le_of_not_gt fun h => ?_) infDist_nonneg
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt h
    exact (not_lt_of_ge (mem_iInter₂.mp (mem_iInter.mp hp n).2 i j)) hn
  have hb : (B i j).Nonempty := by
    obtain ⟨q, hq⟩ := hA i j
    exact ⟨(q : ℝ), q, hq, rfl⟩
  have hc : IsClosed (B i j) := ((A i j).finite_toSet.image _).isClosed
  obtain ⟨q, hq, hd⟩ := (hc.mem_iff_infDist_zero hb).mpr hz
  exact ⟨q, hq, hd.symm⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_381214.main := by
  intro h exactify
  obtain ⟨clearance, allowed, hpos, hnonempty, hfinite⟩ := h
  obtain ⟨p, hp, hpair⟩ := realize (clearance := clearance) (allowed := allowed) fun F =>
    exactify F (fun i => region clearance i) (fun i j => allowed i j)
      (fun i => region_compact clearance i) (fun i j => hnonempty i j) (hfinite F)
  refine ⟨range p, ?_, ?_, accumulates hp⟩
  · apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨⟨i, rfl⟩, hx⟩
    exact (segment_closed.notMem_iff_infDist_pos segment_nonempty).mpr
      ((hpos i).trans_le (hp i).2) hx
  · rintro s ⟨i, rfl⟩ t ⟨j, rfl⟩
    obtain ⟨q, _, hq⟩ := hpair i j
    exact ⟨q, hq⟩

/-- A full solution supplies a positive clearance at each sample and singleton distance menus. -/
theorem finite_criterion_necessary : (type_of% @OMA.S_mo_381214.main) → H1 := by
  intro h
  obtain ⟨S, havoid, hdist, hclose⟩ := h
  have hexists (i : Index) : ∃ p ∈ S, dist (center i) p < radius i :=
    Metric.mem_closure_iff.mp (hclose (center_mem i)) _ (radius_pos i)
  choose p hp hnear using hexists
  have hpos (i : Index) : 0 < infDist (p i) X := by
    apply (segment_closed.notMem_iff_infDist_pos segment_nonempty).mp
    intro hi
    have hs : p i ∈ S ∩ X := ⟨hp i, hi⟩
    rw [havoid] at hs
    exact hs
  choose q hq using fun i j => hdist (p i) (hp i) (p j) (hp j)
  refine ⟨fun i => infDist (p i) X, fun i j => {q i j}, hpos, fun i j => ⟨q i j, by simp⟩, ?_⟩
  intro F ε hε
  refine ⟨fun i => p i, fun i => ⟨?_, ?_⟩, fun i j => ?_⟩
  · exact mem_closedBall.mpr (by rw [dist_comm]; exact (hnear i).le)
  · show infDist (p ↑i) X ≤ infDist (p ↑i) X
    exact le_rfl
  · have hmem : dist (p ↑i) (p ↑j) ∈ (fun q : ℚ => (q : ℝ)) '' ↑({q ↑i ↑j} : Finset ℚ) :=
      ⟨q ↑i ↑j, Finset.mem_singleton_self _, (hq ↑i ↑j).symm⟩
    exact (infDist_zero_of_mem hmem).le.trans hε.le

theorem finite_criterion_iff : H1 ↔ (type_of% @OMA.S_mo_381214.main) :=
  ⟨fun h => main h exact_of_approximate, finite_criterion_necessary⟩

end OMA.R_mo_381214_R1
