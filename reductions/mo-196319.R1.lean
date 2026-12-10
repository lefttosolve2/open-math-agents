import OMAStatements.S_mo_196319

-- Target: mo-196319
-- Source: https://mathoverflow.net/questions/196319 (Hao Chen)

namespace OMA.R_mo_196319_R1

open Set Topology TopologicalSpace Metric Bornology OMA.S_mo_196319

private theorem compact_match {X : Type*} [MetricSpace X] {A B : NonemptyCompacts X}
    {ε : ℝ} (h : dist A B < ε) {x : X} (hx : x ∈ (A : Set X)) :
    ∃ y ∈ (B : Set X), dist x y < ε :=
  exists_dist_lt_of_hausdorffDist_lt hx h
    (hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty B.nonempty
      A.isCompact.isBounded B.isCompact.isBounded)

/-- Diameter on the space of nonempty compacta is Lipschitz in Hausdorff distance. -/
theorem lipschitz_diameter {X : Type*} [MetricSpace X] :
    LipschitzWith 2 (fun A : NonemptyCompacts X => diam (A : Set X)) := by
  apply LipschitzWith.of_le_add_mul
  intro A B
  change diam (A : Set X) ≤ diam (B : Set X) + 2 * dist A B
  by_contra! h
  let ε := (diam (A : Set X) - diam (B : Set X) + 2 * dist A B) / 4
  have hε : dist A B < ε := by dsimp [ε]; linarith
  have hε₀ : 0 < ε := dist_nonneg.trans_lt hε
  have hAB : (A : Set X) ⊆ thickening ε (B : Set X) :=
    fun _ hx => mem_thickening_iff.mpr (compact_match hε hx)
  have hdiam : diam (A : Set X) ≤ diam (B : Set X) + 2 * ε :=
    (diam_mono hAB B.isCompact.isBounded.thickening).trans (diam_thickening_le _ hε₀.le)
  dsimp [ε] at hdiam
  linarith

/-- Thickening the parts of a cover transports it across a Hausdorff perturbation,
with a diameter cost of twice the perturbation radius. -/
theorem transfer_cover {X : Type*} [MetricSpace X] {A B : NonemptyCompacts X}
    {k : ℕ} {r ε : ℝ} {P : Fin k → Set X} (hdist : dist B A < ε)
    (hP : (⋃ i, P i) = (A : Set X)) (hmargin : ∀ i, diam (P i) + 2 * ε < r) :
    ∃ Q : Fin k → Set X, (⋃ i, Q i) = (B : Set X) ∧ ∀ i, diam (Q i) < r := by
  let Q : Fin k → Set X := fun i => (B : Set X) ∩ thickening ε (P i)
  have hε : 0 < ε := dist_nonneg.trans_lt hdist
  refine ⟨Q, ?_, fun i => ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact hi.1
    · intro hx
      obtain ⟨y, hy, hxy⟩ := compact_match hdist hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hP.symm ▸ hy)
      exact mem_iUnion.mpr ⟨i, hx, mem_thickening_iff.mpr ⟨y, hi, hxy⟩⟩
  · have hb : IsBounded (P i) := A.isCompact.isBounded.subset
      (fun _ hx => hP ▸ mem_iUnion.mpr ⟨i, hx⟩)
    exact (diam_mono inter_subset_right hb.thickening).trans_lt
      ((diam_thickening_le _ hε.le).trans_lt (hmargin i))

private theorem cover_open {X : Type*} [MetricSpace X] (k : ℕ) [NeZero k] (r : ℝ) :
    IsOpen {A : NonemptyCompacts X | ∃ P : Fin k → Set X,
      (⋃ i, P i) = (A : Set X) ∧ ∀ i, diam (P i) < r} := by
  classical
  apply Metric.isOpen_iff.mpr
  intro A hA
  obtain ⟨P, hP, hdiam⟩ := hA
  let m := Finset.univ.sup' Finset.univ_nonempty (fun i => diam (P i))
  have hm : m < r := (Finset.sup'_lt_iff (f := fun i => diam (P i)) Finset.univ_nonempty).mpr
    fun i _ => hdiam i
  refine ⟨(r - m) / 3, by linarith, fun B hB => ?_⟩
  refine transfer_cover (mem_ball.mp hB) hP fun i => ?_
  have hi : diam (P i) ≤ m := Finset.le_sup' (fun j => diam (P j)) (Finset.mem_univ i)
  linarith

private theorem cover_at_diameter {d : ℕ} (S : Set (Space d)) (hb : IsBounded S) :
    (∃ P : Fin (d + 1) → Set (Space d), (⋃ i, P i) = S ∧ ∀ i, diam (P i) < diam S) ↔
      HasBorsukCover S := by
  constructor <;> rintro ⟨P, hP, hdiam⟩ <;> refine ⟨P, hP, fun i => ?_⟩
  all_goals
    have hPi : IsBounded (P i) := hb.subset (fun _ hx => hP ▸ mem_iUnion.mpr ⟨i, hx⟩)
    have hdiamS : ENNReal.ofReal (diam S) = ediam S := ENNReal.ofReal_toReal hb.ediam_ne_top
    have hdiamPi : ENNReal.ofReal (diam (P i)) = ediam (P i) := ENNReal.ofReal_toReal hPi.ediam_ne_top
  · rw [← hdiamS, ← hdiamPi, ENNReal.ofReal_lt_ofReal_iff_of_nonneg diam_nonneg]
    exact hdiam i
  · exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg diam_nonneg).mp
      (hdiamPi ▸ hdiamS ▸ hdiam i)

private theorem cover_below_of_lt {X : Type*} [PseudoMetricSpace X]
    {k : ℕ} [NeZero k] {r : ℝ} {S : Set X} (h : diam S < r) :
    ∃ P : Fin k → Set X, (⋃ i, P i) = S ∧ ∀ i, diam (P i) < r := by
  refine ⟨fun _ => S, ?_, fun _ => h⟩
  ext x
  exact mem_iUnion.trans ⟨fun ⟨_, hx⟩ => hx,
    fun hx => ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩, hx⟩⟩

/-- The finite-only quantitative criterion for an infinite-only counterexample.
The diameter bound and the containing ball are fixed; all thresholds below the
bound admit some finite obstruction. The finite sets still have strict covers
at their own diameters. -/
def H1 : Prop :=
  ∃ (d : ℕ) (R D : ℝ), 0 < D ∧
    (∀ T : Set (Space d), T.Finite → 0 < ediam T → HasBorsukCover T) ∧
    ∀ r < D, ∃ A : NonemptyCompacts (Space d), (A : Set (Space d)).Finite ∧
      (A : Set (Space d)) ⊆ closedBall 0 R ∧ diam (A : Set (Space d)) ≤ D ∧
      ¬ (∃ P : Fin (d + 1) → Set (Space d), (⋃ i, P i) = (A : Set (Space d)) ∧
        ∀ i, diam (P i) < r)

/-- Existence of a strict cover is open in the Hausdorff hyperspace. -/
def H2 : Prop :=
  ∀ (X : Type) [MetricSpace X] (k : ℕ) [NeZero k] (r : ℝ),
    IsOpen {A : NonemptyCompacts X | ∃ P : Fin k → Set X,
      (⋃ i, P i) = (A : Set X) ∧ ∀ i, diam (P i) < r}

theorem hausdorff_cover_stability : H2 := fun _ _ k _ r => cover_open k r

theorem finite_criterion_suffices : H1 → H2 → type_of% @OMA.S_mo_196319.main := by
  rintro ⟨d, R, D, hD, hfinite, hobstruction⟩ hstable
  let C : Set (NonemptyCompacts (Space d)) := {A | (A : Set (Space d)) ⊆ closedBall 0 R}
  have hC : IsCompact C := NonemptyCompacts.isCompact_subsets_of_isCompact (isCompact_closedBall _ _)
  let Z (r : Iio D) : Set (NonemptyCompacts (Space d)) :=
    C ∩ ({A | diam (A : Set (Space d)) ≤ D} ∩ {A | ∃ P : Fin (d + 1) → Set (Space d),
      (⋃ i, P i) = (A : Set (Space d)) ∧ ∀ i, diam (P i) < r.val}ᶜ)
  have hclosed : ∀ r, IsClosed (Z r) := fun r =>
    (NonemptyCompacts.isClosed_subsets_of_isClosed isClosed_closedBall).inter
      ((isClosed_le lipschitz_diameter.continuous continuous_const).inter
        (hstable (Space d) (d + 1) r.val).isClosed_compl)
  have hnonempty (r : Iio D) : (Z r).Nonempty := by
    obtain ⟨A, _, hball, hdiam, hbad⟩ := hobstruction r.val r.property
    exact ⟨A, hball, hdiam, hbad⟩
  have hdir : Directed (· ⊇ ·) Z := by
    intro r s
    have hmax : max r.val s.val < D :=
      max_lt (show r.val < D from r.property) (show s.val < D from s.property)
    refine ⟨⟨max r.val s.val, hmax⟩, ?_, ?_⟩
    all_goals
      rintro A ⟨hball, hdiam, hbad⟩
      refine ⟨hball, hdiam, fun ⟨P, hP, hp⟩ => hbad ⟨P, hP, fun i => (hp i).trans_le ?_⟩⟩
    · exact le_max_left _ _
    · exact le_max_right _ _
  let : Nonempty (Iio D) := ⟨⟨D - 1, by simp⟩⟩
  obtain ⟨A, hA⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    Z hdir hnonempty (fun r => hC.of_isClosed_subset (hclosed r) inter_subset_left) hclosed
  have hbad (r : ℝ) (hr : r < D) :
      ¬ (∃ P : Fin (d + 1) → Set (Space d), (⋃ i, P i) = (A : Set (Space d)) ∧
        ∀ i, diam (P i) < r) :=
    (mem_iInter.mp hA ⟨r, hr⟩).2.2
  have hlimit : diam (A : Set (Space d)) = D := by
    refine le_antisymm (mem_iInter.mp hA ⟨0, hD⟩).2.1 ?_
    by_contra! hl
    obtain ⟨r, hrA, hrD⟩ := exists_between hl
    exact hbad r hrD (cover_below_of_lt hrA)
  have hb := A.isCompact.isBounded
  have hediam : ediam (A : Set (Space d)) = ENNReal.ofReal D :=
    (ENNReal.ofReal_toReal hb.ediam_ne_top).symm.trans (congrArg ENNReal.ofReal hlimit)
  refine ⟨d, ⟨A, ?_, ?_, fun hcover => ?_⟩, hfinite⟩
  · rw [hediam]
    exact ENNReal.ofReal_pos.mpr hD
  · rw [hediam]
    exact ENNReal.ofReal_lt_top
  · classical
    obtain ⟨P, hP, hp⟩ := (cover_at_diameter _ hb).mpr hcover
    have hm : Finset.univ.sup' Finset.univ_nonempty (fun i => diam (P i)) < D :=
      (Finset.sup'_lt_iff (f := fun i => diam (P i)) Finset.univ_nonempty).mpr
        fun i _ => (hp i).trans_eq hlimit
    obtain ⟨r, hmr, hrD⟩ := exists_between hm
    exact hbad r hrD ⟨P, hP, fun i =>
      (Finset.le_sup' (fun j => diam (P j)) (Finset.mem_univ i)).trans_lt hmr⟩

/-- Every bounded counterexample supplies finite obstructions arbitrarily close
to its diameter, by approximating its compact closure in Hausdorff distance. -/
theorem finite_criterion_necessary : (type_of% @OMA.S_mo_196319.main) → H1 := by
  rintro ⟨d, ⟨S, hpos, hfin, hbad⟩, hfinite⟩
  have hb : IsBounded S := isBounded_iff_ediam_ne_top.mpr hfin.ne
  have hK : IsCompact (closure S) := hb.isCompact_closure
  have hSne : S.Nonempty := by
    by_contra! h
    rw [h, ediam_empty] at hpos
    exact (lt_irrefl _ hpos)
  let K : NonemptyCompacts (Space d) := ⟨⟨closure S, hK⟩, hSne.closure⟩
  let D := diam S
  have hD : 0 < D := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hDiamK : diam (K : Set (Space d)) = D := by
    change (ediam (closure S)).toReal = (ediam S).toReal
    rw [ediam_closure]
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Space d)
  refine ⟨d, R, D, hD, hfinite, fun r hr => ?_⟩
  have hnear : K ∈ closure {A : NonemptyCompacts (Space d) |
      (A : Set (Space d)).Finite ∧ (A : Set (Space d)) ⊆ (K : Set (Space d))} := by
    rw [NonemptyCompacts.closure_finite_subsets]
    exact subset_closure
  obtain ⟨A, ⟨hAf, hAK⟩, hdist⟩ := Metric.mem_closure_iff.mp hnear ((D - r) / 3) (by linarith)
  refine ⟨A, hAf, hAK.trans hR, (diam_mono hAK hK.isBounded).trans_eq hDiamK, ?_⟩
  rintro ⟨P, hP, hp⟩
  have hcoverK : ∃ P : Fin (d + 1) → Set (Space d), (⋃ i, P i) = (K : Set (Space d)) ∧
      ∀ i, diam (P i) < diam (K : Set (Space d)) := by
    refine transfer_cover hdist hP fun i => ?_
    rw [hDiamK]
    have hi := hp i
    linarith
  obtain ⟨Q, hQ, hq⟩ := (cover_at_diameter _ hK.isBounded).mp hcoverK
  apply hbad
  refine ⟨fun i => S ∩ Q i, ?_, fun i => ?_⟩
  · rw [← inter_iUnion, hQ, inter_eq_left.mpr subset_closure]
  · exact (ediam_mono inter_subset_right).trans_lt ((hq i).trans_eq (ediam_closure S))

/-- The original question is equivalent to failure of a uniform finite gap in
some dimension where strict finite Borsuk covers always exist. -/
theorem finite_criterion_iff : (type_of% @OMA.S_mo_196319.main) ↔ H1 :=
  ⟨finite_criterion_necessary, fun h => finite_criterion_suffices h hausdorff_cover_stability⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_196319.main := finite_criterion_suffices

end OMA.R_mo_196319_R1
