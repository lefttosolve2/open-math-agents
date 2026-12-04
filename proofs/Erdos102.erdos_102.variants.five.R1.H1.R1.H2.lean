import OMAReductions.R_Erdos102_erdos_102_variants_five_R1_H1_R1
import Mathlib.Tactic

/-!
Step `Erdos102.erdos_102.variants.five.R1.H1.R1.H2` of the merged reduction
`Erdos102.erdos_102.variants.five.R1.H1.R1` (credit for the reduction: @jacobmath31415).

This is the *pruning / degree-regularisation* lemma of that reduction: from `c > 0` and a finite
point set `P` with `c * |P|^2 <= richLineCount P` it produces `Q ⊆ P` that keeps half the
rich-line budget, has `|Q|^2` at least half the budget, and in which every point lies on at least
`(c/2) * |P|` rich lines of `Q`. It is pure combinatorics (no collinearity conclusion); it is
NOT progress on the open core of Erdos 102 (that is `variants.five.R1.H1`).

Argument. Let `cand P` be the finite set of lines through pairs of distinct points of `P`; then
`richLineCount P` is the number of candidate lines carrying more than three points of `P`.
Hence (i) `richLineCount` is monotone under inclusion, (ii) erasing a point destroys at most the
rich lines through it, (iii) `richLineCount Q <= |Q|^2` because `cand Q` injects into `Q.offDiag`.
Take `Q` of minimal cardinality among the subsets of `P` satisfying the budget invariant
`c*|P|^2 - (|P| - |Q|)*T <= richLineCount Q` with `T = (c/2)*|P|`: if a point of `Q` had rich
degree `< T`, erasing it would preserve the invariant with a smaller set, contradiction.

Credit: the line-through-two-points infrastructure (`lineOf`, `line_unique`, and the fact that a
line with two points of `P` is a candidate) is adapted from the earlier E102 team's kernel-checked
kit (artifacts/sw-pml.6.9/P2/Erdos102_melchior.lean, 2026-11-30, same owner).

Credit: @MBimrose
-/

open EuclideanGeometry Filter
open scoped Classical



open EuclideanGeometry Filter
open scoped Classical

namespace E102Pruning

/-! ## The line through two distinct points -/

/-- The line through two distinct points. -/
noncomputable def lineOf (x y : ℝ²) (_h : x ≠ y) : AffineSubspace ℝ ℝ² :=
  AffineSubspace.mk' x (ℝ ∙ (y -ᵥ x))

theorem isLine_lineOf (x y : ℝ²) (h : x ≠ y) : IsLine (lineOf x y h) := by
  unfold lineOf IsLine
  rw [AffineSubspace.direction_mk']
  exact finrank_span_singleton (by rw [ne_eq, vsub_eq_zero_iff_eq]; exact Ne.symm h)

theorem mem_lineOf_left (x y : ℝ²) (h : x ≠ y) : x ∈ lineOf x y h :=
  AffineSubspace.self_mem_mk' x _

theorem mem_lineOf_right (x y : ℝ²) (h : x ≠ y) : y ∈ lineOf x y h := by
  rw [lineOf, AffineSubspace.mem_mk']
  exact Submodule.mem_span_singleton_self _

/-- Two distinct lines of the plane meet in at most one point. -/
theorem line_unique {L L' : AffineSubspace ℝ ℝ²} (hL : IsLine L) (hL' : IsLine L')
    {x y : ℝ²} (hxy : x ≠ y) (hx : x ∈ L) (hy : y ∈ L) (hx' : x ∈ L') (hy' : y ∈ L') :
    L = L' := by
  have hv : y -ᵥ x ≠ 0 := by rw [ne_eq, vsub_eq_zero_iff_eq]; exact Ne.symm hxy
  have h1 : y -ᵥ x ∈ L.direction := AffineSubspace.vsub_mem_direction hy hx
  have h2 : y -ᵥ x ∈ L'.direction := AffineSubspace.vsub_mem_direction hy' hx'
  have e1 : ℝ ∙ (y -ᵥ x) = L.direction := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]; exact h1
    · rw [finrank_span_singleton hv, hL]
  have e2 : ℝ ∙ (y -ᵥ x) = L'.direction := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]; exact h2
    · rw [finrank_span_singleton hv, hL']
  rw [AffineSubspace.eq_iff_direction_eq_of_mem hx hx', ← e1, e2]

/-! ## The candidate finset of lines -/

/-- The finite candidate set of lines through pairs of distinct points of `P`. -/
noncomputable def cand (P : Finset ℝ²) : Finset (AffineSubspace ℝ ℝ²) :=
  P.offDiag.image (fun p : ℝ² × ℝ² => if h : p.1 ≠ p.2 then lineOf p.1 p.2 h else ⊥)

theorem mem_cand {P : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} (h : L ∈ cand P) : IsLine L := by
  obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp h
  have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
  rw [dif_pos hne] at hpe
  rw [← hpe]
  exact isLine_lineOf p.1 p.2 hne

/-- A line with at least two points of `P` is the line through a pair of distinct points of `P`. -/
theorem line_is_lineOf_of_two_le {P : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} (hL : IsLine L)
    (h2 : 2 ≤ Erdos102.pointsOn P L) : L ∈ cand P := by
  have hk : 2 ≤ (P.filter (fun p => p ∈ L)).card := h2
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (P.filter (fun p => p ∈ L)).card)
  rw [Finset.mem_filter] at hx hy
  refine Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx.1, hy.1, hxy⟩, ?_⟩
  rw [dif_pos hxy]
  exact line_unique (isLine_lineOf x y hxy) hL hxy (mem_lineOf_left x y hxy)
    (mem_lineOf_right x y hxy) hx.2 hy.2

/-- Every line counts at least as many points of a subset. -/
theorem pointsOn_mono {Q P : Finset ℝ²} (h : Q ⊆ P) (L : AffineSubspace ℝ ℝ²) :
    Erdos102.pointsOn Q L ≤ Erdos102.pointsOn P L := by
  unfold Erdos102.pointsOn
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- `pointsOn` does not see a point off the line. -/
theorem pointsOn_erase_of_notMem {Q : Finset ℝ²} {q : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hq : q ∉ L) : Erdos102.pointsOn (Q.erase q) L = Erdos102.pointsOn Q L := by
  unfold Erdos102.pointsOn
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨-, hp⟩, hpL⟩; exact ⟨hp, hpL⟩
  · rintro ⟨hp, hpL⟩; exact ⟨⟨fun h => hq (h ▸ hpL), hp⟩, hpL⟩

theorem cand_mono {Q P : Finset ℝ²} (h : Q ⊆ P) : cand Q ⊆ cand P := by
  unfold cand
  exact Finset.image_subset_image (Finset.offDiag_mono h)

/-- A candidate line off `q` is still a candidate after erasing `q`. -/
theorem mem_cand_erase {Q : Finset ℝ²} {q : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ cand Q) (hq : q ∉ L) : L ∈ cand (Q.erase q) := by
  obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp hL
  obtain ⟨hp1, hp2, hne⟩ := Finset.mem_offDiag.mp hp
  have hmem1 : p.1 ∈ L := by rw [← hpe, dif_pos hne]; exact mem_lineOf_left p.1 p.2 hne
  have hmem2 : p.2 ∈ L := by rw [← hpe, dif_pos hne]; exact mem_lineOf_right p.1 p.2 hne
  refine Finset.mem_image.mpr ⟨p, ?_, ?_⟩
  · rw [Finset.mem_offDiag]
    exact ⟨Finset.mem_erase.mpr ⟨fun h => hq (h ▸ hmem1), hp1⟩,
      Finset.mem_erase.mpr ⟨fun h => hq (h ▸ hmem2), hp2⟩, hne⟩
  · simpa only [dif_pos hne] using hpe

/-! ## Rich-line counting through the candidate set -/

theorem richLines_finite (P : Finset ℝ²) :
    {L : AffineSubspace ℝ ℝ² | IsLine L ∧ 3 < Erdos102.pointsOn P L}.Finite :=
  (Finset.finite_toSet (cand P)).subset (by
    rintro L ⟨hL, h3⟩
    exact line_is_lineOf_of_two_le hL (by omega))

theorem richLineCount_eq_cand (P : Finset ℝ²) :
    Erdos102.richLineCount P
      = ((cand P).filter (fun L => 3 < Erdos102.pointsOn P L)).card := by
  unfold Erdos102.richLineCount
  rw [Set.ncard_eq_toFinset_card _ (richLines_finite P)]
  congr 1
  ext L
  rw [Set.Finite.mem_toFinset, Finset.mem_filter]
  exact ⟨fun ⟨hL, h3⟩ => ⟨line_is_lineOf_of_two_le hL (by omega), h3⟩,
    fun ⟨hc, h3⟩ => ⟨mem_cand hc, h3⟩⟩

/-- The rich lines through a fixed point, as a count. -/
theorem deg_eq (Q : Finset ℝ²) (q : ℝ²) :
    {L : AffineSubspace ℝ ℝ² | IsLine L ∧ q ∈ L ∧ 3 < Erdos102.pointsOn Q L}.ncard
      = ((cand Q).filter (fun L => q ∈ L ∧ 3 < Erdos102.pointsOn Q L)).card := by
  have hfin : {L : AffineSubspace ℝ ℝ² | IsLine L ∧ q ∈ L ∧
      3 < Erdos102.pointsOn Q L}.Finite :=
    (Finset.finite_toSet (cand Q)).subset (by
      rintro L ⟨hL, -, h3⟩
      exact line_is_lineOf_of_two_le hL (by omega))
  rw [Set.ncard_eq_toFinset_card _ hfin]
  congr 1
  ext L
  rw [Set.Finite.mem_toFinset, Finset.mem_filter]
  exact ⟨fun ⟨hL, hq, h3⟩ => ⟨line_is_lineOf_of_two_le hL (by omega), hq, h3⟩,
    fun ⟨hc, hq, h3⟩ => ⟨mem_cand hc, hq, h3⟩⟩

theorem richLineCount_mono {Q P : Finset ℝ²} (h : Q ⊆ P) :
    Erdos102.richLineCount Q ≤ Erdos102.richLineCount P := by
  rw [richLineCount_eq_cand, richLineCount_eq_cand]
  refine Finset.card_le_card ?_
  intro L hL
  rw [Finset.mem_filter] at hL ⊢
  exact ⟨cand_mono h hL.1, lt_of_lt_of_le hL.2 (pointsOn_mono h L)⟩

/-- Deletion bound: erasing `q` destroys at most the rich lines of `Q` through `q`. -/
theorem card_le_erase_add_deg (Q : Finset ℝ²) (q : ℝ²) :
    Erdos102.richLineCount Q
      ≤ Erdos102.richLineCount (Q.erase q)
        + {L : AffineSubspace ℝ ℝ² | IsLine L ∧ q ∈ L ∧ 3 < Erdos102.pointsOn Q L}.ncard := by
  set S := (cand Q).filter (fun L => 3 < Erdos102.pointsOn Q L) with hS
  set S2 := S.filter (fun L => q ∈ L) with hS2
  set D := (cand Q).filter (fun L => q ∈ L ∧ 3 < Erdos102.pointsOn Q L) with hD
  set T := (cand (Q.erase q)).filter (fun L => 3 < Erdos102.pointsOn (Q.erase q) L) with hT
  have hS2D : S2 ⊆ D := by
    intro L hL
    rw [hS2] at hL
    rw [Finset.mem_filter] at hL
    obtain ⟨hLS, hqL⟩ := hL
    rw [hS, Finset.mem_filter] at hLS
    rw [hD, Finset.mem_filter]
    exact ⟨hLS.1, hqL, hLS.2⟩
  have hsub : S ⊆ T ∪ S2 := by
    intro L hL
    have hLS := hL
    rw [hS, Finset.mem_filter] at hLS
    obtain ⟨hcand, hrich⟩ := hLS
    by_cases hq : q ∈ L
    · exact Finset.mem_union_right _ (by rw [hS2]; exact Finset.mem_filter.mpr ⟨hL, hq⟩)
    · refine Finset.mem_union_left _ ?_
      rw [hT, Finset.mem_filter]
      exact ⟨mem_cand_erase hcand hq, by rw [pointsOn_erase_of_notMem hq]; exact hrich⟩
  have h1 : S.card ≤ (T ∪ S2).card := Finset.card_le_card hsub
  have h2 : (T ∪ S2).card ≤ T.card + S2.card := Finset.card_union_le _ _
  have h3 : S.card ≤ T.card + D.card := by
    have := Finset.card_le_card hS2D
    omega
  rw [richLineCount_eq_cand Q, richLineCount_eq_cand (Q.erase q), ← hS, ← hT, deg_eq, ← hD]
  omega

/-- The quadratic bound `richLineCount Q ≤ |Q|²`. -/
theorem richLineCount_le_card_sq (Q : Finset ℝ²) :
    Erdos102.richLineCount Q ≤ Q.card ^ 2 := by
  rw [richLineCount_eq_cand]
  have h1 : ((cand Q).filter (fun L => 3 < Erdos102.pointsOn Q L)).card ≤ (cand Q).card :=
    Finset.card_filter_le _ _
  have h2 : (cand Q).card ≤ (Q.offDiag).card := by
    rw [cand]; exact Finset.card_image_le
  have h3 : (Q.offDiag).card = Q.card * Q.card - Q.card := Finset.offDiag_card Q
  have h4 : Q.card * Q.card - Q.card ≤ Q.card * Q.card := Nat.sub_le _ _
  calc ((cand Q).filter (fun L => 3 < Erdos102.pointsOn Q L)).card
      ≤ (cand Q).card := h1
    _ ≤ (Q.offDiag).card := h2
    _ = Q.card * Q.card - Q.card := h3
    _ ≤ Q.card * Q.card := h4
    _ = Q.card ^ 2 := by rw [pow_two]

/-! ## The pruning step -/

/-- Arithmetic core: `c n² - (n - k)T ≥ c n²/2` when `T = (c/2) n` and `k ≤ n`. -/
theorem budget_arith {c T : ℝ} {n k : ℕ} (hc : 0 < c) (hT : T = c / 2 * (n : ℝ)) :
    c * (n : ℝ) ^ 2 - ((n - k : ℕ) : ℝ) * T ≥ c / 2 * (n : ℝ) ^ 2 := by
  have hk : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hTnn : 0 ≤ T := by rw [hT]; positivity
  have hmul : ((n - k : ℕ) : ℝ) * T ≤ (n : ℝ) * T := mul_le_mul_of_nonneg_right hk hTnn
  have hTval : (n : ℝ) * T = c / 2 * (n : ℝ) ^ 2 := by rw [hT]; ring
  linarith

/-- The pruning step (upstream `variants.five.R1.H1.R1.H2`), for the pinned definitions. -/
theorem pruning_step (c : ℝ) (hc : 0 < c) (P : Finset ℝ²)
    (hP : c * (P.card : ℝ) ^ 2 ≤ (Erdos102.richLineCount P : ℝ)) :
    ∃ Q : Finset ℝ², Q ⊆ P ∧
      c / 2 * (P.card : ℝ) ^ 2 ≤ (Erdos102.richLineCount Q : ℝ) ∧
      c / 2 * (P.card : ℝ) ^ 2 ≤ (Q.card : ℝ) ^ 2 ∧
      ∀ q ∈ Q, c / 2 * (P.card : ℝ) ≤
        (({L : AffineSubspace ℝ ℝ² | IsLine L ∧ q ∈ L ∧
          3 < Erdos102.pointsOn Q L}.ncard : ℕ) : ℝ) := by
  set T : ℝ := c / 2 * (P.card : ℝ) with hT
  set F : Finset (Finset ℝ²) :=
    P.powerset.filter (fun Q => c * (P.card : ℝ) ^ 2 - ((P.card - Q.card : ℕ) : ℝ) * T
      ≤ (Erdos102.richLineCount Q : ℝ)) with hF
  have hne : F.Nonempty := by
    refine ⟨P, ?_⟩
    rw [hF, Finset.mem_filter]
    exact ⟨Finset.mem_powerset.mpr (le_refl P), by
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero]; exact hP⟩
  obtain ⟨Q, hQF, hmin⟩ := Finset.exists_min_image F (fun Q => Q.card) hne
  rw [hF, Finset.mem_filter] at hQF
  obtain ⟨hQP, hInv⟩ := hQF
  have hsub : Q ⊆ P := Finset.mem_powerset.mp hQP
  have hcardle : Q.card ≤ P.card := Finset.card_le_card hsub
  refine ⟨Q, hsub, ?_, ?_, ?_⟩
  · have hb := budget_arith (c := c) (T := T) (n := P.card) (k := Q.card) hc hT
    linarith
  · have hb := budget_arith (c := c) (T := T) (n := P.card) (k := Q.card) hc hT
    have h1 : (Erdos102.richLineCount Q : ℝ) ≤ (Q.card : ℝ) ^ 2 := by
      exact_mod_cast richLineCount_le_card_sq Q
    linarith
  · intro q hq
    by_contra hcon
    push_neg at hcon
    set d : ℕ := {L : AffineSubspace ℝ ℝ² | IsLine L ∧ q ∈ L ∧
      3 < Erdos102.pointsOn Q L}.ncard with hd
    have hdT : (d : ℝ) < T := hcon
    have hInv' : c * (P.card : ℝ) ^ 2 - ((P.card - (Q.erase q).card : ℕ) : ℝ) * T
        ≤ (Erdos102.richLineCount (Q.erase q) : ℝ) := by
      have hdel : (Erdos102.richLineCount Q : ℝ)
          ≤ (Erdos102.richLineCount (Q.erase q) : ℝ) + (d : ℝ) := by
        have h := card_le_erase_add_deg Q q
        rw [← hd] at h
        exact_mod_cast h
      have hQ1 : 1 ≤ Q.card := Finset.card_pos.mpr ⟨q, hq⟩
      have hcard : (Q.erase q).card = Q.card - 1 := Finset.card_erase_of_mem hq
      have hstep : ((P.card - (Q.erase q).card : ℕ) : ℝ) * T
          = ((P.card - Q.card : ℕ) : ℝ) * T + T := by
        rw [hcard]
        have hsplit : P.card - (Q.card - 1) = (P.card - Q.card) + 1 := by omega
        rw [hsplit]; push_cast; ring
      rw [hstep]
      linarith
    have hErase : Q.erase q ∈ F := by
      rw [hF, Finset.mem_filter]
      exact ⟨Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.erase_subset _ _) hsub), hInv'⟩
    have hQ1 : 1 ≤ Q.card := Finset.card_pos.mpr ⟨q, hq⟩
    have hcontra := hmin (Q.erase q) hErase
    simp only [Finset.card_erase_of_mem hq] at hcontra
    omega

end E102Pruning



/-- The pruning step `Erdos102.erdos_102.variants.five.R1.H1.R1.H2`. -/
theorem OMA.solution : OMA.R_Erdos102_erdos_102_variants_five_R1_H1_R1.H2 :=
  E102Pruning.pruning_step
