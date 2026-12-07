import OMAReductions.R_Erdos102_erdos_102_variants_five_R1_H1_R1_H1_R1

/-!
# Step `Erdos102.erdos_102.variants.five.R1.H1.R1.H1.R1.H2`

Double counting of ordered pairs. Two distinct points lie on at most one line, so the sets of
ordered pairs of distinct points of `P` lying on a common line `L` are pairwise disjoint for
distinct lines. A line with more than three points of `P` carries at least `4 * 3 = 12` such
pairs, and there are only `n * n - n < n ^ 2` ordered pairs in total. (The hypothesis that every
line has fewer than five points is not needed.)
-/

open EuclideanGeometry

/-- Two lines that share two distinct points are equal. -/
private lemma line_eq_of_two_points {L L' : AffineSubspace ℝ ℝ²} (hL : IsLine L)
    (hL' : IsLine L') {a b : ℝ²} (ha : a ∈ L) (hb : b ∈ L) (ha' : a ∈ L') (hb' : b ∈ L')
    (hab : a ≠ b) : L = L' := by
  have hv : b -ᵥ a ≠ (0 : ℝ²) := vsub_ne_zero.mpr hab.symm
  have key : ∀ M : AffineSubspace ℝ ℝ², IsLine M → a ∈ M → b ∈ M →
      M.direction = Submodule.span ℝ {b -ᵥ a} := by
    intro M hM haM hbM
    have hM1 : Module.finrank ℝ M.direction = 1 := hM
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr
        (AffineSubspace.vsub_mem_direction hbM haM)
    · rw [finrank_span_singleton hv, hM1]
  exact AffineSubspace.ext_of_direction_eq
    ((key L hL ha hb).trans (key L' hL' ha' hb').symm) ⟨a, ha, ha'⟩

theorem OMA.solution : OMA.R_Erdos102_erdos_102_variants_five_R1_H1_R1_H1_R1.H2 := by
  intro P _ hP
  classical
  show 12 * {L : AffineSubspace ℝ ℝ² | IsLine L ∧ 3 < Erdos102.pointsOn P L}.ncard < P.card ^ 2
  set R := {L : AffineSubspace ℝ ℝ² | IsLine L ∧ 3 < Erdos102.pointsOn P L} with hR
  by_cases hfin : R.Finite
  swap
  · rw [Set.Infinite.ncard hfin, mul_zero]
    exact pow_pos hP 2
  rw [Set.ncard_eq_toFinset_card R hfin]
  set F := hfin.toFinset with hF
  let T : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L => (P.filter (· ∈ L)).offDiag
  have hsub : F.biUnion T ⊆ P.offDiag := by
    intro x hx
    simp only [Finset.mem_biUnion, T, Finset.mem_offDiag, Finset.mem_filter] at hx ⊢
    obtain ⟨L, _, ⟨h1, _⟩, ⟨h2, _⟩, h3⟩ := hx
    exact ⟨h1, h2, h3⟩
  have hdisj : ∀ L ∈ F, ∀ L' ∈ F, L ≠ L' → Disjoint (T L) (T L') := by
    intro L hL L' hL' hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [T, Finset.mem_offDiag, Finset.mem_filter] at hx hx'
    rw [hF, Set.Finite.mem_toFinset] at hL hL'
    exact hne (line_eq_of_two_points hL.1 hL'.1 hx.1.2 hx.2.1.2 hx'.1.2 hx'.2.1.2 hx.2.2)
  have hcard : (F.biUnion T).card = ∑ L ∈ F, (T L).card :=
    Finset.card_biUnion (fun L hL L' hL' hne => hdisj L hL L' hL' hne)
  have hle12 : ∀ L ∈ F, 12 ≤ (T L).card := by
    intro L hL
    rw [hF, Set.Finite.mem_toFinset] at hL
    have h4 : 3 < (P.filter (· ∈ L)).card := hL.2
    have hT : (T L).card = (P.filter (· ∈ L)).card * (P.filter (· ∈ L)).card
        - (P.filter (· ∈ L)).card := Finset.offDiag_card _
    have hm : 4 * (P.filter (· ∈ L)).card
        ≤ (P.filter (· ∈ L)).card * (P.filter (· ∈ L)).card := Nat.mul_le_mul_right _ h4
    omega
  have hsum : F.card • 12 ≤ ∑ L ∈ F, (T L).card := Finset.card_nsmul_le_sum F _ 12 hle12
  rw [smul_eq_mul] at hsum
  have hoff : P.offDiag.card = P.card * P.card - P.card := Finset.offDiag_card P
  have hle := Finset.card_le_card hsub
  rw [pow_two]
  have hpos : P.card ≤ P.card * P.card := Nat.le_mul_of_pos_left _ hP
  omega
