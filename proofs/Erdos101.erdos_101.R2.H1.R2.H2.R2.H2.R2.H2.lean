import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2

/-! Step Erdos101.erdos_101.R2.H1.R2.H2.R2.H2.R2.H2.
Two distinct lines meet in at most one point, so the ordered pairs of distinct lines of `A'`
through a point `p ∈ W0` are disjoint for distinct `p`. Each `p` carries at least `ρ n` lines,
hence at least `ρ n (ρ n - 1) ≥ ρ² n² / 2` such pairs once `ρ n ≥ 2`, and `|W0| ≥ ρ n`. -/

namespace OMA.P_Erdos101_R2_H1_R2_H2_R2_H2_R2_H2

open EuclideanGeometry

/-- A line through two distinct points of the plane is determined by any two of its points. -/
theorem line_eq_of_two {L L' : AffineSubspace ℝ ℝ²} {p q p' q' x y : ℝ²}
    (hL : L = line[ℝ, p, q]) (hL' : L' = line[ℝ, p', q']) (hxy : x ≠ y)
    (hx : x ∈ L) (hy : y ∈ L) (hx' : x ∈ L') (hy' : y ∈ L') : L = L' := by
  subst hL hL'
  rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hxy,
    ← affineSpan_pair_eq_of_mem_of_mem_of_ne hx' hy' hxy]

/-- Every member of `linesWithPointsFor k S` is spanned by two points. -/
theorem exists_pair {k : ℕ} {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor k S) : ∃ p q : ℝ², L = line[ℝ, p, q] := by
  obtain ⟨⟨p, -, q, -, -, hpq⟩, -⟩ := h
  exact ⟨p, q, hpq.symm⟩

/-- Real lower bound for `d (d - 1)` when `d ≥ x ≥ 1`. -/
theorem mul_pred_ge {d x : ℝ} (hx : 1 ≤ x) (hd : x ≤ d) : x * (x - 1) ≤ d * (d - 1) := by
  nlinarith

end OMA.P_Erdos101_R2_H1_R2_H2_R2_H2_R2_H2

open OMA.P_Erdos101_R2_H1_R2_H2_R2_H2_R2_H2 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2.H2 := by
  classical
  intro ρ hρ
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / ρ)
  refine ⟨N, fun S W0 W1 W2 W3 hS hW0 A' hA' hdeg => ?_⟩
  set n : ℝ := (S.card : ℝ)
  have hn : 2 ≤ ρ * n := by
    have : (N : ℝ) ≤ n := Nat.cast_le.mpr hS
    have := (div_le_iff₀ hρ).mp hN
    nlinarith
  let T : EuclideanSpace ℝ (Fin 2) → Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) ×
      AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
    fun p => (A'.filter (fun L => p ∈ L)).offDiag
  have hdisj : (W0 : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint T := by
    intro p _ p' _ hne
    refine Finset.disjoint_left.mpr fun P hP hP' => ?_
    simp only [T, Finset.mem_offDiag, Finset.mem_filter] at hP hP'
    obtain ⟨⟨h1, hp1⟩, ⟨h2, hp2⟩, h12⟩ := hP
    obtain ⟨⟨-, hq1⟩, ⟨-, hq2⟩, -⟩ := hP'
    obtain ⟨a, b, hab⟩ := exists_pair (hA' _ h1)
    obtain ⟨a', b', hab'⟩ := exists_pair (hA' _ h2)
    exact h12 (line_eq_of_two hab hab' hne hp1 hq1 hp2 hq2)
  have hsub : W0.biUnion T ⊆ (A' ×ˢ A').filter
      (fun P => P.1 ≠ P.2 ∧ ∃ p ∈ W0, p ∈ P.1 ∧ p ∈ P.2) := by
    intro P hP
    obtain ⟨p, hp, hPT⟩ := Finset.mem_biUnion.mp hP
    simp only [T, Finset.mem_offDiag, Finset.mem_filter] at hPT
    obtain ⟨⟨h1, hp1⟩, ⟨h2, hp2⟩, h12⟩ := hPT
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, h12, p, hp, hp1, hp2⟩
  have hcount : ((W0.biUnion T).card : ℝ) = ∑ p ∈ W0, ((T p).card : ℝ) := by
    rw [Finset.card_biUnion hdisj]; push_cast; rfl
  have hper : ∀ p ∈ W0, ρ * n * (ρ * n - 1) ≤ ((T p).card : ℝ) := by
    intro p hp
    have hd := hdeg p (by simp [hp])
    set d := (A'.filter (fun L => p ∈ L)).card
    have hT : ((T p).card : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
      simp only [T, Finset.offDiag_card]
      rw [Nat.cast_sub (Nat.le_mul_self d)]
      push_cast; ring
    rw [hT]
    exact mul_pred_ge (by linarith) hd
  have hsum : (W0.card : ℝ) * (ρ * n * (ρ * n - 1)) ≤ ∑ p ∈ W0, ((T p).card : ℝ) := by
    have := Finset.card_nsmul_le_sum W0 (fun p => ((T p).card : ℝ)) _ hper
    simpa [nsmul_eq_mul] using this
  have hfin : (ρ ^ 3 / 2) * n ^ 3 ≤ (W0.card : ℝ) * (ρ * n * (ρ * n - 1)) := by
    have hpos : 0 ≤ ρ * n * (ρ * n - 1) := by nlinarith
    have h1 : ρ * n * (ρ * n * (ρ * n - 1)) ≤ (W0.card : ℝ) * (ρ * n * (ρ * n - 1)) :=
      mul_le_mul_of_nonneg_right hW0 hpos
    have h2 : (ρ ^ 3 / 2) * n ^ 3 ≤ ρ * n * (ρ * n * (ρ * n - 1)) := by
      have hρn : 0 ≤ ρ * n := by linarith
      nlinarith [mul_nonneg hρn hρn]
    linarith
  calc (ρ ^ 3 / 2) * n ^ 3 ≤ ∑ p ∈ W0, ((T p).card : ℝ) := hfin.trans hsum
    _ = ((W0.biUnion T).card : ℝ) := hcount.symm
    _ ≤ _ := by exact_mod_cast Finset.card_le_card hsub
