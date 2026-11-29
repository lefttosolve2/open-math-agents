import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R2

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R2
-- Credit: @joffewilliam
-- Parallel four-point lines are disjoint, so there are at most |S| / 4 of them.

open EuclideanGeometry Finset
open scoped Classical Affine

namespace OMA.Parallel

/-- Four-point lines that are level sets of one linear form are packed by disjointness. -/
lemma pack (α β : ℝ) (hβ : β ≠ 0) (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ α * p 0 + β * p 1 = α * q 0 + β * q 1) :
    A.card ≤ S.card / 4 := by
  have level : ∀ L ∈ A, ∃ c : ℝ, ∀ r : ℝ², r ∈ L ↔ α * r 0 + β * r 1 = c := by
    intro L hL
    obtain ⟨h4, p, _, q, _, hp, hq, hpq, hpqc⟩ := hA L hL
    dsimp only [linesWithPointsFor] at h4
    obtain ⟨⟨a, _, b, _, _, hab⟩, _⟩ := h4
    have hLpq : line[ℝ, p, q] = L := by
      refine Eq.trans ?_ hab
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne (by rw [hab]; exact hp) (by rw [hab]; exact hq) hpq
    have h0 : q 0 - p 0 ≠ 0 := by
      intro h
      have h00 : q 0 = p 0 := sub_eq_zero.1 h
      have h11 : q 1 = p 1 := by
        rw [h00] at hpqc
        exact (mul_left_cancel₀ hβ (add_left_cancel hpqc)).symm
      apply hpq
      ext i
      fin_cases i
      · exact h00.symm
      · exact h11.symm
    refine ⟨α * p 0 + β * p 1, fun r => ?_⟩
    have hmem : r ∈ L ↔ ∃ t : ℝ, t • (q - p) = r - p := by
      rw [← hLpq]
      have h := vadd_left_mem_affineSpan_pair (k := ℝ) (p₁ := p) (p₂ := q) (v := r - p)
      simpa only [vsub_eq_sub, vadd_eq_add, sub_add_cancel] using h
    rw [hmem]
    constructor
    · rintro ⟨t, ht⟩
      have e0 : t * (q 0 - p 0) = r 0 - p 0 := by
        simpa using congrArg (fun v : ℝ² => v 0) ht
      have e1 : t * (q 1 - p 1) = r 1 - p 1 := by
        simpa using congrArg (fun v : ℝ² => v 1) ht
      linear_combination (-α) * e0 + (-β) * e1 - t * hpqc
    · intro hr
      refine ⟨(r 0 - p 0) / (q 0 - p 0), ?_⟩
      have e0 : (r 0 - p 0) / (q 0 - p 0) * (q 0 - p 0) = r 0 - p 0 := div_mul_cancel₀ _ h0
      have e1 : (r 0 - p 0) / (q 0 - p 0) * (q 1 - p 1) = r 1 - p 1 := by
        apply mul_left_cancel₀ hβ
        linear_combination (-((r 0 - p 0) / (q 0 - p 0))) * hpqc - α * e0 - hr
      ext i
      fin_cases i
      · simpa using e0
      · simpa using e1
  set T : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => S.filter (fun r => r ∈ L) with hT
  have h4 : ∀ L ∈ A, (T L).card = 4 := by
    intro L hL
    have h := (hA L hL).1
    dsimp only [linesWithPointsFor] at h
    have e : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((T L : Finset ℝ²) : Set ℝ²) := by
      ext r
      simp [hT, and_comm]
    have h2 := h.2
    rwa [e, Set.ncard_coe_finset] at h2
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint T := by
    intro L₁ h1 L₂ h2 hne
    show Disjoint (T L₁) (T L₂)
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    apply hne
    obtain ⟨c1, hc1⟩ := level L₁ (Finset.mem_coe.1 h1)
    obtain ⟨c2, hc2⟩ := level L₂ (Finset.mem_coe.1 h2)
    have a1 := (hc1 s).1 (Finset.mem_filter.1 hs1).2
    have a2 := (hc2 s).1 (Finset.mem_filter.1 hs2).2
    have hc : c1 = c2 := a1.symm.trans a2
    ext r
    rw [hc1 r, hc2 r, hc]
  have hsub : A.biUnion T ⊆ S := by
    intro s hs
    obtain ⟨L, _, hsL⟩ := Finset.mem_biUnion.1 hs
    exact (Finset.mem_filter.1 hsL).1
  have h := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul] at h
  exact (Nat.le_div_iff_mul_le (by norm_num)).2 h

end OMA.Parallel

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R2.H2 := by
  intro S A hA
  refine OMA.Parallel.pack 1 (-2) (by norm_num) S A (fun L hL => ?_)
  obtain ⟨h4, p, hp, q, hq, hpL, hqL, hpq, h⟩ := hA L hL
  exact ⟨h4, p, hp, q, hq, hpL, hqL, hpq, by linarith⟩
