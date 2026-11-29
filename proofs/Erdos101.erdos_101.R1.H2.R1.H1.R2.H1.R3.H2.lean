import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R3

-- Step Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R3
-- Credit: @Oceanswave

open EuclideanGeometry

private lemma vertical_collinear (p₀ : ℝ²) (A : Set ℝ²) (hA : ∀ q ∈ A, q 0 = p₀ 0) :
    Collinear ℝ A := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p₀, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), fun q hq => ⟨q 1 - p₀ 1, ?_⟩⟩
  ext i
  fin_cases i
  · simp [hA q hq]
  · simp

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R3.H2 := by
  classical
  intro S hnc
  have hfiber : ∀ p ∈ S, (S.filter (fun q => p 0 = q 0)).card ≤ 4 := by
    intro p hp
    by_contra hgt
    have h5 : 5 ≤ (S.filter (fun q => p 0 = q 0)).card := by omega
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq h5
    have hAS : (A : Set ℝ²) ⊆ (S : Set ℝ²) := by
      intro q hq
      exact Finset.mem_coe.mpr (Finset.mem_filter.mp (hAsub (Finset.mem_coe.mp hq))).1
    have hAncard : (A : Set ℝ²).ncard = 5 := by
      rw [Set.ncard_coe_finset, hAcard]
    have hcol : Collinear ℝ (A : Set ℝ²) :=
      vertical_collinear p (A : Set ℝ²) fun q hq =>
        (Finset.mem_filter.mp (hAsub (Finset.mem_coe.mp hq))).2.symm
    exact hnc (A : Set ℝ²) hAS A.finite_toSet hAncard hcol
  have hcard_eq : ((S ×ˢ S).filter (fun v => v.1 0 = v.2 0)).card =
      ∑ p ∈ S, (S.filter (fun q => p 0 = q 0)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := S)
      (fun v hv => (Finset.mem_product.mp (Finset.mem_filter.mp hv).1).1)]
    refine Finset.sum_congr rfl fun p hp => ?_
    refine Finset.card_bij (fun v _ => v.2) ?_ ?_ ?_
    · intro v hv
      obtain ⟨hvF, hvp⟩ := Finset.mem_filter.mp hv
      obtain ⟨hvP, hv0⟩ := Finset.mem_filter.mp hvF
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hvP).2, hvp ▸ hv0⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      have h1 := (Finset.mem_filter.mp hv₁).2
      have h2 := (Finset.mem_filter.mp hv₂).2
      exact Prod.ext (h1.trans h2.symm) heq
    · intro q hq
      obtain ⟨hqS, hq0⟩ := Finset.mem_filter.mp hq
      exact ⟨(p, q), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hqS⟩, hq0⟩, rfl⟩, rfl⟩
  rw [hcard_eq]
  calc ∑ p ∈ S, (S.filter (fun q => p 0 = q 0)).card
      ≤ ∑ _p ∈ S, 4 := Finset.sum_le_sum hfiber
    _ = 4 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
