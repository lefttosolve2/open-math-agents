import OMAReductions.R_Erdos96_erdos_96_R1
-- Step Erdos96.erdos_96.R1.H1: hypothesis H1 of reduction Erdos96.erdos_96.R1
-- Credit: @muhuuh

/-! The bridge from the coordinate bound to `Erdos96.erdos_96`. A convex-independent set `A` of
`n ≥ 1` points is enumerated as `P : Fin n → ℝ²` and translated so that `P 0` sits at the origin.
Translation keeps the points distinct and keeps barycentric convex independence, and every
unit-distance pair of `A` is the image of an ordered pair `i < j` at distance one. So
`unitDistNum A ≤ C * n`, hence the supremum is at most `C * n`, which is the `O(n)` bound. -/

open Filter Finset EuclideanGeometry

namespace OMA.Erdos96H1

theorem dist_eq_one_iff (a b : ℝ²) :
    dist a b = 1 ↔ (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = 1 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_eq_one]
  simp only [Real.dist_eq, sq_abs]

theorem bound (C : ℕ)
    (hC : ∀ (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → ℝ),
      x ⟨0, by omega⟩ = 0 → y ⟨0, by omega⟩ = 0 →
      (∀ i j : Fin n, i ≠ j → x i ≠ x j ∨ y i ≠ y j) →
      (∀ i : Fin n, ∀ w : Fin n → ℝ, (∀ j, 0 ≤ w j) → (∑ j, w j = 1) → w i = 0 →
        ∑ j, w j * x j ≠ x i ∨ ∑ j, w j * y j ≠ y i) →
      ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n =>
        p.1 < p.2 ∧ (x p.1 - x p.2) ^ 2 + (y p.1 - y p.2) ^ 2 = 1).card ≤ C * n)
    (A : Finset ℝ²) (hn : 1 ≤ A.card) (hA : ConvexIndep (A : Set ℝ²)) :
    unitDistNum A ≤ C * A.card := by
  classical
  let e : Fin A.card ≃ A := A.equivFin.symm
  let P : Fin A.card → ℝ² := fun i => (e i : ℝ²)
  have hPinj : Function.Injective P := fun i j h => e.injective (Subtype.ext h)
  have hPmem : ∀ i, P i ∈ A := fun i => (e i).2
  have hPsurj : ∀ a ∈ A, ∃ i, P i = a := fun a ha => ⟨e.symm ⟨a, ha⟩, by simp [P]⟩
  let p0 : ℝ² := P ⟨0, by omega⟩
  let x : Fin A.card → ℝ := fun i => P i 0 - p0 0
  let y : Fin A.card → ℝ := fun i => P i 1 - p0 1
  have hdist : ∀ i j, (x i - x j) ^ 2 + (y i - y j) ^ 2 =
      (P i 0 - P j 0) ^ 2 + (P i 1 - P j 1) ^ 2 := by
    intro i j; simp only [x, y]; ring
  have key := hC A.card hn x y (by simp [x, p0]) (by simp [y, p0]) ?_ ?_
  · refine le_trans ?_ key
    rw [unitDistNum]
    let f : Fin A.card × Fin A.card → Sym2 ℝ² := fun p => s(P p.1, P p.2)
    calc #{p ∈ A.sym2 | dist p.out.1 p.out.2 = 1}
        ≤ #(((Finset.univ ×ˢ Finset.univ).filter fun p : Fin A.card × Fin A.card =>
          p.1 < p.2 ∧ (x p.1 - x p.2) ^ 2 + (y p.1 - y p.2) ^ 2 = 1).image f) := by
          apply Finset.card_le_card
          intro d hd
          obtain ⟨hd_in, hd_unit⟩ := Finset.mem_filter.mp hd
          have hfst : d.out.1 ∈ A := (Finset.mem_sym2_iff.mp hd_in) _ (Sym2.out_fst_mem d)
          have hsnd : d.out.2 ∈ A := (Finset.mem_sym2_iff.mp hd_in) _ (Sym2.out_snd_mem d)
          obtain ⟨i, hi⟩ := hPsurj _ hfst
          obtain ⟨j, hj⟩ := hPsurj _ hsnd
          have hd_eq : s(P i, P j) = d := by rw [hi, hj]; exact Quot.out_eq d
          have hne : i ≠ j := by
            rintro rfl
            have h12 : d.out.1 = d.out.2 := hi.symm.trans hj
            rw [h12, dist_self] at hd_unit
            norm_num at hd_unit
          have hu : (x i - x j) ^ 2 + (y i - y j) ^ 2 = 1 := by
            rw [hdist, ← dist_eq_one_iff, hi, hj]; exact hd_unit
          rcases lt_or_gt_of_ne hne with h | h
          · exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨by simp, h, hu⟩, hd_eq⟩
          · refine Finset.mem_image.mpr ⟨(j, i), Finset.mem_filter.mpr ⟨by simp, h, ?_⟩, ?_⟩
            · rw [← hu]; ring
            · show s(P j, P i) = d
              rw [Sym2.eq_swap]; exact hd_eq
      _ ≤ _ := Finset.card_image_le
  · intro i j hij
    by_contra h
    push_neg at h
    apply hij
    apply hPinj
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · have := h.1; simp only [x] at this; linarith
    · have := h.2; simp only [y] at this; linarith
  · intro i w hw0 hw1 hwi
    by_contra h
    push_neg at h
    obtain ⟨hx, hy⟩ := h
    have hx' : ∑ j, w j * P j 0 = P i 0 := by
      have e1 : ∑ j, w j * x j = ∑ j, w j * P j 0 - (∑ j, w j) * p0 0 := by
        simp only [x, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [e1, hw1, one_mul] at hx
      simp only [x] at hx
      linarith
    have hy' : ∑ j, w j * P j 1 = P i 1 := by
      have e1 : ∑ j, w j * y j = ∑ j, w j * P j 1 - (∑ j, w j) * p0 1 := by
        simp only [y, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [e1, hw1, one_mul] at hy
      simp only [y] at hy
      linarith
    have hsum : ∑ j ∈ Finset.univ.erase i, w j • P j = P i := by
      rw [Finset.sum_erase _ (by simp [hwi])]
      refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
        exact hx'
      · simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
        exact hy'
    have hmem : ∑ j ∈ Finset.univ.erase i, w j • P j ∈ convexHull ℝ ((A : Set ℝ²) \ {P i}) := by
      apply (convex_convexHull ℝ _).sum_mem
      · intro j _; exact hw0 j
      · rw [Finset.sum_erase _ hwi]; exact hw1
      · intro j hj
        exact subset_convexHull ℝ _
          ⟨Finset.mem_coe.mpr (hPmem j), fun h => (Finset.ne_of_mem_erase hj) (hPinj h)⟩
    rw [hsum] at hmem
    exact hA (P i) (Finset.mem_coe.mpr (hPmem i)) hmem

end OMA.Erdos96H1

theorem OMA.solution : OMA.R_Erdos96_erdos_96_R1.H1 := by
  rintro ⟨C, hC⟩
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hle : Erdos96.maxConvexUnitDistances n ≤ C * n := by
    unfold Erdos96.maxConvexUnitDistances
    apply csSup_le'
    rintro _ ⟨A, hAc, hAi, rfl⟩
    have := OMA.Erdos96H1.bound C hC A (by omega) hAi
    rwa [hAc] at this
  exact_mod_cast hle
