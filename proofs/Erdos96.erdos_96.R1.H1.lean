import OMAReductions.R_Erdos96_erdos_96_R1

-- Credit: @Oceanswave
/-! `sSup` elimination, origin anchoring, `Sym2`-to-ordered-pair bijection, and barycentric
`ConvexIndep` unpacking bridge (`Erdos96.erdos_96.R1.H1`). -/

open Filter EuclideanGeometry
open scoped Classical

private lemma dist_sq_eq_coords (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

theorem OMA.solution : OMA.R_Erdos96_erdos_96_R1.H1 := by
  rintro ⟨C, hC⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C : ℝ), eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  have hle_nat : Erdos96.maxConvexUnitDistances n ≤ C * n := by
    unfold Erdos96.maxConvexUnitDistances
    by_cases hne : (Erdos96.convexUnitDistanceCounts n).Nonempty
    · refine csSup_le hne ?_
      rintro _ ⟨A, hAcard, hAconv, rfl⟩
      let e : Fin n ≃ A := (Fintype.equivFinOfCardEq (by simpa using hAcard)).symm
      let P : Fin n → ℝ² := fun i => (e i).1
      have hP_inj : Function.Injective P := fun i j h => e.injective (Subtype.ext h)
      have hP_mem : ∀ i : Fin n, P i ∈ A := fun i => (e i).2
      let p₀ : ℝ² := P ⟨0, by omega⟩
      let x : Fin n → ℝ := fun i => P i 0 - p₀ 0
      let y : Fin n → ℝ := fun i => P i 1 - p₀ 1
      have hx0 : x ⟨0, by omega⟩ = 0 := sub_self _
      have hy0 : y ⟨0, by omega⟩ = 0 := sub_self _
      have hxy_dist : ∀ i j : Fin n,
          (x i - x j) ^ 2 + (y i - y j) ^ 2 = dist (P i) (P j) ^ 2 := by
        intro i j
        rw [dist_sq_eq_coords]
        dsimp only [x, y]
        ring
      have hxy_inj : ∀ i j : Fin n, i ≠ j → x i ≠ x j ∨ y i ≠ y j := by
        intro i j hij
        by_contra h
        push Not at h
        have hsq := hxy_dist i j
        rw [h.1, h.2, sub_self, sub_self] at hsq
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsq
        exact hij (hP_inj (dist_eq_zero.mp (sq_eq_zero_iff.mp hsq.symm)))
      have hxy_conv : ∀ i : Fin n, ∀ w : Fin n → ℝ, (∀ j, 0 ≤ w j) → (∑ j, w j = 1) → w i = 0 →
          ∑ j, w j * x j ≠ x i ∨ ∑ j, w j * y j ≠ y i := by
        intro i w hw_nn hw_sum hwi
        by_contra h
        push Not at h
        have hsum_coord : ∀ (t : Finset (Fin n)) (c : Fin 2),
            (∑ j ∈ t, w j • P j) c = ∑ j ∈ t, w j * P j c := by
          intro t c
          induction t using Finset.induction_on with
          | empty => simp
          | insert a t ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            rw [ih]
        have hsum_P : ∑ j : Fin n, w j • P j = P i := by
          ext c
          rw [hsum_coord Finset.univ c]
          fin_cases c
          · calc
              ∑ j : Fin n, w j * P j 0
                  = ∑ j : Fin n, (w j * x j + w j * p₀ 0) := by
                    refine Finset.sum_congr rfl fun j _ => ?_; dsimp only [x]; ring
              _ = (∑ j : Fin n, w j * x j) + (∑ j : Fin n, w j) * p₀ 0 := by
                    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
              _ = P i 0 := by rw [h.1, hw_sum]; dsimp only [x]; ring
          · calc
              ∑ j : Fin n, w j * P j 1
                  = ∑ j : Fin n, (w j * y j + w j * p₀ 1) := by
                    refine Finset.sum_congr rfl fun j _ => ?_; dsimp only [y]; ring
              _ = (∑ j : Fin n, w j * y j) + (∑ j : Fin n, w j) * p₀ 1 := by
                    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
              _ = P i 1 := by rw [h.2, hw_sum]; dsimp only [y]; ring
        have hsum_erase : ∑ j ∈ Finset.univ.erase i, w j = 1 := by
          rw [← Finset.add_sum_erase Finset.univ w (Finset.mem_univ i), hwi, zero_add] at hw_sum
          exact hw_sum
        have hcomb_erase : ∑ j ∈ Finset.univ.erase i, w j • P j = P i := by
          rw [← Finset.add_sum_erase Finset.univ (fun j => w j • P j) (Finset.mem_univ i), hwi,
            zero_smul, zero_add] at hsum_P
          exact hsum_P
        have hmem_hull : P i ∈ convexHull ℝ ((A : Set ℝ²) \ {P i}) := by
          have hmem : ∑ j ∈ Finset.univ.erase i, w j • P j ∈
              convexHull ℝ ((A : Set ℝ²) \ {P i}) := by
            refine (convex_convexHull ℝ ((A : Set ℝ²) \ {P i})).sum_mem
              (fun j _ => hw_nn j) hsum_erase ?_
            intro j hj
            refine subset_convexHull ℝ _ ?_
            refine ⟨Finset.mem_coe.mpr (hP_mem j), ?_⟩
            simp only [Set.mem_singleton_iff]
            exact fun heq => (Finset.mem_erase.mp hj).1 (hP_inj heq)
          rwa [hcomb_erase] at hmem
        exact hAconv (P i) (Finset.mem_coe.mpr (hP_mem i)) hmem_hull
      -- Bijection between ordered unit pairs and unitDistNum A
      let Ord := (Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n =>
        p.1 < p.2 ∧ (x p.1 - x p.2) ^ 2 + (y p.1 - y p.2) ^ 2 = 1
      let Sym := A.sym2.filter fun q : Sym2 ℝ² => dist q.out.1 q.out.2 = 1
      have hcard_eq : Sym.card = Ord.card := by
        symm
        refine Finset.card_bij (fun p _ => s(P p.1, P p.2)) ?_ ?_ ?_
        · intro p hp
          simp only [Ord, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
          simp only [Sym, Finset.mem_filter, Finset.mem_sym2_iff]
          refine ⟨?_, ?_⟩
          · intro v hv
            rcases Sym2.mem_iff.mp hv with rfl | rfl
            · exact hP_mem p.1
            · exact hP_mem p.2
          · have hdist1 : dist (P p.1) (P p.2) = 1 := by
              have hsq := hxy_dist p.1 p.2
              rw [hp.2] at hsq
              nlinarith [dist_nonneg (x := P p.1) (y := P p.2)]
            have hout : s((s(P p.1, P p.2)).out.1, (s(P p.1, P p.2)).out.2) = s(P p.1, P p.2) :=
              Quot.out_eq _
            rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2, hdist1]
            · rw [h1, h2, dist_comm, hdist1]
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Ord, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp₁ hp₂
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Prod.ext (hP_inj h1) (hP_inj h2)
          · have hlt1 : p₁.1 < p₁.2 := hp₁.1
            have hlt2 : p₂.1 < p₂.2 := hp₂.1
            have e1 : p₁.1 = p₂.2 := hP_inj h1
            have e2 : p₁.2 = p₂.1 := hP_inj h2
            omega
        · intro q hq
          simp only [Sym, Finset.mem_filter, Finset.mem_sym2_iff] at hq
          have hout : s(q.out.1, q.out.2) = q := Quot.out_eq q
          have hm1 : q.out.1 ∈ A := by
            have h : q.out.1 ∈ s(q.out.1, q.out.2) := Sym2.mem_mk_left _ _
            rw [hout] at h
            exact hq.1 _ h
          have hm2 : q.out.2 ∈ A := by
            have h : q.out.2 ∈ s(q.out.1, q.out.2) := Sym2.mem_mk_right _ _
            rw [hout] at h
            exact hq.1 _ h
          let i₁ := e.symm ⟨q.out.1, hm1⟩
          let i₂ := e.symm ⟨q.out.2, hm2⟩
          have hP1 : P i₁ = q.out.1 := congrArg Subtype.val (e.apply_symm_apply ⟨q.out.1, hm1⟩)
          have hP2 : P i₂ = q.out.2 := congrArg Subtype.val (e.apply_symm_apply ⟨q.out.2, hm2⟩)
          have hne : i₁ ≠ i₂ := by
            intro heq
            have hdist0 : dist q.out.1 q.out.2 = 0 := by
              rw [← hP1, ← hP2, heq, dist_self]
            linarith [hq.2]
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · refine ⟨(i₁, i₂), ?_, by rw [hP1, hP2, hout]⟩
            simp only [Ord, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
            exact ⟨hlt, by rw [hxy_dist, hP1, hP2, hq.2]; norm_num⟩
          · refine ⟨(i₂, i₁), ?_, by rw [hP1, hP2, Sym2.eq_swap, hout]⟩
            simp only [Ord, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
            exact ⟨hgt, by rw [hxy_dist, hP1, hP2, dist_comm, hq.2]; norm_num⟩
      have hunit : unitDistNum A = Sym.card := rfl
      rw [hunit, hcard_eq]
      exact hC n hn x y hx0 hy0 hxy_inj hxy_conv
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      simp
  have hle_r : (Erdos96.maxConvexUnitDistances n : ℝ) ≤ (C : ℝ) * (n : ℝ) := by
    exact_mod_cast hle_nat
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact hle_r
