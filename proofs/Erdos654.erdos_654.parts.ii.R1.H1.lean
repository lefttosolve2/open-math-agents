import OMAReductions.R_Erdos654_erdos_654_parts_ii_R1

-- Credit: @Oceanswave
/-! Coordinate squared-distance and `NoFourConcyclic` bridge
(`Erdos654.erdos_654.parts.ii.R1.H1`). -/

open Filter Finset EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos654_erdos_654_parts_ii_R1.H1 := by
  rintro ⟨d, N, hd1, hH2⟩
  refine ⟨1 / (d : ℝ), by positivity, ?_⟩
  rw [eventually_atTop]
  refine ⟨N, fun n hn A hAcard hno4 => ?_⟩
  let e : {p : ℝ² // p ∈ A} ≃ Fin n :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hAcard])
  let x : Fin n → ℝ := fun i => (e.symm i).1 0
  let y : Fin n → ℝ := fun i => (e.symm i).1 1
  have hdist_pts : ∀ i j : Fin n, i ≠ j → (x i, y i) ≠ (x j, y j) := by
    intro i j hij heq
    apply hij
    apply e.symm.injective
    apply Subtype.ext
    ext k
    fin_cases k
    · exact congrArg Prod.fst heq
    · exact congrArg Prod.snd heq
  have hcircle : ∀ cx cy r2 : ℝ, (Finset.univ.filter fun i : Fin n =>
      (x i - cx) ^ 2 + (y i - cy) ^ 2 = r2).card ≤ 3 := by
    intro cx cy r2
    by_contra hgt
    have hge4 : 4 ≤ (Finset.univ.filter fun i : Fin n =>
        (x i - cx) ^ 2 + (y i - cy) ^ 2 = r2).card := by omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge4
    have hnonneg : 0 ≤ r2 := by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hi' := (Finset.mem_filter.mp (hSsub hi)).2
      nlinarith [sq_nonneg (x i - cx), sq_nonneg (y i - cy)]
    let T : Finset ℝ² := S.image fun i => (e.symm i).1
    have hT_sub : (T : Set ℝ²) ⊆ (A : Set ℝ²) := by
      intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      exact (e.symm i).2
    have hT_ncard : (T : Set ℝ²).ncard = 4 := by
      rw [Set.ncard_coe_finset]
      dsimp only [T]
      rw [Finset.card_image_of_injective S (fun i j h => e.symm.injective (Subtype.ext h)), hScard]
    let c : ℝ² := !₂[cx, cy]
    refine hno4 (T : Set ℝ²) hT_sub hT_ncard ⟨c, Real.sqrt r2, ?_⟩
    rintro p hp
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    have hi_eq := (Finset.mem_filter.mp (hSsub hiS)).2
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    have hc0 : c 0 = cx := by simp [c]
    have hc1 : c 1 = cy := by simp [c]
    rw [hc0, hc1]
    exact congrArg Real.sqrt hi_eq
  obtain ⟨i, hi_lt⟩ := hH2 n hn x y hdist_pts hcircle
  refine ⟨(e.symm i).1, (e.symm i).2, ?_⟩
  have hcard_eq :
      ((Finset.univ.erase i).image fun j : Fin n => (x j - x i) ^ 2 + (y j - y i) ^ 2).card =
      distinctDistancesFrom A (e.symm i).1 := by
    unfold distinctDistancesFrom
    have h1 :
        ((Finset.univ.erase i).image fun j : Fin n => (x j - x i) ^ 2 + (y j - y i) ^ 2) =
        ((A.erase (e.symm i).1).image fun p => dist p (e.symm i).1).image (fun r => r ^ 2) := by
      ext s
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨j, hji, rfl⟩
        refine ⟨dist (e.symm j).1 (e.symm i).1, ⟨(e.symm j).1, ⟨?_, (e.symm j).2⟩, rfl⟩, ?_⟩
        · intro heq; exact hji (e.symm.injective (Subtype.ext heq))
        · rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
      · rintro ⟨_, ⟨p, ⟨hpi, hpA⟩, rfl⟩, rfl⟩
        let j := e ⟨p, hpA⟩
        have hji : j ≠ i := fun h => hpi (by
          have := congrArg e.symm h
          simpa [j] using congrArg Subtype.val this)
        refine ⟨j, hji, ?_⟩
        have hp_eq : (e.symm j).1 = p := by simp [j]
        rw [← hp_eq, EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    rw [h1]
    convert Finset.card_image_of_injOn (f := fun r : ℝ => r ^ 2) ?_
    intro r₁ hr₁ r₂ hr₂ heq
    obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr₁)
    obtain ⟨p₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr₂)
    have hnn1 : 0 ≤ dist p₁ (e.symm i).1 := dist_nonneg
    have hnn2 : 0 ≤ dist p₂ (e.symm i).1 := dist_nonneg
    nlinarith
  rw [hcard_eq] at hi_lt
  have hreal : (((d + 3 : ℕ) : ℝ) * (n : ℝ)) < (3 : ℝ) * (d : ℝ) * (distinctDistancesFrom A (e.symm i).1 : ℝ) := by
    exact_mod_cast hi_lt
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hcoef : (1 / 3 + 1 / (d : ℝ)) * (3 * (d : ℝ)) = (d : ℝ) + 3 := by field_simp
  have hreal' : ((d : ℝ) + 3) * (n : ℝ) < (3 * (d : ℝ)) * (distinctDistancesFrom A (e.symm i).1 : ℝ) := by
    push_cast at hreal; linarith
  nlinarith
