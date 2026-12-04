import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R1_H2_R1_H2_R1

theorem OMA.aux_lines_finite (U : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    (EuclideanGeometry.linesWithPointsFor k (U : Set (EuclideanSpace ℝ (Fin 2)))).Finite := by
  classical
  apply Set.Finite.subset ((U ×ˢ U).image (fun x => affineSpan ℝ {x.1, x.2})).finite_toSet
  rintro L ⟨⟨p, hp, q, hq, _, rfl⟩, _⟩
  rw [Finset.mem_coe, Finset.mem_image]
  exact ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩

theorem OMA.aux_erase_lines (U : Finset (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2))
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (hL : L ∈ EuclideanGeometry.linesWithPointsFor 4 (U : Set (EuclideanSpace ℝ (Fin 2))))
    (hp : p ∉ L) :
    L ∈ EuclideanGeometry.linesWithPointsFor 4 ((U.erase p : Finset (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  obtain ⟨⟨a, ha, b, hb, hne, rfl⟩, hc⟩ := hL
  have hap : a ≠ p := fun h => hp (h ▸ left_mem_affineSpan_pair ℝ a b)
  have hbp : b ≠ p := fun h => hp (h ▸ right_mem_affineSpan_pair ℝ a b)
  refine ⟨⟨a, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hap, ha⟩), b,
    Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hbp, hb⟩), hne, rfl⟩, ?_⟩
  have e : ((affineSpan ℝ {a, b} : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) ∩ ((U.erase p : Finset (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) =
      ((affineSpan ℝ {a, b} : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) ∩ (U : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.mem_coe, Finset.mem_erase]
    constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, fun h => hp (h ▸ h1), h3⟩
  show Set.ncard _ = 4
  rw [e]
  exact hc

theorem OMA.aux_core : ∀ (n : ℕ) (U : Finset (EuclideanSpace ℝ (Fin 2))), U.card ≤ n → ∀ d : ℕ,
    d * U.card < (EuclideanGeometry.linesWithPointsFor 4 (U : Set (EuclideanSpace ℝ (Fin 2)))).ncard →
    ∃ V ⊆ U, V.Nonempty ∧ ∀ p ∈ V,
      d ≤ ({L ∈ EuclideanGeometry.linesWithPointsFor 4 (V : Set (EuclideanSpace ℝ (Fin 2))) | p ∈ L}).ncard := by
  classical
  have hempty : ∀ U : Finset (EuclideanSpace ℝ (Fin 2)), U = ∅ →
      (EuclideanGeometry.linesWithPointsFor 4 (U : Set (EuclideanSpace ℝ (Fin 2)))).ncard = 0 := by
    intro U hU
    have : EuclideanGeometry.linesWithPointsFor 4 (U : Set (EuclideanSpace ℝ (Fin 2))) = ∅ := by
      ext L
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨p, hp, _⟩, _⟩
      rw [hU] at hp
      simp at hp
    rw [this, Set.ncard_empty]
  intro n
  induction n with
  | zero =>
    intro U hU d h
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hempty U hU0] at h
    omega
  | succ n ih =>
    intro U hU d h
    have hne : U.Nonempty := by
      by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty] at hcon
      rw [hempty U hcon] at h
      omega
    by_cases hall : ∀ p ∈ U,
        d ≤ ({L ∈ EuclideanGeometry.linesWithPointsFor 4 (U : Set (EuclideanSpace ℝ (Fin 2))) | p ∈ L}).ncard
    · exact ⟨U, Finset.Subset.refl U, hne, hall⟩
    · push Not at hall
      obtain ⟨p, hp, hdeg⟩ := hall
      have hsub : EuclideanGeometry.linesWithPointsFor 4 (U : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          EuclideanGeometry.linesWithPointsFor 4 ((U.erase p : Finset (EuclideanSpace ℝ (Fin 2))) :
            Set (EuclideanSpace ℝ (Fin 2))) ∪
          {L ∈ EuclideanGeometry.linesWithPointsFor 4 (U : Set (EuclideanSpace ℝ (Fin 2))) | p ∈ L} := by
        intro L hL
        by_cases hpL : p ∈ L
        · exact Or.inr ⟨hL, hpL⟩
        · exact Or.inl (OMA.aux_erase_lines U p L hL hpL)
      have hfin : (EuclideanGeometry.linesWithPointsFor 4 ((U.erase p : Finset (EuclideanSpace ℝ (Fin 2))) :
            Set (EuclideanSpace ℝ (Fin 2))) ∪
          {L ∈ EuclideanGeometry.linesWithPointsFor 4 (U : Set (EuclideanSpace ℝ (Fin 2))) | p ∈ L}).Finite :=
        Set.Finite.union (OMA.aux_lines_finite _ 4) ((OMA.aux_lines_finite U 4).subset (Set.sep_subset _ _))
      have h1 := Set.ncard_le_ncard hsub hfin
      have h2 := Set.ncard_union_le
        (EuclideanGeometry.linesWithPointsFor 4 ((U.erase p : Finset (EuclideanSpace ℝ (Fin 2))) :
            Set (EuclideanSpace ℝ (Fin 2))))
        {L ∈ EuclideanGeometry.linesWithPointsFor 4 (U : Set (EuclideanSpace ℝ (Fin 2))) | p ∈ L}
      have hcard : (U.erase p).card + 1 = U.card := Finset.card_erase_add_one hp
      have hmul : d * (U.erase p).card + d = d * U.card := by rw [← hcard]; ring
      obtain ⟨V, hV, hVne, hVd⟩ := ih (U.erase p) (by omega) d (by omega)
      exact ⟨V, hV.trans (Finset.erase_subset p U), hVne, hVd⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R1_H2_R1_H2_R1.H1 := by
  intro U d h
  exact OMA.aux_core U.card U le_rfl d h
