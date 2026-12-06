import OMAStatements.S_arxiv_1812_10586

open OMA.S_arxiv_1812_10586

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_10586.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n f
    let S : Fin (n + 1) → Finset (Fin m) := fun j =>
      Finset.univ.filter fun i => (f i).val < j.val
    let gfun : Fin (n + 1) → Fin (m + 1) := fun j =>
      ⟨(S j).card, Nat.lt_succ_of_le (by
        simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (S j))⟩
    have hgmono : Monotone gfun := by
      intro j₁ j₂ hj
      change (S j₁).card ≤ (S j₂).card
      refine Finset.card_le_card fun i hi => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact lt_of_lt_of_le hi hj
    have hg0 : gfun 0 = 0 := by
      ext
      simp [gfun, S]
    have hglast : gfun (Fin.last n) = Fin.last m := by
      ext
      have huniv : S (Fin.last n) = Finset.univ := by
        ext i
        simp [S]
      simp [gfun, huniv]
    let g : Regular n m := ⟨⟨gfun, hgmono⟩, hg0, hglast⟩
    refine ⟨g, fun i j => ?_, fun g' hg' => ?_⟩
    · constructor
      · intro hfi
        have hsub : Finset.Iic i ⊆ S j := by
          intro i' hi'
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact lt_of_le_of_lt (f.monotone (Finset.mem_Iic.mp hi')) hfi
        have hcard := Finset.card_le_card hsub
        rw [Fin.card_Iic] at hcard
        exact hcard
      · intro hij
        by_contra hnot
        have hle : j.val ≤ (f i).val := Nat.le_of_not_lt hnot
        have hsub : S j ⊆ Finset.Iio i := by
          intro i' hi'
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
          rw [Finset.mem_Iio]
          by_contra hge
          have : i ≤ i' := le_of_not_gt hge
          exact absurd hi' (Nat.not_lt_of_ge (le_trans hle (f.monotone this)))
        have hcard := Finset.card_le_card hsub
        rw [Fin.card_Iio] at hcard
        exact absurd hij (not_lt_of_ge hcard)
    · ext j
      by_contra hne
      have hiff : ∀ i : Fin m, i.val < (g'.val j).val ↔ i.val < (g.val j).val := fun i =>
        (hg' i j).symm.trans (by
          constructor
          · intro hfi
            have hsub : Finset.Iic i ⊆ S j := by
              intro i' hi'
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              exact lt_of_le_of_lt (f.monotone (Finset.mem_Iic.mp hi')) hfi
            have hcard := Finset.card_le_card hsub
            rw [Fin.card_Iic] at hcard
            exact hcard
          · intro hij
            by_contra hnot
            have hle : j.val ≤ (f i).val := Nat.le_of_not_lt hnot
            have hsub : S j ⊆ Finset.Iio i := by
              intro i' hi'
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
              rw [Finset.mem_Iio]
              by_contra hge
              exact absurd hi' (Nat.not_lt_of_ge (le_trans hle (f.monotone (le_of_not_gt hge))))
            have hcard := Finset.card_le_card hsub
            rw [Fin.card_Iio] at hcard
            exact absurd hij (not_lt_of_ge hcard))
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hi_lt : (g'.val j).val < m := Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ (g.val j).isLt)
        have := (hiff ⟨(g'.val j).val, hi_lt⟩).mpr hlt
        exact lt_irrefl _ this
      · have hi_lt : (g.val j).val < m := Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ (g'.val j).isLt)
        have := (hiff ⟨(g.val j).val, hi_lt⟩).mp hlt
        exact lt_irrefl _ this
  · intro m n g
    let T : Fin m → Finset (Fin (n + 1)) := fun i =>
      Finset.univ.filter fun j => (g.val j).val ≤ i.val
    have h0_mem : ∀ i : Fin m, (0 : Fin (n + 1)) ∈ T i := by
      intro i
      simp [T, g.property.1]
    have hlast_not_mem : ∀ i : Fin m, Fin.last n ∉ T i := by
      intro i hmem
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, g.property.2,
        Fin.val_last] at hmem
      exact absurd i.isLt (not_lt_of_ge hmem)
    have hT_pos : ∀ i : Fin m, 1 ≤ (T i).card := fun i =>
      Finset.card_pos.mpr ⟨0, h0_mem i⟩
    have hT_le : ∀ i : Fin m, (T i).card ≤ n := by
      intro i
      have hss : T i ⊆ Finset.univ.erase (Fin.last n) := by
        intro j hj
        exact Finset.mem_erase.mpr ⟨fun h => hlast_not_mem i (h ▸ hj), Finset.mem_univ j⟩
      have hcard := Finset.card_le_card hss
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hcard
      simpa using hcard
    let ffun : Fin m → Fin n := fun i =>
      ⟨(T i).card - 1, by have := hT_pos i; have := hT_le i; omega⟩
    have hfmono : Monotone ffun := by
      intro i₁ i₂ hi
      change (T i₁).card - 1 ≤ (T i₂).card - 1
      apply Nat.sub_le_sub_right
      refine Finset.card_le_card fun j hj => ?_
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact le_trans hj hi
    let f : Singular m n := ⟨ffun, hfmono⟩
    have his : IsDual f g := by
      intro i j
      constructor
      · intro hfj
        by_contra hnot
        have hle : (g.val j).val ≤ i.val := Nat.le_of_not_lt hnot
        have hsub : Finset.Iic j ⊆ T i := by
          intro j' hj'
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
          exact le_trans (g.val.monotone (Finset.mem_Iic.mp hj')) hle
        have hcard := Finset.card_le_card hsub
        rw [Fin.card_Iic] at hcard
        change (T i).card - 1 < j.val at hfj
        omega
      · intro hij
        by_contra hnot
        have hle : j.val ≤ (f i).val := Nat.le_of_not_lt hnot
        have hsub : T i ⊆ Finset.Iio j := by
          intro j' hj'
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
          rw [Finset.mem_Iio]
          by_contra hge
          have : j ≤ j' := le_of_not_gt hge
          exact absurd (lt_of_lt_of_le hij (le_trans (g.val.monotone this) hj')) (lt_irrefl _)
        have hcard := Finset.card_le_card hsub
        rw [Fin.card_Iio] at hcard
        change j.val ≤ (T i).card - 1 at hle
        have := hT_pos i
        omega
    refine ⟨f, his, fun f' hf' => ?_⟩
    ext i
    by_contra hne
    have hiff : ∀ j : Fin (n + 1), (f' i).val < j.val ↔ (f i).val < j.val := fun j =>
      (hf' i j).trans (his i j).symm
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hj_lt : (f i).val < n + 1 := Nat.lt_succ_of_lt (f i).isLt
      have := (hiff ⟨(f i).val, hj_lt⟩).mp hlt
      exact lt_irrefl _ this
    · have hj_lt : (f' i).val < n + 1 := Nat.lt_succ_of_lt (f' i).isLt
      have := (hiff ⟨(f' i).val, hj_lt⟩).mpr hlt
      exact lt_irrefl _ this
  · intro m i j
    rfl
  · intro m n k f g f' g' hfg hfg' i j
    exact (hfg' (f i) j).trans (hfg i (g'.val j))
