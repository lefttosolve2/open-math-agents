import OMAStatements.S_arxiv_2202_08169

open OMA.S_arxiv_2202_08169 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2202_08169.main := by
  intro G _ g
  constructor
  · intro hfin
    refine ⟨(Nat.card G : ℤ), by exact_mod_cast Nat.card_pos, fun n => ?_⟩
    have : powerWord g (n + Nat.card G) = powerWord g n := by
      unfold powerWord
      congr 1
      refine List.map_congr_left (fun x _ => ?_)
      rw [zpow_add, zpow_natCast, pow_card_eq_one', mul_one]
    rw [this]
  · intro hres n hn
    haveI := hres
    obtain ⟨H, hH⟩ := Group.exists_finiteIndexNormalSubgroup_notMem (powerWord g n) hn
    haveI : H.toSubgroup.Normal := H.isNormal'
    haveI : H.toSubgroup.FiniteIndex := H.isFiniteIndex'
    set m := H.toSubgroup.index
    have hm : 0 < m := Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero)
    refine ⟨(m : ℤ), by exact_mod_cast hm, fun j hj => hH ?_⟩
    have hmk : ∀ (l : List G) (k : ℤ),
        (QuotientGroup.mk (powerWord l k) : G ⧸ H.toSubgroup) =
          (l.map (fun x => (QuotientGroup.mk x : G ⧸ H.toSubgroup) ^ k)).prod := by
      intro l k
      unfold powerWord
      rw [← QuotientGroup.mk'_apply, map_list_prod, List.map_map]
      congr 1
    have hx : ∀ x : G, (QuotientGroup.mk x : G ⧸ H.toSubgroup) ^ (n + m * j) =
        (QuotientGroup.mk x : G ⧸ H.toSubgroup) ^ n := by
      intro x
      have h1 : (QuotientGroup.mk x : G ⧸ H.toSubgroup) ^ m = 1 := by
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
        exact Subgroup.pow_index_mem _ x
      rw [zpow_add, zpow_mul, zpow_natCast, h1, one_zpow, mul_one]
    have h2 : (QuotientGroup.mk (powerWord g n) : G ⧸ H.toSubgroup) = 1 := by
      rw [hmk]
      have := hmk g (n + m * j)
      rw [hj] at this
      simp only [hx] at this
      rw [← this]
      rfl
    rwa [QuotientGroup.eq_one_iff] at h2
