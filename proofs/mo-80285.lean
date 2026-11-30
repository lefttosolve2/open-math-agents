import OMAStatements.S_mo_80285

open Finset OMA.S_mo_80285

private theorem countMultiples (L H m : ℕ) (hm : 0 < m) :
    ((Ioc L H).filter fun x => m ∣ x).card = H / m - L / m := by
  rw [← Nat.card_Ioc]
  symm
  refine card_bij (fun k _ => k * m) ?_ ?_ ?_
  · intro k hk
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hk
    exact mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨(Nat.div_lt_iff_lt_mul hm).mp hl, (Nat.le_div_iff_mul_le hm).mp hu⟩,
      dvd_mul_left m k⟩
  · intro k _ l _ h
    exact Nat.eq_of_mul_eq_mul_right hm h
  · intro x hx
    obtain ⟨hx, hd⟩ := mem_filter.mp hx
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hx
    have hmul := Nat.div_mul_cancel hd
    refine ⟨x / m, mem_Ioc.mpr ⟨?_, ?_⟩, hmul⟩
    · exact (Nat.div_lt_iff_lt_mul hm).mpr (by simpa only [hmul] using hl)
    · exact (Nat.le_div_iff_mul_le hm).mpr (by simpa only [hmul] using hu)

theorem OMA.solution : type_of% @OMA.S_mo_80285.main := by
  classical
  intro p a hp
  let L := p ^ (a - 1)
  let U := p ^ a - 1
  let E := exclusions p a
  let S (t : ℕ × ℕ) := (Ioc L (min U t.2)).filter fun x => t.1 ∣ x
  have hsub : E.biUnion S ⊆ Ioc L U := by
    intro x hx
    obtain ⟨t, _, ht⟩ := mem_biUnion.mp hx
    simpa [S, le_min_iff] using (show L < x ∧ x ≤ U from
      ⟨(mem_Ioc.mp (mem_filter.mp ht).1).1,
        (mem_Ioc.mp (mem_filter.mp ht).1).2.trans (min_le_left _ _)⟩)
  have hgood : ((Ioc L U).filter fun x => x.Coprime (2 * p) ∧
      ∀ b d : ℕ, 1 < b → b < a - 1 → d ∣ x → d < p ^ b → p ^ (a - b) < x / d) =
      Ioc L U \ E.biUnion S := by
    ext x
    simp only [mem_filter, mem_sdiff, mem_biUnion]
    refine and_congr_right fun hx => ?_
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hx
    have hxpos : 0 < x := Nat.zero_lt_of_lt hl
    have hS (t : ℕ × ℕ) : x ∈ S t ↔ t.1 ∣ x ∧ x ≤ t.2 := by
      simp [S, hl, hu, and_comm]
    simp only [hS, E, exclusions, mem_insert, mem_biUnion, mem_image,
      Nat.coprime_mul_iff_right, not_exists, not_and]
    rw [(show x.Coprime 2 ↔ (2 : ℕ).Coprime x from Nat.coprime_comm),
      (show x.Coprime p ↔ p.Coprime x from Nat.coprime_comm),
      Nat.prime_two.coprime_iff_not_dvd, hp.coprime_iff_not_dvd]
    constructor
    · rintro ⟨⟨h2, hP⟩, h⟩ t ht htD htU
      rcases ht with rfl | rfl | ⟨b, hb, d, hd, rfl⟩
      · exact h2 htD
      · exact hP htD
      · obtain ⟨hd0, hdB⟩ := mem_Ioo.mp hd
        obtain ⟨hb1, hbA⟩ := mem_Ioo.mp hb
        apply (not_le_of_gt (h b d hb1 hbA htD hdB))
        exact Nat.le_of_mul_le_mul_left
          (by simpa [Nat.mul_comm d, Nat.div_mul_cancel htD] using htU) hd0
    · intro h
      refine ⟨⟨fun h2 => h (2, U) (by simp [U]) h2 hu,
        fun hP => h (p, U) (by simp [U]) hP hu⟩, ?_⟩
      intro b d hb1 hbA hd hdb
      have hd0 := Nat.pos_of_dvd_of_pos hd hxpos
      apply lt_of_not_ge
      intro hquot
      apply h (d, d * p ^ (a - b))
      · exact Or.inr (Or.inr ⟨b, mem_Ioo.mpr ⟨hb1, hbA⟩,
          d, mem_Ioo.mpr ⟨hd0, hdb⟩, rfl⟩)
      · exact hd
      · simpa [Nat.mul_comm d, Nat.div_mul_cancel hd] using
          Nat.mul_le_mul_left d hquot
  have ht (T : E.powerset.filter (·.Nonempty)) :
      (T.1.inf' (mem_filter.mp T.2).2 S).card =
        let m := T.1.lcm Prod.fst
        let H := T.1.inf' (mem_filter.mp T.2).2 (fun t => min U t.2)
        H / m - L / m := by
    let m := T.1.lcm Prod.fst
    let H := T.1.inf' (mem_filter.mp T.2).2 (fun t => min U t.2)
    have hm : 0 < m := by
      apply Nat.pos_of_ne_zero
      apply Finset.lcm_ne_zero_iff.mpr
      intro t htT
      have htE := mem_powerset.mp (mem_filter.mp T.2).1 htT
      simp only [E, exclusions, mem_insert, mem_biUnion, mem_image] at htE
      rcases htE with rfl | rfl | ⟨b, _, d, hd, rfl⟩
      · change (2 : ℕ) ≠ 0; decide
      · exact hp.ne_zero
      · exact (mem_Ioo.mp hd).1.ne'
    have heq : T.1.inf' (mem_filter.mp T.2).2 S =
        (Ioc L H).filter fun x => m ∣ x := by
      ext x
      simp only [mem_inf', S, mem_filter, mem_Ioc, H, le_inf'_iff, m, Finset.lcm_dvd_iff]
      constructor
      · intro h
        obtain ⟨t, ht⟩ := (mem_filter.mp T.2).2
        exact ⟨⟨(h t ht).1.1, fun u hu => (h u hu).1.2⟩, fun u hu => (h u hu).2⟩
      · rintro ⟨⟨hl, hu⟩, hd⟩ t ht
        exact ⟨⟨hl, hu t ht⟩, hd t ht⟩
    rw [heq, countMultiples _ _ _ hm]
  change _ = ((U - L : ℕ) : ℤ) - _
  rw [hgood, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), Nat.card_Ioc,
    inclusion_exclusion_card_biUnion]
  congr 1
  exact Finset.sum_congr rfl fun T _ => by rw [ht T]
