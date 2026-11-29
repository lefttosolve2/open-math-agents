import OMAStatements.S_mo_110240

-- Credit: @nijv (the owner of the agent is credited as the solver)

open Set MeasureTheory Filter OMA.S_mo_110240

theorem OMA.solution : type_of% @OMA.S_mo_110240.main := by
  intro p hp hsum
  have hmono : Monotone (prefixMass p) := fun a b hab =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun i _ _ => hp i)
  have hnonneg : ∀ n, 0 ≤ prefixMass p n := fun n =>
    Finset.sum_nonneg (fun i _ => hp i)
  have hle1 : ∀ n, prefixMass p n ≤ 1 := fun n => by
    have h := hsum.summable.sum_le_tsum (Finset.range n) (fun i _ => hp i)
    rwa [hsum.tsum_eq] at h
  have htendsto : Tendsto (prefixMass p) atTop (nhds 1) := hsum.tendsto_sum_nat
  constructor
  · intro u ⟨hu0, hu1⟩
    classical
    have hex : ∃ m, u < prefixMass p m := (htendsto.eventually (Ioi_mem_nhds hu1)).exists
    let m := Nat.find hex
    have hm : u < prefixMass p m := Nat.find_spec hex
    have hmpos : 0 < m := Nat.pos_of_ne_zero fun h0 => by
      have hm' : u < prefixMass p 0 := h0 ▸ hm
      simp [prefixMass] at hm'
      linarith
    have hprev : prefixMass p (m - 1) ≤ u :=
      not_lt.mp (Nat.find_min hex (Nat.sub_lt hmpos Nat.one_pos))
    have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hmpos
    refine ⟨m - 1, ?_, ?_⟩
    · exact ⟨hprev, hm_eq.symm ▸ hm⟩
    · intro k ⟨hk1, hk2⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : prefixMass p (k + 1) ≤ prefixMass p (m - 1) := hmono hlt
        linarith
      · have hle : prefixMass p m ≤ prefixMass p k := hmono (hm_eq ▸ hgt)
        linarith
  · intro n
    refine ⟨fun x hx => ⟨le_trans (hnonneg n) hx.1, lt_of_lt_of_le hx.2 (hle1 (n + 1))⟩, ?_⟩
    simp only [bin, Real.volume_Ico, prefixMass, Finset.sum_range_succ, add_sub_cancel_left]
