import OMAStatements.S_mse_2347403

theorem OMA.solution : type_of% @OMA.S_mse_2347403.main := by
  intro q hq_mono hq_range
  have h3 : 3 ∈ Set.range q := (hq_range 3).mp (by norm_num)
  have h5 : 5 ∈ Set.range q := (hq_range 5).mp (by norm_num)
  rcases h3 with ⟨i₀, hi₀⟩
  rcases h5 with ⟨i₁, hi₁⟩
  have hi₀_lt_i₁ : i₀ < i₁ := hq_mono.lt_iff_lt.mp (by omega)
  refine ⟨8, fun k hk => ?_⟩
  have hi₀_lt_k : i₀ < k := hq_mono.lt_iff_lt.mp (by omega)
  have hi₁_lt_k : i₁ < k := hq_mono.lt_iff_lt.mp (by omega)
  have hk2 : 2 ≤ k := by omega
  have h_sub :
      ((Finset.range k).filter (fun i => q i + 2 ≤ q k)).sum q ≤
        (Finset.range k).sum q :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hi₀_mem : i₀ ∈ Finset.range k := Finset.mem_range.mpr hi₀_lt_k
  have hi₁_mem : i₁ ∈ (Finset.range k).erase i₀ :=
    Finset.mem_erase.mpr ⟨Nat.ne_of_gt hi₀_lt_i₁, Finset.mem_range.mpr hi₁_lt_k⟩
  have h_split1 :
      (Finset.range k).sum q =
        q i₀ + ((Finset.range k).erase i₀).sum q :=
    (Finset.add_sum_erase (Finset.range k) q hi₀_mem).symm
  have h_split2 :
      ((Finset.range k).erase i₀).sum q =
        q i₁ + (((Finset.range k).erase i₀).erase i₁).sum q :=
    (Finset.add_sum_erase ((Finset.range k).erase i₀) q hi₁_mem).symm
  have h_rest :
      (((Finset.range k).erase i₀).erase i₁).sum q ≤
        (((Finset.range k).erase i₀).erase i₁).card * q k := by
    calc
      (((Finset.range k).erase i₀).erase i₁).sum q
          ≤ (((Finset.range k).erase i₀).erase i₁).sum (fun _ => q k) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_range : i ∈ Finset.range k :=
              Finset.erase_subset _ _ (Finset.erase_subset _ _ hi)
            exact (hq_mono (Finset.mem_range.mp hi_range)).le
      _ = (((Finset.range k).erase i₀).erase i₁).card * q k :=
            Finset.sum_const _
  have h_card :
      (((Finset.range k).erase i₀).erase i₁).card = k - 2 := by
    rw [Finset.card_erase_of_mem hi₁_mem, Finset.card_erase_of_mem hi₀_mem, Finset.card_range]
    omega
  have h_mul : q k + (k - 2) * q k = (k - 1) * q k := by
    have hk1 : 1 + (k - 2) = k - 1 := by omega
    calc
      q k + (k - 2) * q k = 1 * q k + (k - 2) * q k := by ring
      _ = (1 + (k - 2)) * q k := (Nat.add_mul 1 (k - 2) (q k)).symm
      _ = (k - 1) * q k := by rw [hk1]
  calc
    ((Finset.range k).filter (fun i => q i + 2 ≤ q k)).sum q
        ≤ (Finset.range k).sum q := h_sub
    _ = q i₀ + (q i₁ + (((Finset.range k).erase i₀).erase i₁).sum q) := by
          rw [h_split1, h_split2]
    _ ≤ 3 + (5 + (k - 2) * q k) := by
          rw [hi₀, hi₁]
          have := h_rest
          rw [h_card] at this
          omega
    _ ≤ q k + (k - 2) * q k := by omega
    _ = (k - 1) * q k := h_mul
