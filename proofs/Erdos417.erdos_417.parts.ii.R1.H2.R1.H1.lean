import OMAReductions.R_Erdos417_erdos_417_parts_ii_R1_H2_R1

/-!
Proof of `OMA.R_Erdos417_erdos_417_parts_ii_R1_H2_R1.H1`.
-/

theorem OMA.solution : OMA.R_Erdos417_erdos_417_parts_ii_R1_H2_R1.H1 := by
  classical
  intro h
  dsimp only
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m0, hm0⟩ := exists_nat_gt (1 / ε)
  set m : ℕ := m0 + 1
  have hm1 : 1 ≤ m := Nat.succ_pos m0
  have hm_gt : 1 / ε < (m : ℝ) := by
    have : (m0 : ℝ) < (m : ℝ) := by
      simp [m]
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  obtain ⟨N, hN1, hN⟩ := h m hm1
  refine ⟨(N : ℝ), fun x hx => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg N) hx
  set n : ℕ := ⌊x⌋₊
  have hNn : N ≤ n := Nat.le_floor hx
  have hn1 : 1 ≤ n := le_trans hN1 hNn
  set S : Finset ℕ := (Finset.Icc 1 n).image Nat.totient
  set E : Finset ℕ :=
    ((Finset.range (n + 1)).filter (fun k => k ∈ Set.range Nat.totient)) \
      ((Finset.Icc 1 (2 * n)).image Nat.totient)
  have hbound : m * E.card ≤ S.card := by
    simpa [E, S] using hN n hNn
  have hD : Nat.totient '' {a : ℕ | 1 ≤ a ∧ (a : ℝ) ≤ x} = (S : Set ℕ) := by
    ext k
    simp only [S, Finset.coe_image, Finset.coe_Icc, Set.mem_image, Set.mem_ofPred_eq,
      Set.mem_Icc]
    constructor
    · rintro ⟨a, ⟨ha1, hax⟩, rfl⟩
      exact ⟨a, ⟨ha1, (Nat.le_floor_iff hx0).mpr hax⟩, rfl⟩
    · rintro ⟨a, ⟨ha1, han⟩, rfl⟩
      exact ⟨a, ⟨ha1, (Nat.le_floor_iff hx0).mp han⟩, rfl⟩
  have hD_card : (Nat.totient '' {a : ℕ | 1 ≤ a ∧ (a : ℝ) ≤ x}).ncard = S.card := by
    rw [hD, Set.ncard_coe_finset]
  have hS_pos_nat : 0 < S.card := by
    apply Finset.card_pos.mpr
    exact ⟨Nat.totient 1, Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩, rfl⟩⟩
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_pos_nat
  have hsub :
      ({k : ℕ | k ∈ Set.range Nat.totient ∧ (k : ℝ) ≤ x} \
        ({k : ℕ | (k : ℝ) ≤ x} ∩ Nat.totient '' {a : ℕ | 1 ≤ a ∧ (a : ℝ) ≤ 2 * x})) ⊆
      (E : Set ℕ) := by
    intro k hk
    rcases hk with ⟨⟨hkr, hkx⟩, hkW⟩
    have hkD2 : k ∉ Nat.totient '' {a : ℕ | 1 ≤ a ∧ (a : ℝ) ≤ 2 * x} := by
      intro hmem
      exact hkW ⟨hkx, hmem⟩
    have hkn : k ≤ n := (Nat.le_floor_iff hx0).mpr hkx
    simp only [E, Finset.coe_sdiff, Finset.coe_filter, Finset.coe_image, Finset.coe_Icc,
      Set.mem_sdiff, Set.mem_ofPred_eq, Finset.mem_range, Set.mem_image, Set.mem_Icc]
    refine ⟨⟨Nat.lt_succ_of_le hkn, hkr⟩, ?_⟩
    rintro ⟨a, ⟨ha1, ha2n⟩, rfl⟩
    apply hkD2
    refine ⟨a, ⟨ha1, ?_⟩, rfl⟩
    have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0
    have ha2n' : (a : ℝ) ≤ (2 * n : ℕ) := by exact_mod_cast ha2n
    push_cast at ha2n'
    linarith
  have hV_card :
      ({k : ℕ | k ∈ Set.range Nat.totient ∧ (k : ℝ) ≤ x} \
        ({k : ℕ | (k : ℝ) ≤ x} ∩ Nat.totient '' {a : ℕ | 1 ≤ a ∧ (a : ℝ) ≤ 2 * x})).ncard ≤
      E.card := by
    calc
      ({k : ℕ | k ∈ Set.range Nat.totient ∧ (k : ℝ) ≤ x} \
          ({k : ℕ | (k : ℝ) ≤ x} ∩ Nat.totient '' {a : ℕ | 1 ≤ a ∧ (a : ℝ) ≤ 2 * x})).ncard
          ≤ (E : Set ℕ).ncard := Set.ncard_le_ncard hsub E.finite_toSet
      _ = E.card := Set.ncard_coe_finset E
  rw [hD_card]
  have h1 :
      (({k : ℕ | k ∈ Set.range Nat.totient ∧ (k : ℝ) ≤ x} \
          ({k : ℕ | (k : ℝ) ≤ x} ∩
            Nat.totient '' {a : ℕ | 1 ≤ a ∧ (a : ℝ) ≤ 2 * x})).ncard : ℝ) /
        (S.card : ℝ) ≤ (E.card : ℝ) / (S.card : ℝ) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hS_pos)
    exact_mod_cast hV_card
  have h2 : (E.card : ℝ) / (S.card : ℝ) ≤ 1 / (m : ℝ) := by
    rw [div_le_div_iff₀ hS_pos hm_pos]
    have hbound' : (m : ℝ) * (E.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hbound
    linarith
  have h3 : 1 / (m : ℝ) < ε := by
    rw [div_lt_iff₀ hm_pos]
    have hmul : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm_gt
    linarith
  linarith
