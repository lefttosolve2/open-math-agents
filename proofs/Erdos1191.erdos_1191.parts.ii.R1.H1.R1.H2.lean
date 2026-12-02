import OMAReductions.R_Erdos1191_erdos_1191_parts_ii_R1_H1_R1

-- Step Erdos1191.erdos_1191.parts.ii.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1191.erdos_1191.parts.ii.R1.H1.R1
-- Credit: @ryanchard

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_ii_R1_H1_R1.H2 := by
  intro B d J hloc hdens
  refine ⟨2 ^ (J + 2), fun N => ?_⟩
  refine ⟨(Finset.Icc 1 N).filter (fun a => a ∈ B (Nat.log 2 a)), ?_, ?_, ?_⟩
  · exact Finset.mem_powerset.2 (Finset.filter_subset _ _)
  · intro k hk
    obtain ⟨hKk, hkN⟩ := Finset.mem_Icc.1 hk
    have hk0 : k ≠ 0 := by
      have := Nat.one_le_two_pow (n := J + 2)
      omega
    have hJj : J + 2 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by norm_num) hKk
    obtain ⟨i, hi⟩ : ∃ i, Nat.log 2 k = i + 1 := ⟨Nat.log 2 k - 1, by omega⟩
    have hlow : 2 ^ (i + 1) ≤ k := by
      have := Nat.pow_log_le_self 2 hk0
      rwa [hi] at this
    have hhigh : k < 2 ^ (i + 2) := by
      have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) k
      rwa [hi] at this
    have hsub : B i ⊆ ((Finset.Icc 1 N).filter (fun a => a ∈ B (Nat.log 2 a))).filter
        (fun x => x ≤ k) := by
      intro a ha
      have hIco := Finset.mem_Ico.1 (hloc i ha)
      have hla : Nat.log 2 a = i := Nat.log_eq_of_pow_le_of_lt_pow hIco.1 hIco.2
      have h1 : 1 ≤ a := le_trans (Nat.one_le_two_pow) hIco.1
      have h2 : a ≤ k := by omega
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨h1, by omega⟩, ?_⟩, h2⟩
      rw [hla]
      exact ha
    have hcard := Finset.card_le_card hsub
    have hd := hdens i (by omega)
    rw [hi]
    set c := (B i).card
    set c' := (((Finset.Icc 1 N).filter (fun a => a ∈ B (Nat.log 2 a))).filter
        (fun x => x ≤ k)).card
    have e1 : 2 ^ (i + 2) = 4 * 2 ^ i := by ring
    have hA : (i + 1) ^ (2 * (d + 1)) ≤ (1 + (i + 1)) ^ (2 * (d + 1)) :=
      Nat.pow_le_pow_left (by omega) _
    have hB : 4 ≤ (1 + (i + 1)) ^ 2 := by nlinarith
    have hC : c ^ 2 ≤ c' ^ 2 := Nat.pow_le_pow_left hcard 2
    have e2 : (1 + (i + 1)) ^ (2 * (d + 2)) =
        (1 + (i + 1)) ^ (2 * (d + 1)) * (1 + (i + 1)) ^ 2 := by ring
    calc k ≤ 4 * 2 ^ i := by omega
      _ ≤ 4 * (c ^ 2 * (i + 1) ^ (2 * (d + 1))) := Nat.mul_le_mul_left 4 hd
      _ ≤ (1 + (i + 1)) ^ 2 * (c' ^ 2 * (1 + (i + 1)) ^ (2 * (d + 1))) :=
          Nat.mul_le_mul hB (Nat.mul_le_mul hC hA)
      _ = c' ^ 2 * (1 + (i + 1)) ^ (2 * (d + 2)) := by rw [e2]; ring
  · intro a ha
    exact ⟨Nat.log 2 a, Finset.mem_coe.2 (Finset.mem_filter.1 ha).2⟩
