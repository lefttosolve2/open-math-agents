import OMAStatements.S_mo_120593

open OMA.S_mo_120593

private theorem two_digits {N b : ℕ} (hb : 2 ≤ b) (hle : b ≤ N) (hsmall : N < b * b) :
    Nat.digits b N = [N % b, N / b] := by
  rw [Nat.digits_eq_cons_digits_div (by omega) (by omega)]
  rw [Nat.digits_of_lt _ _ (by have := Nat.div_pos hle (by omega : 0 < b); omega)
    ((Nat.div_lt_iff_lt_mul (by omega : 0 < b)).2 hsmall)]

private theorem candidate_dominates (N d b : ℕ) (hb : 2 ≤ b) :
    ∃ c ∈ candidates N d, occurrences N d b ≤ occurrences N d c := by
  have mem (c : ℕ) (hc : 2 ≤ c)
      (h : c = 2 ∨ c = N+1 ∨ c = N-d ∨ c = N/d ∨ c = N/d-1) :
      c ∈ candidates N d := by
    simp [candidates, hc, h]
  have h2 := mem 2 le_rfl (Or.inl rfl)
  by_cases hN : N = 0
  · exact ⟨2, h2, by simp [occurrences, hN]⟩
  by_cases hs : b ≤ N.sqrt
  · exact ⟨b, by simp [candidates, hb, hs], le_rfl⟩
  have hbb : N < b * b := Nat.sqrt_lt.mp (by omega)
  by_cases hbig : N < b
  · refine ⟨N+1, mem _ (by omega) (by simp), ?_⟩
    simp [occurrences, hN, Nat.digits_of_lt _ _ hN hbig]
  have hdigs := two_digits hb (by omega) hbb
  simp only [occurrences, if_neg hN, hdigs]
  by_cases hlow : N % b = d
  · have hbd : d < b := hlow ▸ Nat.mod_lt _ (by omega)
    have hdecomp := Nat.mod_add_div N b
    rw [hlow] at hdecomp
    by_cases hhigh : N / b = d
    · have hd : 0 < d := hhigh ▸ Nat.div_pos (by omega) (by omega)
      have hq : N / d = b + 1 := by
        have hprod : N = (b + 1) * d := by rw [add_mul, one_mul, add_comm, ← hdecomp, hhigh]
        exact Nat.div_eq_of_eq_mul_left hd hprod
      exact ⟨b, mem _ hb (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))), by simp [hdigs]⟩
    · let c := N-d
      have hc : b ≤ c := by
        have hq := Nat.div_pos (by omega : b ≤ N) (by omega : 0 < b)
        have hmul := Nat.le_mul_of_pos_right b hq
        omega
      refine ⟨c, mem _ (by omega) (by simp [c]), ?_⟩
      have hdc : d < c := by omega
      have hrep : N = d + c * 1 := by simp [c]; omega
      have hcdiv : N / c = 1 := by rw [hrep, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hdc, zero_add]
      have hcmod : N % c = d := by rw [hrep, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdc]
      have hdigs' : Nat.digits c N = [d, 1] := by
        rw [Nat.digits_eq_cons_digits_div (by omega) hN, hcmod, hcdiv,
          Nat.digits_of_lt _ _ (by decide) (by omega)]
      simp [hlow, hhigh, hdigs']
  · by_cases hhigh : N / b = d
    · have hd : 0 < d := hhigh ▸ Nat.div_pos (by omega) (by omega)
      let c := N/d
      have hc : b ≤ c := (Nat.le_div_iff_mul_le hd).2 (by
        simpa [hhigh] using Nat.mul_div_le N b)
      have hdc : d < c := by
        have : N / b < b := (Nat.div_lt_iff_lt_mul (by omega)).2 hbb
        omega
      have hcdiv : N / c = d := by
        have hh := Nat.mod_add_div N d
        have hlt : N % d < c := (Nat.mod_lt _ hd).trans hdc
        change N % d + d * c = N at hh
        rw [← hh, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add]
      refine ⟨c, mem _ (by omega) (by simp [c]), ?_⟩
      have hdigs' : Nat.digits c N = [N%c, d] := by
        rw [Nat.digits_eq_cons_digits_div (by omega) hN, hcdiv, Nat.digits_of_lt _ _ (by omega) hdc]
      simp [hlow, hhigh, hdigs']
    · exact ⟨2, h2, by simp [hlow, hhigh]⟩

theorem OMA.solution : type_of% @OMA.S_mo_120593.main := by
  intro N digit
  obtain ⟨base, hbase, hmax⟩ := Finset.exists_max_image (candidates N digit)
    (occurrences N digit) (by exact ⟨2, by simp [candidates]⟩)
  refine ⟨base, hbase, ?_, fun b hb => ?_⟩
  · simp only [candidates, Finset.mem_union, Finset.mem_Icc, Finset.mem_filter] at hbase
    exact hbase.elim And.left And.right
  · obtain ⟨c, hc, h⟩ := candidate_dominates N digit b hb
    exact h.trans (hmax c hc)
