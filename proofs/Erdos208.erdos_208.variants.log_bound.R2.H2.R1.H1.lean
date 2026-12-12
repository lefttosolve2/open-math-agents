import OMAReductions.R_Erdos208_erdos_208_variants_log_bound_R2_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos208_erdos_208_variants_log_bound_R2_H2_R1.H1 := by
  refine ⟨400, ?_⟩
  intro x L hL
  let I := Icc 1 L
  let S := fun d : ℕ => I.filter fun i => d * d ∣ x + i
  have count (d : ℕ) (hd : 2 ≤ d) :
      ((S d).card : ℚ) ≤ (L : ℚ) / (d * (d : ℚ)) + 1 := by
    let m := d * d
    have hm : 0 < m := by unfold m; positivity
    have ord (i j : ℕ) (hi : i ∈ S d) (hj : j ∈ S d) (e : i / m = j / m) : i ≤ j := by
      by_contra! lt
      have dv : m ∣ i - j := by
        rw [show i - j = x + i - (x + j) by omega]
        exact Nat.dvd_sub (mem_filter.mp hi).2 (mem_filter.mp hj).2
      have := Nat.le_of_dvd (by omega : 0 < i - j) dv
      have a := Nat.mod_add_div i m
      have b := Nat.mod_add_div j m
      rw [e] at a
      have := Nat.mod_lt i hm
      omega
    have h : (S d).card ≤ (range (L / m + 1)).card := by
      apply card_le_card_of_injOn (fun i => i / m)
      · intro i hi
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
          (mem_Icc.mp (mem_filter.mp hi).1).2))
      · intro i hi j hj e
        exact le_antisymm (ord i j hi hj e) (ord j i hj hi e.symm)
    rw [card_range] at h
    have q : ((L / m : ℕ) : ℚ) ≤ (L : ℚ) / (d * (d : ℚ)) := by
      apply (le_div_iff₀ (by positivity : (0 : ℚ) < d * (d : ℚ))).2
      exact_mod_cast Nat.div_mul_le_self L m
    exact (show ((S d).card : ℚ) ≤ ((L / m : ℕ) : ℚ) + 1 by exact_mod_cast h).trans
      (add_le_add_left q _)
  have sieve (n : ℕ) (hn : 3 ≤ n) : ∃ T : Finset ℕ,
      (∀ d : ℕ, 2 ≤ d → d ≤ n → S d ⊆ T) ∧
      (T.card : ℚ) + (L : ℚ) / n ≤ 25 * (L : ℚ) / 36 + n := by
    induction n, hn using Nat.le_induction with
    | base =>
      refine ⟨S 2 ∪ S 3, ?_, ?_⟩
      · intro d hd he
        interval_cases d
        · exact subset_union_left
        · exact subset_union_right
      · have u := card_union_le (S 2) (S 3)
        have v : ((S 2 ∪ S 3).card : ℚ) ≤ (S 2).card + ((S 3).card : ℚ) := by
          exact_mod_cast u
        push_cast
        linarith [count 2 (by decide), count 3 (by decide)]
    | succ n hn ih =>
      obtain ⟨T, ht, hb⟩ := ih
      refine ⟨T ∪ S (n+1), ?_, ?_⟩
      · intro d hd he
        by_cases e : d = n+1
        · subst d
          exact subset_union_right
        exact (ht d hd (by omega)).trans subset_union_left
      · have u : ((T ∪ S (n+1)).card : ℚ) ≤ T.card + ((S (n+1)).card : ℚ) := by
          exact_mod_cast card_union_le T (S (n+1))
        have a := count (n+1) (by omega)
        push_cast at a ⊢
        have t : (L : ℚ) / ((n+1 : ℚ) * (n+1)) + L / (n+1 : ℚ) ≤ (L : ℚ) / n := by
          have np : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
          field_simp
          nlinarith
        linarith
  have hs : 20 ≤ L.sqrt := Nat.le_sqrt.mpr hL
  obtain ⟨T, ht, hb⟩ := sieve L.sqrt (by omega)
  refine ⟨I \ T, ?_, ?_⟩
  · have a : L ≤ (I \ T).card + T.card := by
      rw [card_sdiff_add_card]
      have h := card_le_card (show I ⊆ I ∪ T from subset_union_left)
      simpa [I, Nat.card_Icc] using h
    have b : 18 * L.sqrt < L := by nlinarith [Nat.sqrt_le L]
    have c : (L : ℚ) ≤ ((I \ T).card : ℚ) + T.card := by exact_mod_cast a
    have e : 18 * (L.sqrt : ℚ) < L := by exact_mod_cast b
    have f : (L : ℚ) < 4 * ((I \ T).card : ℚ) := by
      linarith [show 0 ≤ (L : ℚ) / L.sqrt by positivity]
    exact_mod_cast f
  · intro i hi
    obtain ⟨hi, hnot⟩ := mem_sdiff.mp hi
    exact ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2, fun d hd he dv =>
      hnot (ht d hd (Nat.le_sqrt.mpr he) (mem_filter.mpr ⟨hi, dv⟩))⟩
