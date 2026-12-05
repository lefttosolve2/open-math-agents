import OMAStatements.S_oeis_a351716

open OMA.S_oeis_a351716

private lemma lb (j : ℕ) : j + 3 ≤ lucasTail j := by
  induction j using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more j _ _ => rw [lucasTail]; omega

private lemma li : StrictMono lucasTail := strictMono_nat_of_lt_succ fun j => by
  cases j with
  | zero => decide
  | succ k => change lucasTail (k + 1) < lucasTail (k + 1) + lucasTail k; have := lb k; omega

private lemma wb {j n : ℕ} (lo : lucasTail j ≤ n) (hi : n < lucasTail (j + 1)) :
    greedyWeight n = 1 + greedyWeight (n - lucasTail j) := by
  have := lb j
  have g : Nat.findGreatest (fun k => lucasTail k ≤ n) n = j :=
    Nat.findGreatest_eq_iff.mpr ⟨by omega, fun _ => lo, fun k hjk _ hk => by
      have := li.monotone (show j + 1 ≤ k by omega); omega⟩
  rw [greedyWeight, dif_neg (by omega), largestLucas, if_neg (by omega), g]

private lemma sw (j k : ℕ) (h : lucasTail j + k < lucasTail (j + 1)) :
    greedyWeight (lucasTail j + k) = 1 + greedyWeight k := by
  simpa using wb (Nat.le_add_right _ _) h

private lemma bb (j : ℕ) :
    greedyWeight (lucasTail j - 2) = greedyWeight (lucasTail j - 1) ∧
    (2 ≤ j → 2 ≤ greedyWeight (lucasTail j - 2)) := by
  induction j using Nat.twoStepInduction with
  | zero => decide +kernel
  | one => decide +kernel
  | more k hk _ =>
    have h := lb k
    have lt (d : ℕ) (hd : 0 < d) (hd' : d ≤ 2) :
        greedyWeight (lucasTail (k + 2) - d) = 1 + greedyWeight (lucasTail k - d) := by
      have : lucasTail (k + 2) = lucasTail (k + 1) + lucasTail k := rfl
      rw [show lucasTail (k + 2) - d = lucasTail (k + 1) + (lucasTail k - d) by omega]
      exact sw _ _ (by change _ < lucasTail (k + 2); omega)
    rw [lt 2 (by decide) (by decide), lt 1 (by decide) (by decide), hk.1]
    have wp : 0 < greedyWeight (lucasTail k - 1) := by rw [greedyWeight, dif_neg (by omega)]; omega
    omega

private lemma aw (n : ℕ) :
    ∃ t, n ≤ t ∧ t ≤ n + 2 ∧ greedyWeight t = greedyWeight (t + 1) ∧
      0 < greedyWeight t ∧ (5 ≤ n → 2 ≤ greedyWeight t) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases sm : n < 4
    · refine ⟨max 1 n, ?_⟩; interval_cases n <;> decide +kernel
    let j := Nat.findGreatest (fun k => lucasTail k ≤ n) n
    have lo : lucasTail j ≤ n := Nat.findGreatest_spec (P := fun k => lucasTail k ≤ n) (m := 0) (Nat.zero_le n)
      (show lucasTail 0 ≤ n from by change 3 ≤ n; omega)
    have hi : n < lucasTail (j + 1) := by
      by_contra! bad; have := lb (j + 1)
      have := Nat.le_findGreatest (P := fun k => lucasTail k ≤ n) (by omega : j + 1 ≤ n) bad; omega
    have hL := lb j
    by_cases ins : n + 3 < lucasTail (j + 1)
    · obtain ⟨t, _, _, eq, _, _⟩ := ih (n - lucasTail j) (by omega)
      have := sw j t (by omega); have := sw j (t + 1) (by omega); rw [← Nat.add_assoc] at *
      exact ⟨lucasTail j + t, by omega, by omega, by omega, by omega, by omega⟩
    · have jp : 0 < j := by
        by_contra! hj
        have hj0 : j = 0 := by omega
        rw [hj0] at hi; change n < 4 at hi; omega
      by_cases ed : n ≤ lucasTail (j + 1) - 2
      · obtain ⟨eq, st⟩ := bb (j + 1); have := st (by omega); have := lb (j + 1)
        refine ⟨lucasTail (j + 1) - 2, by omega, by omega, ?_, by omega, by omega⟩
        rwa [show lucasTail (j + 1) - 2 + 1 = lucasTail (j + 1) - 1 by omega]
      · have : lucasTail (j + 2) = lucasTail (j + 1) + lucasTail j := rfl
        have := sw (j + 1) 1 (by change _ < lucasTail (j + 2); omega)
        have := sw (j + 1) 2 (by change _ < lucasTail (j + 2); omega)
        have w1 : greedyWeight 1 = 1 := by decide +kernel
        have w2 : greedyWeight 2 = 1 := by decide +kernel
        change greedyWeight (lucasTail (j + 1) + 1 + 1) = _ at *
        exact ⟨lucasTail (j + 1) + 1, by omega, by omega, by omega, by omega, by omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a351716.main := fun n => by
  refine ⟨fun run => ?_, by rintro rfl; unfold IsLucasNiven; decide +kernel⟩
  by_cases big : 5 ≤ n
  · obtain ⟨t, lo, _, eq, _, lw⟩ := aw n
    have bo (k) (hk : n ≤ k) (hk' : k ≤ n + 3) : greedyWeight k ∣ k := by
      simpa [Nat.add_sub_of_le hk] using (run ⟨k - n, by omega⟩).2
    have hl := bo t lo (by omega); have hr := bo (t + 1) (by omega) (by omega); rw [← eq] at hr
    have := Nat.le_of_dvd (by decide : 0 < 1) (by simpa using Nat.dvd_sub hr hl)
    have := lw big; omega
  · have e0 : ¬IsLucasNiven 0 := by simp [IsLucasNiven]
    have e5 : ¬IsLucasNiven 5 := by unfold IsLucasNiven; decide +kernel
    interval_cases n
    · exact (e0 (run 0)).elim
    · rfl
    · exact (e5 (run 3)).elim
    · exact (e5 (run 2)).elim
    · exact (e5 (run 1)).elim
