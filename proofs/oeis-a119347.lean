import OMAStatements.S_oeis_a119347

/-!
# Proof of OEIS A119347 conditional record characterization

Assuming every highly abundant number `k > 10` is practical, the record indices of
`A119347(n)` (number of distinct sums of nonempty subsets of divisors of `n`) are
exactly the highly abundant numbers other than `3` and `10`.
-/

namespace OMA.OeisA119347Proof

open OMA.S_oeis_a119347

private lemma a_le_sigma (n : ℕ) : a n ≤ sigma n := by
  unfold a sigma
  have hsub :
      ((n.divisors.powerset.filter (fun s => s.Nonempty)).image (fun s => ∑ d ∈ s, d)) ⊆
        Finset.Icc 1 (∑ d ∈ n.divisors, d) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
    rw [Finset.mem_filter, Finset.mem_powerset] at hs
    rcases hs with ⟨hs_sub, ⟨d₀, hd₀⟩⟩
    rw [Finset.mem_Icc]
    refine ⟨?_, Finset.sum_le_sum_of_subset hs_sub⟩
    have hd₀_pos : 1 ≤ d₀ := Nat.pos_of_mem_divisors (hs_sub hd₀)
    exact le_trans hd₀_pos (Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hd₀)
  calc
    ((n.divisors.powerset.filter (fun s => s.Nonempty)).image (fun s => ∑ d ∈ s, d)).card
        ≤ (Finset.Icc 1 (∑ d ∈ n.divisors, d)).card := Finset.card_le_card hsub
    _ = ∑ d ∈ n.divisors, d := by simp

private lemma a_eq_sigma_of_practical {n : ℕ} (hn : Practical n) : a n = sigma n := by
  unfold a
  have heq :
      ((n.divisors.powerset.filter (fun s => s.Nonempty)).image (fun s => ∑ d ∈ s, d)) =
        Finset.Icc 1 (sigma n) := by
    ext j
    constructor
    · intro hj
      rcases Finset.mem_image.mp hj with ⟨s, hs, rfl⟩
      rw [Finset.mem_filter, Finset.mem_powerset] at hs
      rcases hs with ⟨hs_sub, ⟨d₀, hd₀⟩⟩
      rw [Finset.mem_Icc]
      refine ⟨?_, Finset.sum_le_sum_of_subset hs_sub⟩
      have hd₀_pos : 1 ≤ d₀ := Nat.pos_of_mem_divisors (hs_sub hd₀)
      exact le_trans hd₀_pos (Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hd₀)
    · intro hj
      rw [Finset.mem_Icc] at hj
      rcases hn.2 j hj.2 with ⟨s, hs_sub, hs_sum⟩
      have hs_ne : s.Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        simp at hs_sum
        omega
      exact Finset.mem_image.mpr
        ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs_sub, hs_ne⟩, hs_sum⟩
  rw [heq]
  simp

private lemma sigma_lt_28_of_le_10 : ∀ k ∈ Finset.range 11, sigma k < 28 := by decide

private lemma sigma_12 : sigma 12 = 28 := by decide

private lemma small_iff :
    ∀ n ∈ Finset.range 13,
      (1 ≤ n ∧ ∀ m ∈ Finset.Ico 1 n, a m < a n) ↔
        ((1 ≤ n ∧ ∀ m ∈ Finset.Ico 1 n, sigma m < sigma n) ∧ n ≠ 3 ∧ n ≠ 10) := by
  decide

private lemma isRecord_iff_ico (n : ℕ) :
    IsRecord n ↔ 1 ≤ n ∧ ∀ m ∈ Finset.Ico 1 n, a m < a n := by
  unfold IsRecord
  simp [Finset.mem_Ico]

private lemma highlyAbundant_iff_ico (n : ℕ) :
    HighlyAbundant n ↔ 1 ≤ n ∧ ∀ m ∈ Finset.Ico 1 n, sigma m < sigma n := by
  unfold HighlyAbundant
  simp [Finset.mem_Ico]

end OMA.OeisA119347Proof

open OMA.S_oeis_a119347 OMA.OeisA119347Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a119347.main := by
  intro hConj n
  by_cases hn : n ≤ 12
  · rw [isRecord_iff_ico, highlyAbundant_iff_ico]
    exact small_iff n (Finset.mem_range.mpr (by omega))
  · push Not at hn
    constructor
    · intro hRec
      refine ⟨⟨by omega, ?_⟩, by omega, by omega⟩
      let I : Finset ℕ := Finset.Icc 1 (n - 1)
      have h12 : 12 ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hI_ne : I.Nonempty := ⟨12, h12⟩
      let M : ℕ := I.sup' hI_ne sigma
      let S : Finset ℕ := I.filter (fun m => sigma m = M)
      have hS_ne : S.Nonempty := by
        obtain ⟨m, hmI, hmM⟩ := Finset.exists_mem_eq_sup' hI_ne sigma
        exact ⟨m, Finset.mem_filter.mpr ⟨hmI, hmM.symm⟩⟩
      let m₀ : ℕ := S.min' hS_ne
      have hm₀S : m₀ ∈ S := Finset.min'_mem S hS_ne
      have hm₀I : m₀ ∈ I := (Finset.mem_filter.mp hm₀S).1
      have hm₀_eq : sigma m₀ = M := (Finset.mem_filter.mp hm₀S).2
      have hm₀_bounds : 1 ≤ m₀ ∧ m₀ < n := by
        have h := Finset.mem_Icc.mp hm₀I
        omega
      have hHA_m₀ : HighlyAbundant m₀ := by
        refine ⟨hm₀_bounds.1, fun k hk1 hkm₀ => ?_⟩
        have hkI : k ∈ I := Finset.mem_Icc.mpr ⟨hk1, by omega⟩
        have hle : sigma k ≤ M := Finset.le_sup' sigma hkI
        have hne : sigma k ≠ M := by
          intro heq
          have hkS : k ∈ S := Finset.mem_filter.mpr ⟨hkI, heq⟩
          have hmin : m₀ ≤ k := Finset.min'_le S k hkS
          omega
        omega
      have h28_le : 28 ≤ sigma m₀ := by
        rw [hm₀_eq, ← sigma_12]
        exact Finset.le_sup' sigma h12
      have hm₀_gt_10 : 10 < m₀ := by
        by_contra hle10
        have hlt := sigma_lt_28_of_le_10 m₀ (Finset.mem_range.mpr (by omega))
        omega
      have hPrac_m₀ : Practical m₀ := hConj m₀ hHA_m₀ hm₀_gt_10
      have ha_m₀ : a m₀ = sigma m₀ := a_eq_sigma_of_practical hPrac_m₀
      have hm₀_lt_n : sigma m₀ < sigma n := by
        have h1 : a m₀ < a n := hRec.2 m₀ hm₀_bounds.1 hm₀_bounds.2
        have h2 : a n ≤ sigma n := a_le_sigma n
        omega
      intro m hm1 hmn
      have hmI : m ∈ I := Finset.mem_Icc.mpr ⟨hm1, by omega⟩
      have hle : sigma m ≤ sigma m₀ := by
        rw [hm₀_eq]
        exact Finset.le_sup' sigma hmI
      omega
    · rintro ⟨hHA, -, -⟩
      have hPrac : Practical n := hConj n hHA (by omega)
      have ha_n : a n = sigma n := a_eq_sigma_of_practical hPrac
      refine ⟨hHA.1, fun m hm1 hmn => ?_⟩
      have h1 : a m ≤ sigma m := a_le_sigma m
      have h2 : sigma m < sigma n := hHA.2 m hm1 hmn
      omega
