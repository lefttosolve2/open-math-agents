import OMAStatements.S_oeis_a262599

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a262599

open Classical in
private lemma strong_inv (hCTC : CarmichaelTotientConjecture) :
    ∀ n : ℕ, 0 < n →
      (a n).totient = n.totient ∧
      a n ≠ n ∧
      (∀ m : ℕ, n < m → m.totient = n.totient → n < a n ∧ a n ≤ m) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have han : a n = chooseTerm n (fun i : Fin n => a (i : ℕ)) := by
      rw [a]
      simp [hn.ne']
    let earlier : Fin n → ℕ := fun i => a (i : ℕ)
    have h_earlier_tot : ∀ i : Fin n, 0 < (i : ℕ) → (earlier i).totient = (i : ℕ).totient := by
      intro i hi
      exact (ih i i.isLt hi).1
    have h_earlier_bounds :
        ∀ i : Fin n, 0 < (i : ℕ) → (i : ℕ).totient = n.totient →
          (i : ℕ) < earlier i ∧ earlier i ≤ n := by
      intro i hi hit
      exact (ih i i.isLt hi).2.2 n i.isLt hit.symm
    by_cases hgt : ∃ m : ℕ, n < m ∧ m.totient = n.totient
    · have helig_of_gt : ∀ m : ℕ, n < m → m.totient = n.totient → Eligible n earlier m := by
        intro m hnm hmt
        refine ⟨lt_trans hn hnm, hmt, ?_⟩
        intro i hi hEq
        have hit : (i : ℕ).totient = n.totient := by
          rw [← h_earlier_tot i hi, hEq, hmt]
        have hle : earlier i ≤ n := (h_earlier_bounds i hi hit).2
        omega
      have hgt_elig : ∃ m : ℕ, n < m ∧ Eligible n earlier m := by
        rcases hgt with ⟨m, hnm, hmt⟩
        exact ⟨m, hnm, helig_of_gt m hnm hmt⟩
      have han_find : a n = Nat.find hgt_elig := by
        rw [han, chooseTerm, dif_pos hgt_elig]
      have hspec := Nat.find_spec hgt_elig
      rw [← han_find] at hspec
      refine ⟨hspec.2.2.1, ne_of_gt hspec.1, ?_⟩
      intro m hnm hmt
      refine ⟨hspec.1, ?_⟩
      rw [han_find]
      exact Nat.find_min' hgt_elig ⟨hnm, helig_of_gt m hnm hmt⟩
    · have hgt_elig : ¬ ∃ m : ℕ, n < m ∧ Eligible n earlier m := by
        rintro ⟨m, hnm, hm⟩
        exact hgt ⟨m, hnm, hm.2.1⟩
      rcases hCTC n hn with ⟨k, hk_pos, hk_ne, hk_tot⟩
      have hk_lt : k < n := by
        rcases lt_trichotomy k n with h | h | h
        · exact h
        · exact absurd h hk_ne
        · exact absurd ⟨k, h, hk_tot⟩ hgt
      have hex_pos : ∃ m : ℕ, 0 < m ∧ m.totient = n.totient := ⟨k, hk_pos, hk_tot⟩
      let m₀ : ℕ := Nat.find hex_pos
      have hm₀_spec : 0 < m₀ ∧ m₀.totient = n.totient := Nat.find_spec hex_pos
      have hm₀_elig : Eligible n earlier m₀ := by
        refine ⟨hm₀_spec.1, hm₀_spec.2, ?_⟩
        intro i hi hEq
        have hit : (i : ℕ).totient = n.totient := by
          rw [← h_earlier_tot i hi, hEq, hm₀_spec.2]
        have hm₀_le : m₀ ≤ (i : ℕ) := Nat.find_min' hex_pos ⟨hi, hit⟩
        have hi_lt : (i : ℕ) < earlier i := (h_earlier_bounds i hi hit).1
        omega
      have helig : ∃ m : ℕ, Eligible n earlier m := ⟨m₀, hm₀_elig⟩
      have han_find : a n = Nat.find helig := by
        rw [han, chooseTerm, dif_neg hgt_elig, dif_pos helig]
      have han_elig : Eligible n earlier (a n) := by
        rw [han_find]
        exact Nat.find_spec helig
      have h_not_elig_n : ¬ Eligible n earlier n := by
        intro hn_elig
        let S : Finset ℕ := (Finset.Ico 1 n).filter (fun i => i.totient = n.totient)
        have hk_mem : k ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_Ico]
          exact ⟨⟨hk_pos, hk_lt⟩, hk_tot⟩
        have hS_ne : S.Nonempty := ⟨k, hk_mem⟩
        let kmax : ℕ := S.max' hS_ne
        have hkmax_mem : kmax ∈ S := Finset.max'_mem S hS_ne
        simp only [S, Finset.mem_filter, Finset.mem_Ico] at hkmax_mem
        have hkmax_pos : 0 < kmax := hkmax_mem.1.1
        have hkmax_lt : kmax < n := hkmax_mem.1.2
        have hkmax_tot : kmax.totient = n.totient := hkmax_mem.2
        let j : Fin n := ⟨kmax, hkmax_lt⟩
        have hj_bounds := h_earlier_bounds j hkmax_pos hkmax_tot
        have hj_tot : (earlier j).totient = n.totient := by
          rw [h_earlier_tot j hkmax_pos, hkmax_tot]
        have hj_eq : earlier j = n := by
          by_contra hne
          have hlt : earlier j < n := lt_of_le_of_ne hj_bounds.2 hne
          have hmem : earlier j ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_Ico]
            exact ⟨⟨by omega, hlt⟩, hj_tot⟩
          have hle : earlier j ≤ kmax := Finset.le_max' S (earlier j) hmem
          exact not_lt_of_ge hle hj_bounds.1
        exact hn_elig.2.2 j hkmax_pos hj_eq
      refine ⟨han_elig.2.1, ?_, ?_⟩
      · intro hEq
        rw [hEq] at han_elig
        exact h_not_elig_n han_elig
      · intro m hnm hmt
        exact False.elim (hgt ⟨m, hnm, hmt⟩)

end OMA.S_oeis_a262599

theorem OMA.solution : type_of% @OMA.S_oeis_a262599.main := by
  intro hCTC n hn
  exact (OMA.S_oeis_a262599.strong_inv hCTC n hn).2.1
