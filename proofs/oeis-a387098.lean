import OMAStatements.S_oeis_a387098
import Mathlib

/-!
Proof of OEIS A387098: T(1, 1) = 1 and T(n, k) = 0 for 1 <= n < 4 * k with (n, k) != (1, 1).

By pigeonhole on the column indices of kings in any two adjacent rows, 2 * k <= (n + 1) / 2,
which together with n < 4 * k forces n = 4 * k - 1 (when n >= 2). Then no king can occupy
column 1, since its adjacent-row pair would leave 2 * k - 1 separated columns in {3, ..., 4 * k - 2},
which has only 2 * k - 2 pairs of adjacent columns.
-/

open OMA.S_oeis_a387098

theorem OMA.solution : type_of% @OMA.S_oeis_a387098.main := by
  refine ⟨by decide, ?_⟩
  intro n k hn hlt hne
  unfold T
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro K _ ⟨hNA, hRow, hCol⟩
  have hk : 1 ≤ k := by omega
  by_cases hn1 : n = 1
  · subst hn1
    have hk2 : 2 ≤ k := by
      by_contra h
      have hk1 : k = 1 := by omega
      subst hk1
      exact hne rfl
    have hle : (Finset.univ.filter (fun j : Fin 1 => K 0 j = true)).card ≤
        (Finset.univ : Finset (Fin 1)).card := Finset.card_filter_le _ _
    rw [hRow 0] at hle
    simp at hle
    omega
  · have hn2 : 2 ≤ n := by omega
    have hSep : ∀ r₁ r₂ : Fin n, (r₁ : ℕ) + 1 = r₂ →
        ∀ j₁ j₂ : Fin n, (K r₁ j₁ = true ∨ K r₂ j₁ = true) →
          (K r₁ j₂ = true ∨ K r₂ j₂ = true) → j₁ ≠ j₂ →
          ¬ ((j₁ : ℕ) ≤ j₂ + 1 ∧ (j₂ : ℕ) ≤ j₁ + 1) := by
      intro r₁ r₂ hr j₁ j₂ h₁ h₂ hj hclose
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · exact hNA r₁ j₁ r₁ j₂ h₁ h₂ (fun h => hj (congrArg Prod.snd h)) (by omega)
      · exact hNA r₁ j₁ r₂ j₂ h₁ h₂ (fun h => hj (congrArg Prod.snd h)) (by omega)
      · exact hNA r₂ j₁ r₁ j₂ h₁ h₂ (fun h => hj (congrArg Prod.snd h)) (by omega)
      · exact hNA r₂ j₁ r₂ j₂ h₁ h₂ (fun h => hj (congrArg Prod.snd h)) (by omega)
    have hCard : ∀ r₁ r₂ : Fin n, (r₁ : ℕ) + 1 = r₂ →
        (Finset.univ.filter (fun j : Fin n => K r₁ j = true ∨ K r₂ j = true)).card = 2 * k := by
      intro r₁ r₂ hr
      have hEq : Finset.univ.filter (fun j : Fin n => K r₁ j = true ∨ K r₂ j = true) =
          Finset.univ.filter (fun j : Fin n => K r₁ j = true) ∪
          Finset.univ.filter (fun j : Fin n => K r₂ j = true) := by
        ext j; simp
      have hDisj : Disjoint
          (Finset.univ.filter (fun j : Fin n => K r₁ j = true))
          (Finset.univ.filter (fun j : Fin n => K r₂ j = true)) := by
        rw [Finset.disjoint_left]
        intro j h₁ h₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        refine hNA r₁ j r₂ j h₁ h₂ ?_ (by omega)
        intro h
        have h' : r₁ = r₂ := congrArg Prod.fst h
        have h'' : (r₁ : ℕ) = (r₂ : ℕ) := congrArg Fin.val h'
        omega
      rw [hEq, Finset.card_union_of_disjoint hDisj, hRow r₁, hRow r₂]
      omega
    have hbound : 2 * k ≤ (n + 1) / 2 := by
      let r₀ : Fin n := ⟨0, by omega⟩
      let r₁ : Fin n := ⟨1, by omega⟩
      let C₀ : Finset (Fin n) :=
        Finset.univ.filter (fun j : Fin n => K r₀ j = true ∨ K r₁ j = true)
      have hle : C₀.card ≤ (Finset.range ((n + 1) / 2)).card := by
        refine Finset.card_le_card_of_injOn (fun j : Fin n => (j : ℕ) / 2) ?_ ?_
        · intro j _
          simp only [Finset.mem_coe, Finset.mem_range]
          omega
        · intro j₁ hj₁ j₂ hj₂ hf
          dsimp only at hf
          simp only [Finset.mem_coe, C₀, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          by_contra hne'
          exact hSep r₀ r₁ rfl j₁ j₂ hj₁ hj₂ hne' (by omega)
      rw [hCard r₀ r₁ rfl, Finset.card_range] at hle
      exact hle
    have hnEq : n = 4 * k - 1 := by omega
    let c1 : Fin n := ⟨1, by omega⟩
    have hCol1 : ∀ r : Fin n, K r c1 ≠ true := by
      intro r hr1
      obtain ⟨r₁, r₂, hradj, hmem⟩ : ∃ r₁ r₂ : Fin n, (r₁ : ℕ) + 1 = r₂ ∧
          (K r₁ c1 = true ∨ K r₂ c1 = true) := by
        by_cases hlt' : (r : ℕ) + 1 < n
        · exact ⟨r, ⟨(r : ℕ) + 1, hlt'⟩, rfl, Or.inl hr1⟩
        · exact ⟨⟨(r : ℕ) - 1, by omega⟩, r, by dsimp; omega, Or.inr hr1⟩
      let C : Finset (Fin n) :=
        Finset.univ.filter (fun j : Fin n => K r₁ j = true ∨ K r₂ j = true)
      have hc1 : c1 ∈ C := by simp [C, hmem]
      have hge3 : ∀ j ∈ C.erase c1, 3 ≤ (j : ℕ) := by
        intro j hj
        rw [Finset.mem_erase] at hj
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hns := hSep r₁ r₂ hradj j c1 hj.2 hmem hj.1
        change ¬ ((j : ℕ) ≤ 1 + 1 ∧ 1 ≤ (j : ℕ) + 1) at hns
        omega
      have hle : (C.erase c1).card ≤ (Finset.range (2 * k - 2)).card := by
        refine Finset.card_le_card_of_injOn (fun j : Fin n => ((j : ℕ) - 3) / 2) ?_ ?_
        · intro j hj
          have h3 := hge3 j hj
          simp only [Finset.mem_coe, Finset.mem_range]
          omega
        · intro j₁ hj₁ j₂ hj₂ hf
          dsimp only at hf
          have h3₁ := hge3 j₁ hj₁
          have h3₂ := hge3 j₂ hj₂
          simp only [Finset.mem_coe, Finset.mem_erase, C, Finset.mem_filter, Finset.mem_univ,
            true_and] at hj₁ hj₂
          by_contra hne'
          exact hSep r₁ r₂ hradj j₁ j₂ hj₁.2 hj₂.2 hne' (by omega)
      rw [Finset.card_erase_of_mem hc1, hCard r₁ r₂ hradj, Finset.card_range] at hle
      omega
    have hEmpty : Finset.univ.filter (fun r : Fin n => K r c1 = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _
      exact hCol1 r
    have h0 := hCol c1
    rw [hEmpty, Finset.card_empty] at h0
    omega
