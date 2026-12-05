import OMAStatements.S_mo_260431
import Mathlib

namespace Mo260431

open OMA.S_mo_260431

private lemma icc_mem_D {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) : Set.Icc a b ∈ D := by
  refine ⟨?_, Or.inl Set.ordConnected_Icc⟩
  intro x hx
  exact ⟨le_trans ha hx.1, le_trans hx.2 hb⟩

private lemma shatters_three :
    ∃ P : Finset ℝ, P.card = 3 ∧ (P : Set ℝ) ⊆ Set.Icc 0 1 ∧ Shatters D P := by
  let P : Finset ℝ := {0, (1 : ℝ) / 2, 1}
  refine ⟨P, ?_, ?_, ?_⟩
  · have h1 : (0 : ℝ) ∉ ({(1 : ℝ) / 2, 1} : Finset ℝ) := by norm_num
    have h2 : ((1 : ℝ) / 2) ∉ ({(1 : ℝ)} : Finset ℝ) := by norm_num
    simp [P, Finset.card_insert_of_notMem, h1, h2]
  · intro x hx
    simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> constructor <;> norm_num
  · intro Q hQ
    by_cases h0 : (0 : ℝ) ∈ Q <;> by_cases h1 : ((1 : ℝ) / 2) ∈ Q <;> by_cases h2 : (1 : ℝ) ∈ Q
    · refine ⟨Set.Icc 0 1, icc_mem_D (by norm_num) (by norm_num), ?_⟩
      ext x; constructor
      · rintro ⟨_, hxP⟩
        simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hxP
        rcases hxP with rfl | rfl | rfl <;> assumption
      · intro hxQ
        have hxP := hQ hxQ
        refine ⟨?_, hxP⟩
        simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hxP
        rcases hxP with rfl | rfl | rfl <;> constructor <;> norm_num
    · refine ⟨Set.Icc 0 (1 / 2), icc_mem_D (by norm_num) (by norm_num), ?_⟩
      ext x; constructor
      · rintro ⟨hxI, hxP⟩
        simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hxP
        rcases hxP with rfl | rfl | rfl
        · exact h0
        · exact h1
        · linarith [hxI.2]
      · intro hxQ
        have hxP := hQ hxQ
        refine ⟨?_, hxP⟩
        simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hxP
        rcases hxP with rfl | rfl | rfl
        · constructor <;> norm_num
        · constructor <;> norm_num
        · exact absurd hxQ h2
    · refine ⟨Set.Icc 0 1 \ Set.Icc (1 / 2) (1 / 2), ?_, ?_⟩
      · refine ⟨Set.diff_subset, Or.inr ?_⟩
        have hcomp : Set.Icc (0 : ℝ) 1 \ (Set.Icc 0 1 \ Set.Icc (1 / 2) (1 / 2)) =
            Set.Icc (1 / 2) (1 / 2) := by
          ext x
          simp only [Set.mem_diff, Set.mem_Icc]
          constructor
          · rintro ⟨hx, hnot⟩
            by_contra h
            exact hnot ⟨hx, h⟩
          · intro hx
            exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, fun h => h.2 hx⟩
        rw [hcomp]
        exact Set.ordConnected_Icc
      · ext x; constructor
        · rintro ⟨⟨_, hxnot⟩, hxP⟩
          simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hxP
          rcases hxP with rfl | rfl | rfl
          · exact h0
          · exact absurd ⟨le_refl _, le_refl _⟩ hxnot
          · exact h2
        · intro hxQ
          have hxP := hQ hxQ
          refine ⟨⟨?_, ?_⟩, hxP⟩
          · simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hxP
            rcases hxP with rfl | rfl | rfl <;> constructor <;> norm_num
          · intro hxmid
            have hx12 : x = 1 / 2 := le_antisymm hxmid.2 hxmid.1
            rw [hx12] at hxQ
            exact h1 hxQ
    · refine ⟨Set.Icc 0 0, icc_mem_D (by norm_num) (by norm_num), ?_⟩
      ext x; constructor
      · rintro ⟨hxI, hxP⟩
        have hx0 : x = 0 := le_antisymm hxI.2 hxI.1
        rw [hx0]; exact h0
      · intro hxQ
        have hxP := hQ hxQ
        refine ⟨?_, hxP⟩
        simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hxP
        rcases hxP with rfl | rfl | rfl
        · constructor <;> norm_num
        · exact absurd hxQ h1
        · exact absurd hxQ h2
    · refine ⟨Set.Icc (1 / 2) 1, icc_mem_D (by norm_num) (by norm_num), ?_⟩
      ext x; constructor
      · rintro ⟨hxI, hxP⟩
        simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hxP
        rcases hxP with rfl | rfl | rfl
        · linarith [hxI.1]
        · exact h1
        · exact h2
      · intro hxQ
        have hxP := hQ hxQ
        refine ⟨?_, hxP⟩
        simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hxP
        rcases hxP with rfl | rfl | rfl
        · exact absurd hxQ h0
        · constructor <;> norm_num
        · constructor <;> norm_num
    · refine ⟨Set.Icc (1 / 2) (1 / 2), icc_mem_D (by norm_num) (by norm_num), ?_⟩
      ext x; constructor
      · rintro ⟨hxI, _⟩
        have hx12 : x = 1 / 2 := le_antisymm hxI.2 hxI.1
        rw [hx12]; exact h1
      · intro hxQ
        have hxP := hQ hxQ
        refine ⟨?_, hxP⟩
        simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hxP
        rcases hxP with rfl | rfl | rfl
        · exact absurd hxQ h0
        · constructor <;> norm_num
        · exact absurd hxQ h2
    · refine ⟨Set.Icc 1 1, icc_mem_D (by norm_num) (by norm_num), ?_⟩
      ext x; constructor
      · rintro ⟨hxI, _⟩
        have hx1 : x = 1 := le_antisymm hxI.2 hxI.1
        rw [hx1]; exact h2
      · intro hxQ
        have hxP := hQ hxQ
        refine ⟨?_, hxP⟩
        simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hxP
        rcases hxP with rfl | rfl | rfl
        · exact absurd hxQ h0
        · exact absurd hxQ h1
        · constructor <;> norm_num
    · refine ⟨∅, ⟨Set.empty_subset _, Or.inl Set.ordConnected_empty⟩, ?_⟩
      ext x; constructor
      · rintro ⟨hx, _⟩; exact hx.elim
      · intro hxQ
        have hxP := hQ hxQ
        simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hxP
        rcases hxP with rfl | rfl | rfl
        · exact absurd hxQ h0
        · exact absurd hxQ h1
        · exact absurd hxQ h2

private lemma not_shatters_four (P : Finset ℝ) (hcard : 4 ≤ P.card)
    (hsub : (P : Set ℝ) ⊆ Set.Icc 0 1) : ¬ Shatters D P := by
  intro hS
  set L := P.sort (· ≤ ·)
  have hlen : 4 ≤ L.length := by
    rw [Finset.length_sort]
    exact hcard
  have hlt : L.Pairwise (· < ·) :=
    ((Finset.pairwise_sort P (· ≤ ·)).and (Finset.sort_nodup P (· ≤ ·))).imp
      (fun h => lt_of_le_of_ne h.1 h.2)
  set a := L[0]'(by omega)
  set b := L[1]'(by omega)
  set c := L[2]'(by omega)
  set d := L[3]'(by omega)
  have hab : a < b := List.pairwise_iff_getElem.mp hlt 0 1 (by omega) (by omega) (by omega)
  have hbc : b < c := List.pairwise_iff_getElem.mp hlt 1 2 (by omega) (by omega) (by omega)
  have hcd : c < d := List.pairwise_iff_getElem.mp hlt 2 3 (by omega) (by omega) (by omega)
  have haP : a ∈ (P : Set ℝ) := by
    rw [Finset.mem_coe, ← Finset.mem_sort (· ≤ ·)]
    exact List.getElem_mem (l := L) (by omega)
  have hbP : b ∈ (P : Set ℝ) := by
    rw [Finset.mem_coe, ← Finset.mem_sort (· ≤ ·)]
    exact List.getElem_mem (l := L) (by omega)
  have hcP : c ∈ (P : Set ℝ) := by
    rw [Finset.mem_coe, ← Finset.mem_sort (· ≤ ·)]
    exact List.getElem_mem (l := L) (by omega)
  have hdP : d ∈ (P : Set ℝ) := by
    rw [Finset.mem_coe, ← Finset.mem_sort (· ≤ ·)]
    exact List.getElem_mem (l := L) (by omega)
  have hQsub : ({a, c} : Set ℝ) ⊆ (P : Set ℝ) := by
    intro x hx
    rcases hx with rfl | rfl
    · exact haP
    · exact hcP
  rcases hS {a, c} hQsub with ⟨s, hsD, hsEq⟩
  have has : a ∈ s := by
    have : a ∈ s ∩ (P : Set ℝ) := by rw [hsEq]; exact Or.inl rfl
    exact this.1
  have hcs : c ∈ s := by
    have : c ∈ s ∩ (P : Set ℝ) := by rw [hsEq]; exact Or.inr rfl
    exact this.1
  have hbs : b ∉ s := by
    intro hb
    have : b ∈ ({a, c} : Set ℝ) := by rw [← hsEq]; exact ⟨hb, hbP⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with h | h <;> linarith
  have hds : d ∉ s := by
    intro hd
    have : d ∈ ({a, c} : Set ℝ) := by rw [← hsEq]; exact ⟨hd, hdP⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with h | h <;> linarith
  rcases hsD.2 with hconn | hcomp
  · exact hbs (hconn.out has hcs ⟨le_of_lt hab, le_of_lt hbc⟩)
  · have hbC : b ∈ Set.Icc (0 : ℝ) 1 \ s := ⟨hsub hbP, hbs⟩
    have hdC : d ∈ Set.Icc (0 : ℝ) 1 \ s := ⟨hsub hdP, hds⟩
    exact (hcomp.out hbC hdC ⟨le_of_lt hbc, le_of_lt hcd⟩).2 hcs

theorem main_proof :
    (∃ P : Finset ℝ, P.card = 3 ∧ (P : Set ℝ) ⊆ Set.Icc 0 1 ∧ Shatters D P) ∧
    (∀ P : Finset ℝ, 4 ≤ P.card → (P : Set ℝ) ⊆ Set.Icc 0 1 → ¬ Shatters D P) :=
  ⟨shatters_three, not_shatters_four⟩

end Mo260431

theorem OMA.solution : type_of% @OMA.S_mo_260431.main :=
  Mo260431.main_proof
