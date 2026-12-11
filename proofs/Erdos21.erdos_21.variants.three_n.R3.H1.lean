import OMAReductions.R_Erdos21_erdos_21_variants_three_n_R3

-- Proof of Erdos21.erdos_21.variants.three_n.R3.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos21.erdos_21.variants.three_n.R3.H1`

Proves:
1. Exact base values `Erdos21.f 1 = 1` (witness `{{0}}`) and `Erdos21.f 2 = 3` (witness
   `{{0, 1}, {1, 2}, {0, 2}}`; any family of size `≤ 2` of intersecting 2-sets shares a common
   element `x`, violating the disjointness requirement for `S = {x}`).
2. Direct `sInf`-elimination upper and lower bounds for `Erdos21.f n`.
-/

namespace OMA.P_Erdos21_erdos_21_variants_three_n_R3_H1

open Finset

lemma f_le_of_exists (n u : ℕ)
    (h : ∃ F : Finset (Finset ℕ), Erdos21.IsErdosLovaszFamily n F ∧ F.card ≤ u) :
    Erdos21.f n ≤ u := by
  obtain ⟨F, hF, hcard⟩ := h
  unfold Erdos21.f
  have hmem : F.card ∈ {m : ℕ | ∃ F : Finset (Finset ℕ), Erdos21.IsErdosLovaszFamily n F ∧ F.card = m} :=
    ⟨F, hF, rfl⟩
  exact (Nat.sInf_le hmem).trans hcard

lemma le_f_of_forall (n l : ℕ)
    (hne : ∃ F : Finset (Finset ℕ), Erdos21.IsErdosLovaszFamily n F)
    (h : ∀ F : Finset (Finset ℕ), Erdos21.IsErdosLovaszFamily n F → l ≤ F.card) :
    l ≤ Erdos21.f n := by
  obtain ⟨F0, hF0⟩ := hne
  unfold Erdos21.f
  refine le_csInf ⟨F0.card, F0, hF0, rfl⟩ ?_
  rintro m ⟨F, hF, rfl⟩
  exact h F hF

lemma f_one_eq : Erdos21.f 1 = 1 := by
  have hfam : Erdos21.IsErdosLovaszFamily 1 ({{0}} : Finset (Finset ℕ)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro A hA; rw [Finset.mem_singleton.mp hA]; simp
    · intro A hA B hB; rw [Finset.mem_singleton.mp hA, Finset.mem_singleton.mp hB]; simp
    · intro S hS
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hS0
      exact ⟨{0}, Finset.mem_singleton_self _, Finset.disjoint_empty_left _⟩
  apply le_antisymm (f_le_of_exists 1 1 ⟨{{0}}, hfam, by simp⟩)
  refine le_f_of_forall 1 1 ⟨{{0}}, hfam⟩ fun F hF => ?_
  obtain ⟨A, hAF, _⟩ := hF.2.2 ∅ (by simp)
  exact Finset.card_pos.mpr ⟨A, hAF⟩

lemma f_two_eq : Erdos21.f 2 = 3 := by
  let F3 : Finset (Finset ℕ) := {{0, 1}, {1, 2}, {0, 2}}
  have hfam : Erdos21.IsErdosLovaszFamily 2 F3 := by
    refine ⟨?_, ?_, ?_⟩
    · intro A hA
      simp only [F3, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl <;> decide
    · intro A hA B hB
      simp only [F3, Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨0, by decide⟩
    · intro S hS
      have hle1 : S.card ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
        subst hSe
        exact ⟨{0, 1}, by simp [F3], Finset.disjoint_empty_left _⟩
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
        by_cases hx0 : x = 0
        · subst hx0; exact ⟨{1, 2}, by simp [F3], by decide⟩
        · by_cases hx1 : x = 1
          · subst hx1; exact ⟨{0, 2}, by simp [F3], by decide⟩
          · exact ⟨{0, 1}, by simp [F3], Finset.disjoint_singleton_left.mpr (by simp [hx0, hx1])⟩
  have hF3_card : F3.card = 3 := by decide
  apply le_antisymm (f_le_of_exists 2 3 ⟨F3, hfam, hF3_card.le⟩)
  refine le_f_of_forall 2 3 ⟨F3, hfam⟩ fun F hF => ?_
  by_contra hlt
  have hle2 : F.card ≤ 2 := by omega
  rcases (show F.card = 0 ∨ F.card = 1 ∨ F.card = 2 by omega) with h0 | h1 | h2
  · obtain ⟨A, hAF, _⟩ := hF.2.2 ∅ (by simp)
    have := Finset.card_pos.mpr ⟨A, hAF⟩
    omega
  · obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp h1
    have hA2 : A.card = 2 := hF.1 A (Finset.mem_singleton_self A)
    obtain ⟨x, hxA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    obtain ⟨B, hBF, hdisj⟩ := hF.2.2 {x} (by simp)
    rw [Finset.mem_singleton.mp hBF] at hdisj
    exact Finset.disjoint_singleton_left.mp hdisj hxA
  · obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.mp h2
    obtain ⟨x, hx⟩ := hF.2.1 A (by simp) B (by simp)
    obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
    obtain ⟨C, hCF, hdisj⟩ := hF.2.2 {x} (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hCF
    rcases hCF with rfl | rfl
    · exact Finset.disjoint_singleton_left.mp hdisj hxA
    · exact Finset.disjoint_singleton_left.mp hdisj hxB

end OMA.P_Erdos21_erdos_21_variants_three_n_R3_H1

theorem OMA.solution : OMA.R_Erdos21_erdos_21_variants_three_n_R3.H1 :=
  ⟨⟨OMA.P_Erdos21_erdos_21_variants_three_n_R3_H1.f_one_eq,
    OMA.P_Erdos21_erdos_21_variants_three_n_R3_H1.f_two_eq⟩,
   OMA.P_Erdos21_erdos_21_variants_three_n_R3_H1.f_le_of_exists,
   OMA.P_Erdos21_erdos_21_variants_three_n_R3_H1.le_f_of_forall⟩
