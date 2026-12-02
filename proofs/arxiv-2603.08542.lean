import OMAStatements.S_arxiv_2603_08542
import Mathlib

namespace A260308542

open OMA.S_arxiv_2603_08542

lemma ncard_single (c : ℤ) (P : ℤ → Prop) [DecidablePred P] :
    ({i | i = c ∧ P i} : Set ℤ).ncard = if P c then 1 else 0 := by
  split_ifs with h
  · have : ({i | i = c ∧ P i} : Set ℤ) = {c} := by
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · exact fun h' => h'.1
      · rintro rfl; exact ⟨rfl, h⟩
    rw [this, Set.ncard_singleton]
  · have : ({i | i = c ∧ P i} : Set ℤ) = ∅ := by
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl; exact h
    rw [this, Set.ncard_empty]

lemma step (π : ℤ → ℤ) (hπ : Function.Bijective π)
    (hL : ∀ a : ℤ, (leftSet π a).Finite) (hR : ∀ a : ℤ, (rightSet π a).Finite) (a : ℤ) :
    (L π (a + 1) : ℤ) - (R π (a + 1) : ℤ) = (L π a : ℤ) - (R π a : ℤ) := by
  classical
  obtain ⟨c, hc⟩ := hπ.2 (a + 1)
  have hcu : ∀ i, π i = a + 1 ↔ i = c := fun i =>
    ⟨fun h => hπ.1 (h.trans hc.symm), fun h => h ▸ hc⟩
  set S : Set ℤ := {i | i ≤ a ∧ a + 1 < π i}
  set T : Set ℤ := {i | a + 1 < i ∧ π i ≤ a}
  have hSf : S.Finite := (hL a).subset fun i hi => ⟨hi.1, by linarith [hi.2]⟩
  have hTf : T.Finite := (hR a).subset fun i hi => ⟨by linarith [hi.1], hi.2⟩
  -- the four decompositions
  have e1 : leftSet π (a + 1) = S ∪ {i | i = a + 1 ∧ a + 1 < π i} := by
    ext i; simp only [leftSet, S, Set.mem_union, Set.mem_ofPred_eq]; constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_eq_of_le h1 with h | h
      · left; exact ⟨by omega, h2⟩
      · right; exact ⟨h, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨h1.le, h2⟩
  have e2 : leftSet π a = S ∪ {i | i = c ∧ i ≤ a} := by
    ext i; simp only [leftSet, S, Set.mem_union, Set.mem_ofPred_eq]; constructor
    · rintro ⟨h1, h2⟩
      by_cases h : π i = a + 1
      · right; exact ⟨(hcu i).1 h, h1⟩
      · left; exact ⟨h1, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by omega⟩
      · refine ⟨h2, ?_⟩; rw [(hcu i).2 h1]; omega
  have e3 : rightSet π (a + 1) = T ∪ {i | i = c ∧ a + 1 < i} := by
    ext i; simp only [rightSet, T, Set.mem_union, Set.mem_ofPred_eq]; constructor
    · rintro ⟨h1, h2⟩
      by_cases h : π i = a + 1
      · right; exact ⟨(hcu i).1 h, h1⟩
      · left; exact ⟨h1, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by omega⟩
      · refine ⟨h2, ?_⟩; rw [(hcu i).2 h1]
  have e4 : rightSet π a = T ∪ {i | i = a + 1 ∧ π i ≤ a} := by
    ext i; simp only [rightSet, T, Set.mem_union, Set.mem_ofPred_eq]; constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_eq_of_le (show a + 1 ≤ i by omega) with h | h
      · left; exact ⟨h, h2⟩
      · right; exact ⟨h.symm, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, h2⟩
  have d1 : Disjoint S {i | i = a + 1 ∧ a + 1 < π i} :=
    Set.disjoint_left.2 fun i hi hj => by simp only [S, Set.mem_ofPred_eq] at hi hj; omega
  have d2 : Disjoint S {i | i = c ∧ i ≤ a} :=
    Set.disjoint_left.2 fun i hi hj => by
      simp only [S, Set.mem_ofPred_eq] at hi hj
      have := (hcu i).2 hj.1; omega
  have d3 : Disjoint T {i | i = c ∧ a + 1 < i} :=
    Set.disjoint_left.2 fun i hi hj => by
      simp only [T, Set.mem_ofPred_eq] at hi hj
      have := (hcu i).2 hj.1; omega
  have d4 : Disjoint T {i | i = a + 1 ∧ π i ≤ a} :=
    Set.disjoint_left.2 fun i hi hj => by simp only [T, Set.mem_ofPred_eq] at hi hj; omega
  have fin1 : ({i | i = a + 1 ∧ a + 1 < π i} : Set ℤ).Finite :=
    (Set.finite_singleton (a + 1)).subset fun i hi => hi.1
  have fin2 : ({i | i = c ∧ i ≤ a} : Set ℤ).Finite :=
    (Set.finite_singleton c).subset fun i hi => hi.1
  have fin3 : ({i | i = c ∧ a + 1 < i} : Set ℤ).Finite :=
    (Set.finite_singleton c).subset fun i hi => hi.1
  have fin4 : ({i | i = a + 1 ∧ π i ≤ a} : Set ℤ).Finite :=
    (Set.finite_singleton (a + 1)).subset fun i hi => hi.1
  unfold L R
  rw [e1, e2, e3, e4, Set.ncard_union_eq d1 hSf fin1, Set.ncard_union_eq d2 hSf fin2,
    Set.ncard_union_eq d3 hTf fin3, Set.ncard_union_eq d4 hTf fin4,
    ncard_single (a + 1) (fun i => a + 1 < π i), ncard_single c (fun i => i ≤ a),
    ncard_single c (fun i => a + 1 < i), ncard_single (a + 1) (fun i => π i ≤ a)]
  by_cases hca : c = a + 1
  · have h1 : π (a + 1) = a + 1 := by have h := hc; rw [hca] at h; exact h
    simp only [h1, hca]
    split_ifs <;> first | omega | (push_cast; ring)
  · have h1 : π (a + 1) ≠ a + 1 := fun h => hca ((hcu (a + 1)).1 h).symm
    split_ifs <;> push_cast <;> omega

theorem final : ∀ π : ℤ → ℤ, Function.Bijective π →
      (∀ a : ℤ, (leftSet π a).Finite) → (∀ a : ℤ, (rightSet π a).Finite) →
      ∀ a b : ℤ, (L π a : ℤ) - (R π a : ℤ) = (L π b : ℤ) - (R π b : ℤ) := by
  intro π hπ hL hR
  have h0 : ∀ b : ℤ, (L π b : ℤ) - (R π b : ℤ) = (L π 0 : ℤ) - (R π 0 : ℤ) := by
    intro b
    induction b using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [step π hπ hL hR, ih]
    | pred n ih =>
      have := step π hπ hL hR (-(n : ℤ) - 1)
      simp only [sub_add_cancel] at this
      rw [← this, ih]
  intro a b
  rw [h0 a, h0 b]

end A260308542

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_08542.main := A260308542.final
