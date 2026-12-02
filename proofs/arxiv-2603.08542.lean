import OMAStatements.S_arxiv_2603_08542
import Mathlib

open OMA.S_arxiv_2603_08542

lemma ncard_split_aux (S A : Set ℤ) (P : Prop) [Decidable P] (x : ℤ)
    (h : ∀ i, i ∈ S ↔ i ∈ A ∨ (P ∧ i = x)) (hx : x ∉ A) (hA : A.Finite) :
    (S.ncard : ℤ) = A.ncard + if P then 1 else 0 := by
  by_cases hP : P
  · have : S = insert x A := by
      ext i; rw [h i]; simp [hP, or_comm]
    rw [this, Set.ncard_insert_of_notMem hx hA, if_pos hP]; push_cast; ring
  · have : S = A := by
      ext i; rw [h i]; simp [hP]
    rw [this, if_neg hP]; ring

lemma step_aux (π : ℤ → ℤ) (hπ : Function.Bijective π)
    (hL : ∀ a : ℤ, (leftSet π a).Finite) (hR : ∀ a : ℤ, (rightSet π a).Finite) (a : ℤ) :
    (L π (a + 1) : ℤ) - (R π (a + 1) : ℤ) = (L π a : ℤ) - (R π a : ℤ) := by
  obtain ⟨c, hc⟩ := hπ.2 (a + 1)
  have hinj : ∀ i, π i = a + 1 ↔ i = c := fun i =>
    ⟨fun h => hπ.1 (h.trans hc.symm), fun h => h ▸ hc⟩
  let A : Set ℤ := {i | i ≤ a ∧ a + 1 < π i}
  let B : Set ℤ := {i | a + 1 < i ∧ π i ≤ a}
  have hA : A.Finite := (hL a).subset fun i hi => ⟨hi.1, by have := hi.2; omega⟩
  have hB : B.Finite := (hR a).subset fun i hi => ⟨by have := hi.1; omega, hi.2⟩
  have e1 := ncard_split_aux (leftSet π a) A (c ≤ a) c (by
      intro i
      simp only [leftSet, Set.mem_setOf_eq, A]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h3 : π i = a + 1
        · right; have := (hinj i).1 h3; subst this; exact ⟨h1, rfl⟩
        · left; exact ⟨h1, by omega⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, rfl⟩)
        · exact ⟨h1, by omega⟩
        · exact ⟨h1, by rw [hc]; omega⟩)
    (by simp only [A, Set.mem_setOf_eq, hc]; omega) hA
  have e2 := ncard_split_aux (leftSet π (a + 1)) A (a + 1 < π (a + 1)) (a + 1) (by
      intro i
      simp only [leftSet, Set.mem_setOf_eq, A]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h3 : i = a + 1
        · right; subst h3; exact ⟨h2, rfl⟩
        · left; exact ⟨by omega, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, rfl⟩)
        · exact ⟨by omega, h2⟩
        · exact ⟨le_refl _, h1⟩)
    (by simp only [A, Set.mem_setOf_eq]; omega) hA
  have e3 := ncard_split_aux (rightSet π a) B (π (a + 1) ≤ a) (a + 1) (by
      intro i
      simp only [rightSet, Set.mem_setOf_eq, B]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h3 : i = a + 1
        · right; subst h3; exact ⟨h2, rfl⟩
        · left; exact ⟨by omega, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, rfl⟩)
        · exact ⟨by omega, h2⟩
        · exact ⟨by omega, h1⟩)
    (by simp only [B, Set.mem_setOf_eq]; omega) hB
  have e4 := ncard_split_aux (rightSet π (a + 1)) B (a + 1 < c) c (by
      intro i
      simp only [rightSet, Set.mem_setOf_eq, B]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h3 : π i = a + 1
        · right; have := (hinj i).1 h3; subst this; exact ⟨h1, rfl⟩
        · left; exact ⟨h1, by omega⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, rfl⟩)
        · exact ⟨h1, by omega⟩
        · exact ⟨h1, by rw [hc]⟩)
    (by simp only [B, Set.mem_setOf_eq, hc]; omega) hB
  simp only [L, R]
  rw [e1, e2, e3, e4]
  by_cases hca : c = a + 1
  · subst hca
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · have hne : π (a + 1) ≠ a + 1 := fun h => hca ((hinj _).1 h).symm
    split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_08542.main := by
  intro π hπ hL hR a b
  have key : ∀ a : ℤ, (L π a : ℤ) - (R π a : ℤ) = (L π 0 : ℤ) - (R π 0 : ℤ) := by
    intro a
    induction a using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [step_aux π hπ hL hR]; exact ih
    | pred n ih =>
      rw [← ih, ← step_aux π hπ hL hR (-(n : ℤ) - 1)]
      ring_nf
  rw [key a, key b]
