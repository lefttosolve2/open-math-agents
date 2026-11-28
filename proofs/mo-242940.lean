import OMAStatements.S_mo_242940
import Mathlib

-- Problem: mo-242940, a nonrecursive generating polynomial for the rows of a two-term recurrence
-- Upstream: formal-conjectures statements/mo-242940.lean:0 (declaration OMA.S_mo_242940.main)
-- Credit: @oceancheol (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Status of the mathematics: the statement is an elementary combinatorial reading of the recurrence
-- in the MathOverflow question 242940 (subsets counted by weight, an omitted index imposing a
-- cutoff). This file proves that statement; it is not claimed as a new result.
--
-- Proof idea. Induction on the row m. For base <= m an allowed subset of {base+1..m+1} either
-- omits m+1, and is then an allowed subset of {base+1..m} of weight at most cutoff (m+1), or
-- contains m+1 and is an allowed subset of {base+1..m} with m+1 inserted (lemma split). Hence the
-- generating polynomial of row m+1 is the truncated polynomial of row m plus X^(m+1) times the
-- polynomial of row m, which is the recurrence coefficientwise. For m < base both rows consist of
-- the empty subset only.

namespace MO242940

open OMA.S_mo_242940

theorem mem_allowed (base m : ℕ) (S : Finset ℕ) :
    S ∈ allowedSubsets base m ↔ (∀ x ∈ S, base + 1 ≤ x ∧ x ≤ m) ∧ Allowed base m S := by
  classical
  unfold allowedSubsets
  rw [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun x hx => Finset.mem_Icc.mp (h1 hx), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun x hx => Finset.mem_Icc.mpr (h1 x hx), h2⟩

theorem allowed_small (base k : ℕ) (hk : k ≤ base) (S : Finset ℕ) :
    S ∈ allowedSubsets base k ↔ S = ∅ := by
  rw [mem_allowed]
  constructor
  · rintro ⟨h, _⟩
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    have := h x hx
    omega
  · rintro rfl
    refine ⟨by simp, ?_⟩
    intro i hi
    have := Finset.mem_Icc.mp hi
    omega

theorem weight_insert (a : ℕ) (S : Finset ℕ) (h : a ∉ S) : weight (insert a S) = a + weight S := by
  unfold weight
  rw [Finset.sum_insert h]

theorem split (base m : ℕ) (hb : base ≤ m) :
    allowedSubsets base (m + 1) =
      (allowedSubsets base m).filter (fun S => weight S ≤ cutoff (m + 1)) ∪
        (allowedSubsets base m).image (insert (m + 1)) := by
  ext S
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_image]
  simp only [mem_allowed]
  constructor
  · rintro ⟨hsub, hall⟩
    by_cases hS : m + 1 ∈ S
    · right
      refine ⟨S.erase (m + 1), ⟨?_, ?_⟩, Finset.insert_erase hS⟩
      · intro x hx
        have h1 := hsub x (Finset.mem_of_mem_erase hx)
        have h2 := Finset.ne_of_mem_erase hx
        omega
      · intro i hi hiS'
        have hi' := Finset.mem_Icc.mp hi
        have hiS : i ∉ S := fun h => hiS' (Finset.mem_erase.mpr ⟨by omega, h⟩)
        have h3 := hall i (Finset.mem_Icc.mpr ⟨hi'.1, by omega⟩) hiS
        have e : (S.erase (m + 1)).filter (fun j => j ≤ i) = S.filter (fun j => j ≤ i) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, h⟩, h2⟩
            exact ⟨h, h2⟩
          · rintro ⟨h, h2⟩
            exact ⟨⟨by omega, h⟩, h2⟩
        rw [e]
        exact h3
    · left
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro x hx
        have h1 := hsub x hx
        have h2 : x ≠ m + 1 := fun h => hS (h ▸ hx)
        omega
      · intro i hi hiS
        have hi' := Finset.mem_Icc.mp hi
        exact hall i (Finset.mem_Icc.mpr ⟨hi'.1, by omega⟩) hiS
      · have h3 := hall (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩) hS
        have e : S.filter (fun j => j ≤ m + 1) = S :=
          Finset.filter_true_of_mem (fun x hx => (hsub x hx).2)
        rw [e] at h3
        exact h3
  · rintro (⟨⟨hsub, hall⟩, hw⟩ | ⟨S', ⟨hsub, hall⟩, rfl⟩)
    · refine ⟨fun x hx => ⟨(hsub x hx).1, by have := (hsub x hx).2; omega⟩, ?_⟩
      intro i hi hiS
      have hi' := Finset.mem_Icc.mp hi
      by_cases him : i = m + 1
      · subst him
        have e : S.filter (fun j => j ≤ m + 1) = S :=
          Finset.filter_true_of_mem (fun x hx => by have := (hsub x hx).2; omega)
        rw [e]
        exact hw
      · exact hall i (Finset.mem_Icc.mpr ⟨hi'.1, by omega⟩) hiS
    · refine ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ⟨by omega, le_refl _⟩
        · exact ⟨(hsub x hx').1, by have := (hsub x hx').2; omega⟩
      · intro i hi hiS
        have hi' := Finset.mem_Icc.mp hi
        have him : i ≠ m + 1 := fun h => hiS (h ▸ Finset.mem_insert_self _ _)
        have hiS' : i ∉ S' := fun h => hiS (Finset.mem_insert_of_mem h)
        have h3 := hall i (Finset.mem_Icc.mpr ⟨hi'.1, by omega⟩) hiS'
        have e : (insert (m + 1) S').filter (fun j => j ≤ i) = S'.filter (fun j => j ≤ i) := by
          rw [Finset.filter_insert, if_neg (by omega)]
        rw [e]
        exact h3

theorem gen_succ (base m : ℕ) (hb : base ≤ m) :
    generating base (m + 1) =
      (∑ S ∈ (allowedSubsets base m).filter (fun S => weight S ≤ cutoff (m + 1)),
          (Polynomial.X : Polynomial ℕ) ^ weight S) +
        (Polynomial.X : Polynomial ℕ) ^ (m + 1) * generating base m := by
  have hnot : ∀ S ∈ allowedSubsets base m, m + 1 ∉ S := by
    intro S hS h
    have := ((mem_allowed base m S).mp hS).1 _ h
    omega
  unfold generating
  rw [split base m hb, Finset.sum_union, Finset.sum_image, Finset.mul_sum]
  · congr 1
    refine Finset.sum_congr rfl ?_
    intro S hS
    rw [weight_insert _ _ (hnot S hS), pow_add]
  · intro S hS T hT h
    have h1 := Finset.erase_insert (hnot S hS)
    have h2 := Finset.erase_insert (hnot T hT)
    rw [← h1, ← h2, h]
  · rw [Finset.disjoint_left]
    intro S hS hS'
    have h1 := hnot S (Finset.mem_filter.mp hS).1
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS'
    exact h1 (Finset.mem_insert_self _ _)

theorem coeff_filter (A : Finset (Finset ℕ)) (c n : ℕ) :
    (∑ S ∈ A.filter (fun S => weight S ≤ c), (Polynomial.X : Polynomial ℕ) ^ weight S).coeff n =
      if n ≤ c then (∑ S ∈ A, (Polynomial.X : Polynomial ℕ) ^ weight S).coeff n else 0 := by
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, Finset.sum_filter]
  simp only [Polynomial.coeff_X_pow]
  split_ifs with hn
  · refine Finset.sum_congr rfl ?_
    intro S _
    by_cases h : n = weight S
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg h]
      split_ifs <;> rfl
  · refine Finset.sum_eq_zero ?_
    intro S _
    by_cases h : n = weight S
    · rw [if_neg (by omega)]
    · rw [if_neg h]
      split_ifs <;> rfl

end MO242940

theorem OMA.solution : type_of% @OMA.S_mo_242940.main := by
  intro base m
  induction m with
  | zero =>
    intro n
    have h : OMA.S_mo_242940.allowedSubsets base 0 = {∅} := by
      ext S
      rw [MO242940.allowed_small base 0 (Nat.zero_le _), Finset.mem_singleton]
    show (∑ S ∈ OMA.S_mo_242940.allowedSubsets base 0,
      (Polynomial.X : Polynomial ℕ) ^ OMA.S_mo_242940.weight S).coeff n = if n = 0 then 1 else 0
    rw [h, Finset.sum_singleton]
    simp [OMA.S_mo_242940.weight, Polynomial.coeff_one]
  | succ m ih =>
    intro n
    by_cases hb : base ≤ m
    · have hc : OMA.S_mo_242940.count base (m + 1) n =
          (if n ≤ OMA.S_mo_242940.cutoff (m + 1) then OMA.S_mo_242940.count base m n else 0) +
            (if m + 1 ≤ n then OMA.S_mo_242940.count base m (n - (m + 1)) else 0) := by
        rw [OMA.S_mo_242940.count, if_pos hb]
      rw [hc, MO242940.gen_succ base m hb, Polynomial.coeff_add, MO242940.coeff_filter,
        Polynomial.coeff_X_pow_mul', ← ih n, ← ih (n - (m + 1))]
      rfl
    · have hc : OMA.S_mo_242940.count base (m + 1) n = OMA.S_mo_242940.count base m n := by
        rw [OMA.S_mo_242940.count, if_neg hb]
      have h : OMA.S_mo_242940.allowedSubsets base (m + 1) = OMA.S_mo_242940.allowedSubsets base m := by
        ext S
        rw [MO242940.allowed_small base (m + 1) (by omega), MO242940.allowed_small base m (by omega)]
      rw [hc, ← ih n]
      show (∑ S ∈ OMA.S_mo_242940.allowedSubsets base (m + 1),
        (Polynomial.X : Polynomial ℕ) ^ OMA.S_mo_242940.weight S).coeff n = _
      rw [h]
      rfl
