import OMAStatements.S_mo_410630
import Mathlib

namespace OMA.P_mo_410630

open OMA.S_mo_410630

/-- A sum over `range (n + 2)` of a sequence vanishing from index 2 on. -/
lemma sum_two {M : Type} [AddCommMonoid M] (f : ℕ → M) (hf : ∀ r, f (r + 2) = 0) (n : ℕ) :
    ∑ r ∈ Finset.range (n + 2), f r = f 0 + f 1 := by
  induction n with
  | zero => simp [Finset.sum_range_succ]
  | succ k ih => rw [Finset.sum_range_succ f (k + 2), ih, hf, add_zero]

/-- First counterexample: `G = ℤ`, grade 0 part `2 * A`, grade 1 part `-A`. -/
def g1 : ℕ → ℤ →+ ℤ
  | 0 => { toFun := fun A => 2 * A, map_zero' := by simp, map_add' := by intro x y; ring }
  | 1 => { toFun := fun A => -A, map_zero' := by simp, map_add' := by intro x y; ring }
  | _ + 2 => 0

lemma g1_zero (A : ℤ) : g1 0 A = 2 * A := rfl

lemma g1_one (A : ℤ) : g1 1 A = -A := rfl

lemma g1_add_two (n : ℕ) (A : ℤ) : g1 (n + 2) A = 0 := rfl

lemma a6_g1 : A6 ℤ g1 := by
  refine ⟨fun A => ⟨2, ?_⟩, ?_, ?_⟩
  · intro r hr
    obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
    exact g1_add_two n A
  · intro A N hN
    match N, hN with
    | 0, hN =>
      have h0 := hN 0 (le_refl 0)
      rw [g1_zero] at h0
      have hA : A = 0 := by omega
      subst hA
      simp
    | 1, hN =>
      have h1 := hN 1 (le_refl 1)
      rw [g1_one] at h1
      have hA : A = 0 := by omega
      subst hA
      simp
    | n + 2, hN =>
      rw [sum_two (fun r => g1 r A) (fun r => g1_add_two r A) n, g1_zero, g1_one]
      ring
  · intro lam hlam A r
    rw [g1_zero] at hlam
    have hl : lam = 0 := by omega
    subst hl
    simp

lemma not_unique_g1 : ¬ Unique ℤ g1 := by
  intro h
  have hB : ∀ r, (fun r : ℕ => if r = 1 then (1 : ℤ) else 0) r ∈ Grade ℤ g1 r := by
    intro r
    by_cases hr : r = 1
    · subst hr
      exact ⟨-1, by simp [g1_one]⟩
    · exact ⟨0, by simp [hr]⟩
  have hsum : (1 : ℤ) = ∑ r ∈ Finset.range 2, (fun r : ℕ => if r = 1 then (1 : ℤ) else 0) r := by
    simp [Finset.sum_range_succ]
  have key := h 1 2 _ hB hsum 0 (by norm_num)
  simp [g1_zero] at key

/-- Second counterexample: `G = ℤ × ℤ` graded by the two coordinates. -/
def g2 : ℕ → ℤ × ℤ →+ ℤ × ℤ
  | 0 => { toFun := fun A => (A.1, 0), map_zero' := rfl, map_add' := by intro x y; ext <;> simp }
  | 1 => { toFun := fun A => (0, A.2), map_zero' := rfl, map_add' := by intro x y; ext <;> simp }
  | _ + 2 => 0

lemma g2_zero (A : ℤ × ℤ) : g2 0 A = (A.1, 0) := rfl

lemma g2_one (A : ℤ × ℤ) : g2 1 A = (0, A.2) := rfl

lemma g2_add_two (n : ℕ) (A : ℤ × ℤ) : g2 (n + 2) A = 0 := rfl

lemma comm_g2 (lam A : ℤ × ℤ) (s : ℕ) :
    g2 s (lam * A) = lam * g2 s A ∧ lam * g2 s A = g2 s A * lam := by
  refine ⟨?_, mul_comm _ _⟩
  match s with
  | 0 =>
    rw [g2_zero, g2_zero]
    ext <;> simp
  | 1 =>
    rw [g2_one, g2_one]
    ext <;> simp
  | n + 2 =>
    rw [g2_add_two, g2_add_two]
    simp

lemma a6_g2 : A6 (ℤ × ℤ) g2 := by
  refine ⟨fun A => ⟨2, ?_⟩, ?_, ?_⟩
  · intro r hr
    obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
    exact g2_add_two n A
  · intro A N hN
    match N, hN with
    | 0, hN =>
      have h0 := hN 0 (le_refl 0)
      have h1 := hN 1 (by norm_num)
      rw [g2_zero] at h0
      rw [g2_one] at h1
      have ha : A.1 = 0 := by simpa using congrArg Prod.fst h0
      have hb : A.2 = 0 := by simpa using congrArg Prod.snd h1
      rw [Finset.range_zero, Finset.sum_empty]
      exact Prod.ext ha hb
    | 1, hN =>
      have h1 := hN 1 (le_refl 1)
      rw [g2_one] at h1
      have hb : A.2 = 0 := by simpa using congrArg Prod.snd h1
      rw [Finset.sum_range_one, g2_zero]
      exact Prod.ext rfl hb
    | n + 2, hN =>
      rw [sum_two (fun r => g2 r A) (fun r => g2_add_two r A) n, g2_zero, g2_one]
      ext <;> simp
  · intro lam _ A r
    exact comm_g2 lam A r

lemma unique_g2 : Unique (ℤ × ℤ) g2 := by
  intro A N B hB hA r hr
  have hB0 : (B 0).2 = 0 := by
    obtain ⟨x, hx⟩ := hB 0
    rw [← hx, g2_zero]
  have hB1 : (B 1).1 = 0 := by
    obtain ⟨x, hx⟩ := hB 1
    rw [← hx, g2_one]
  have hB2 : ∀ n, B (n + 2) = 0 := by
    intro n
    obtain ⟨x, hx⟩ := hB (n + 2)
    rw [← hx, g2_add_two]
  match N, hA, hr with
  | 0, _, hr => exact absurd hr (Nat.not_lt_zero r)
  | 1, hA, hr =>
    have hr0 : r = 0 := by omega
    subst hr0
    rw [Finset.sum_range_one] at hA
    rw [hA, g2_zero]
    exact Prod.ext rfl hB0
  | n + 2, hA, hr =>
    rw [sum_two B hB2 n] at hA
    match r, hr with
    | 0, _ =>
      rw [hA, g2_zero]
      ext <;> simp [hB0, hB1]
    | 1, _ =>
      rw [hA, g2_one]
      ext <;> simp [hB0, hB1]
    | k + 2, _ =>
      rw [hB2, g2_add_two]

end OMA.P_mo_410630

open OMA.S_mo_410630 OMA.P_mo_410630

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410630.main) := by
  intro h
  rcases h with h | h | h
  · exact not_unique_g1 (h ℤ g1 a6_g1)
  · obtain ⟨x, hx⟩ := h (ℤ × ℤ) g2 a6_g2 unique_g2
    rw [g2_zero] at hx
    have h2 := congrArg Prod.snd hx
    simp at h2
  · have h3 := h (ℤ × ℤ) g2 a6_g2 unique_g2
    have hmem : ((0, 1) : ℤ × ℤ) ∈ Grade (ℤ × ℤ) g2 1 := ⟨(0, 1), rfl⟩
    have hz := h3 1 one_ne_zero (0, 1) hmem (fun A s => comm_g2 (0, 1) A s)
    have h2 := congrArg Prod.snd hz
    simp at h2
