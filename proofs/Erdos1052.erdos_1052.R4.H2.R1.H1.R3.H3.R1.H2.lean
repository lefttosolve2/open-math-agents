import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R3_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R4.H2.R1.H1.R3.H3.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R4.H2.R1.H1.R3.H3.R1
-- Erdos1052.erdos_1052.R4.H2.R1.H1.R3.H3.R1. Credit: @palvimaki.
-- H2 := ∀ (S I : Finset ℕ) (F : Finset ℕ → Finset ℕ), I ⊆ S →
--        (∀ A ⊆ S, A ⊆ F A ∧ F A ⊆ S) →
--        ∀ d : ℕ, (S \ I).card ≤ d → ∀ k : ℕ, (F^[k]) I ⊆ (F^[d]) I
--
-- Idea. Induction on d. The iterates of I stay in S and they increase.
-- 1. If (S \ I).card ≤ 0, then I = S. Then S is a fixed point of each iterate.
-- 2. If F I = I, then each iterate of I is I.
-- 3. Else I ⊊ F I ⊆ S. One element of S \ I is in F I, so (S \ F I).card ≤ d.
--    The hypothesis of induction at F I gives the claim for the iterates k ≥ 1.

namespace OMA.Erdos1052Iteration

-- Each iterate of a subset A of S contains A and is contained in S.
private theorem iter_mem {S : Finset ℕ} {F : Finset ℕ → Finset ℕ}
    (hF : ∀ A ⊆ S, A ⊆ F A ∧ F A ⊆ S) {A : Finset ℕ} (hA : A ⊆ S) (k : ℕ) :
    A ⊆ (F^[k]) A ∧ (F^[k]) A ⊆ S := by
  induction k with
  | zero => exact ⟨subset_rfl, hA⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := hF _ h2
    rw [Function.iterate_succ_apply']
    exact ⟨h1.trans h3, h4⟩

-- A fixed point of F is a fixed point of each iterate of F.
private theorem iter_fix {F : Finset ℕ → Finset ℕ} {A : Finset ℕ} (h : F A = A) (k : ℕ) :
    (F^[k]) A = A := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, h]

-- The claim, with the induction on d.
private theorem iter_stab {S : Finset ℕ} {F : Finset ℕ → Finset ℕ}
    (hF : ∀ A ⊆ S, A ⊆ F A ∧ F A ⊆ S) (d : ℕ) :
    ∀ I : Finset ℕ, I ⊆ S → (S \ I).card ≤ d → ∀ k : ℕ, (F^[k]) I ⊆ (F^[d]) I := by
  induction d with
  | zero =>
    intro I hIS hcard k
    have hempty : S \ I = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hSI : S ⊆ I := by
      intro x hx
      by_contra hxI
      have hx' : x ∈ S \ I := Finset.mem_sdiff.mpr ⟨hx, hxI⟩
      rw [hempty] at hx'
      simp at hx'
    have hI : I = S := subset_antisymm hIS hSI
    have hS : (F^[k]) S = S :=
      subset_antisymm (iter_mem hF subset_rfl k).2 (iter_mem hF subset_rfl k).1
    rw [hI, hS]
    simp
  | succ d ih =>
    intro I hIS hcard k
    by_cases hstep : F I = I
    · simp [iter_fix hstep]
    · obtain ⟨hsub, hFS⟩ := hF I hIS
      obtain ⟨x, hx, hxI⟩ :=
        Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hstep h.symm⟩)
      have hcard' : (S \ F I).card ≤ d := by
        have h1 : S \ F I ⊆ S \ I := Finset.sdiff_subset_sdiff subset_rfl hsub
        have h2 : S \ F I ≠ S \ I := by
          intro heq
          have hx' : x ∈ S \ I := Finset.mem_sdiff.mpr ⟨hFS hx, hxI⟩
          rw [← heq] at hx'
          exact (Finset.mem_sdiff.mp hx').2 hx
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h1, h2⟩)
        omega
      cases k with
      | zero =>
        rw [Function.iterate_succ_apply]
        exact hsub.trans (iter_mem hF hFS d).1
      | succ k =>
        have h1 := ih (F I) hFS hcard' k
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        exact h1

end OMA.Erdos1052Iteration

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R3_H3_R1.H2 := by
  intro S I F hIS hF d hcard k
  exact OMA.Erdos1052Iteration.iter_stab hF d I hIS hcard k
