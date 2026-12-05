import OMAStatements.S_mo_195303
import Mathlib

/-!
The same index set works in both directions. If `A` is the set of uncovered points and `k` its size,
the retained set has `k + 1` elements and total weight `1 + 2 k`, so the average is at most one
exactly when `k = 0`, that is when every point is covered.
-/

theorem OMA.solution : type_of% @OMA.S_mo_195303.main := by
  intro U J _ _ _ cover s
  classical
  have key : ∀ I : Finset J, ((∑ x ∈ OMA.S_mo_195303.retained cover I, OMA.S_mo_195303.weight x) /
      ((OMA.S_mo_195303.retained cover I).card : ℝ) ≤ 1 ↔ ∀ u : U, ∃ i ∈ I, u ∈ cover i) := by
    intro I
    obtain ⟨A, hA⟩ : ∃ A : Finset U, A = Finset.univ.filter (fun u : U => ∀ i ∈ I, u ∉ cover i) :=
      ⟨_, rfl⟩
    have hr : OMA.S_mo_195303.retained cover I = insert none (A.image some) := by
      ext x
      simp [OMA.S_mo_195303.retained, hA]
    have hnot : (none : Option U) ∉ A.image some := by simp
    have hcard : (insert none (A.image some)).card = A.card + 1 := by
      rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ (Option.some_injective _)]
    have hsum : ∑ x ∈ insert none (A.image some), OMA.S_mo_195303.weight x = 1 + 2 * (A.card : ℝ) := by
      rw [Finset.sum_insert hnot, Finset.sum_image (fun a _ b _ h => Option.some_injective _ h)]
      simp only [OMA.S_mo_195303.weight, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hr, hsum, hcard]
    push_cast
    rw [div_le_one (by positivity)]
    constructor
    · intro h u
      have h0 : (A.card : ℝ) = 0 := le_antisymm (by linarith) (Nat.cast_nonneg _)
      rw [Nat.cast_eq_zero, Finset.card_eq_zero, hA, Finset.filter_eq_empty_iff] at h0
      by_contra hu
      exact h0 (Finset.mem_univ u) (fun i hi hui => hu ⟨i, hi, hui⟩)
    · intro h
      have hA0 : A = ∅ := by
        rw [hA, Finset.filter_eq_empty_iff]
        intro u _ hu
        obtain ⟨i, hi, hui⟩ := h u
        exact hu i hi hui
      rw [hA0]
      simp
  constructor
  · rintro ⟨I, h1, h2, h3⟩
    exact ⟨I, h1, h2, (key I).2 h3⟩
  · rintro ⟨I, h1, h2, h3⟩
    exact ⟨I, h1, h2, (key I).1 h3⟩
