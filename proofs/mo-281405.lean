import OMAStatements.S_mo_281405
import Mathlib

-- Problem mo-281405: the characterization given in the comments on MathOverflow.
-- Multiplying by the transposition of the values i, i + 1 changes the inversion set by exactly
-- the pair of positions holding those two values, so the length goes up by one exactly when
-- i stands before i + 1. Distinct simple transpositions give distinct products.

open OMA.S_mo_281405

namespace OMA.P_mo_281405

variable {n : ℕ}

def inv (v : Equiv.Perm (Fin (n + 1))) : Finset (Fin (n + 1) × Fin (n + 1)) :=
  Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2 ∧ v p.2 < v p.1)

lemma length_eq (v : Equiv.Perm (Fin (n + 1))) : length v = (inv v).card := rfl

lemma s_lt_iff (i : Fin n) (u w : Fin (n + 1))
    (h1 : ¬ (u = i.castSucc ∧ w = i.succ)) (h2 : ¬ (u = i.succ ∧ w = i.castSucc)) :
    s i u < s i w ↔ u < w := by
  unfold s
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  simp only [Fin.ext_iff, Fin.lt_iff_val_lt_val, Fin.val_castSucc, Fin.val_succ] at *
  split_ifs <;> simp only [Fin.ext_iff, Fin.lt_iff_val_lt_val, Fin.val_castSucc,
    Fin.val_succ] at * <;> omega

lemma s_castSucc (i : Fin n) : s i i.castSucc = i.succ := by
  simp [s]

lemma s_succ (i : Fin n) : s i i.succ = i.castSucc := by
  simp [s]

lemma castSucc_lt_succ' (i : Fin n) : i.castSucc < i.succ := Fin.castSucc_lt_succ

lemma ai (v : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1)) : v (v⁻¹ x) = x := by
  rw [Equiv.Perm.inv_def]
  exact Equiv.apply_symm_apply v x

lemma mem_inv (v : Equiv.Perm (Fin (n + 1))) (x y : Fin (n + 1)) :
    (x, y) ∈ inv v ↔ x < y ∧ v y < v x := by
  simp [inv]

lemma mem_inv_mul (i : Fin n) (v : Equiv.Perm (Fin (n + 1))) (x y : Fin (n + 1))
    (hxy : x < y) (h1 : ¬ (x = v⁻¹ i.succ ∧ y = v⁻¹ i.castSucc))
    (h2 : ¬ (x = v⁻¹ i.castSucc ∧ y = v⁻¹ i.succ)) :
    (x, y) ∈ inv (s i * v) ↔ (x, y) ∈ inv v := by
  rw [mem_inv, mem_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, s_lt_iff i (v y) (v x)]
  · intro ⟨h, h'⟩
    apply h1
    constructor
    · rw [← h']; simp
    · rw [← h]; simp
  · intro ⟨h, h'⟩
    apply h2
    constructor
    · rw [← h']; simp
    · rw [← h]; simp

lemma length_up (i : Fin n) (v : Equiv.Perm (Fin (n + 1)))
    (h : v⁻¹ i.castSucc < v⁻¹ i.succ) : length (s i * v) = length v + 1 := by
  rw [length_eq, length_eq]
  have hnot : (v⁻¹ i.castSucc, v⁻¹ i.succ) ∉ inv v := by
    rw [mem_inv, ai, ai, not_and, not_lt]
    intro _
    exact (castSucc_lt_succ' i).le
  have heq : inv (s i * v) = insert (v⁻¹ i.castSucc, v⁻¹ i.succ) (inv v) := by
    ext ⟨x, y⟩
    rw [Finset.mem_insert]
    by_cases hp : x = v⁻¹ i.castSucc ∧ y = v⁻¹ i.succ
    · obtain ⟨rfl, rfl⟩ := hp
      simp only [true_or, iff_true]
      rw [mem_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ai, ai, s_castSucc, s_succ]
      exact ⟨h, castSucc_lt_succ' i⟩
    · have hp' : (x, y) ≠ (v⁻¹ i.castSucc, v⁻¹ i.succ) := by
        intro e; apply hp; simp only [Prod.mk.injEq] at e; exact e
      simp only [hp', false_or]
      by_cases hxy : x < y
      · apply mem_inv_mul i v x y hxy _ hp
        rintro ⟨rfl, rfl⟩
        exact absurd (h.trans hxy) (lt_irrefl _)
      · simp [mem_inv, hxy]
  rw [heq, Finset.card_insert_of_notMem hnot]

lemma length_down (i : Fin n) (v : Equiv.Perm (Fin (n + 1)))
    (h : v⁻¹ i.succ < v⁻¹ i.castSucc) : length (s i * v) + 1 = length v := by
  rw [length_eq, length_eq]
  have hmem : (v⁻¹ i.succ, v⁻¹ i.castSucc) ∈ inv v := by
    rw [mem_inv, ai, ai]
    exact ⟨h, castSucc_lt_succ' i⟩
  have heq : inv (s i * v) = (inv v).erase (v⁻¹ i.succ, v⁻¹ i.castSucc) := by
    ext ⟨x, y⟩
    rw [Finset.mem_erase]
    by_cases hp : x = v⁻¹ i.succ ∧ y = v⁻¹ i.castSucc
    · obtain ⟨rfl, rfl⟩ := hp
      simp only [ne_eq, not_true_eq_false, false_and, iff_false]
      rw [mem_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ai, ai, s_castSucc, s_succ,
        not_and, not_lt]
      intro _
      exact (castSucc_lt_succ' i).le
    · have hp' : (x, y) ≠ (v⁻¹ i.succ, v⁻¹ i.castSucc) := by
        intro e; apply hp; simp only [Prod.mk.injEq] at e; exact e
      simp only [ne_eq, hp', not_false_eq_true, true_and]
      by_cases hxy : x < y
      · apply mem_inv_mul i v x y hxy hp
        rintro ⟨rfl, rfl⟩
        exact absurd (h.trans hxy) (lt_irrefl _)
      · simp [mem_inv, hxy]
  rw [heq]
  exact Finset.card_erase_add_one hmem

lemma up_iff (i : Fin n) (v : Equiv.Perm (Fin (n + 1))) :
    length (s i * v) = length v + 1 ↔ v⁻¹ i.castSucc < v⁻¹ i.succ := by
  constructor
  · intro h
    by_contra hc
    have hne : v⁻¹ i.castSucc ≠ v⁻¹ i.succ := by
      intro e
      have := v⁻¹.injective e
      exact absurd this (castSucc_lt_succ' i).ne
    have hlt : v⁻¹ i.succ < v⁻¹ i.castSucc := lt_of_le_of_ne (not_lt.1 hc) hne.symm
    have := length_down i v hlt
    omega
  · exact length_up i v

lemma s_inj (i j : Fin n) (h : s i = s j) : i = j := by
  have h1 := congrArg (fun f => f i.castSucc) h
  simp only [s_castSucc] at h1
  unfold s at h1
  rw [Equiv.swap_apply_def] at h1
  split_ifs at h1 <;>
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at * <;> omega

end OMA.P_mo_281405

open OMA.P_mo_281405 in
theorem OMA.solution : type_of% @OMA.S_mo_281405.main := by
  intro n v
  constructor
  · rintro ⟨w, hw⟩
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have e1 := hw a ((up_iff a v).2 ha)
    have e2 := hw b ((up_iff b v).2 hb)
    exact s_inj a b (mul_right_cancel (e1.symm.trans e2))
  · intro hcard
    by_cases hne : (Finset.univ.filter (fun i : Fin n => v⁻¹ i.castSucc < v⁻¹ i.succ)).Nonempty
    · obtain ⟨i0, hi0⟩ := hne
      refine ⟨s i0 * v, fun i hi => ?_⟩
      have hi' : i ∈ Finset.univ.filter (fun i : Fin n => v⁻¹ i.castSucc < v⁻¹ i.succ) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (up_iff i v).1 hi
      rw [Finset.card_le_one.1 hcard i0 hi0 i hi']
    · refine ⟨v, fun i hi => ?_⟩
      exfalso
      apply hne
      refine ⟨i, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (up_iff i v).1 hi
