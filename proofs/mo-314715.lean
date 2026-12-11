import OMAStatements.S_mo_314715
import Mathlib

/-!
The first two claims are matrix algebra with the two-sided inverse of C.
For the third, (w ∘ e) ᵥ* C' = (w ᵥ* C) ᵥ* A, and w ᵥ* C ranges over all vectors
since C is invertible. So the condition says that v ᵥ* A is positive for every
positive v. If A is nonnegative this holds because no column of A vanishes (a zero
column of A would give a zero column of C', against Cinv' * C' = 1). Conversely a
negative entry A i j is detected by a positive v with a large i-th coordinate.
-/

open OMA.S_mo_314715 in
open scoped Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_314715.main := by
  intro I J _ _ _ _ e C Cinv C' Cinv' h1 h2 h3 A
  have hAdef : A = Cinv * (inclusion e * C') := rfl
  clear_value A
  have hp1 : C * A = inclusion e * C' := by
    rw [hAdef, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hCA : realEntries C * realEntries A = realEntries (inclusion e) * realEntries C' := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hp1]
  have hinv : realEntries Cinv * realEntries C = 1 := by
    rw [← Matrix.map_mul, h2, Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _)]
  have hinc : ∀ w : I → ℝ, w ᵥ* realEntries (inclusion e) = w ∘ e := by
    intro w
    funext j
    simp [Matrix.vecMul, dotProduct, inclusion]
  have hkey : ∀ w : I → ℝ,
      (w ∘ e) ᵥ* realEntries C' = (w ᵥ* realEntries C) ᵥ* realEntries A := by
    intro w
    rw [← hinc w, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hCA]
  refine ⟨hp1, ?_, ?_, ?_⟩
  · intro B hB
    rw [hAdef, ← hB, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  · intro H i j
    by_contra hneg
    rw [not_le] at hneg
    have hV : ∀ v : I → ℝ, (∀ l, 0 < v l) → 0 < ∑ l, v l * ((A l j : ℤ) : ℝ) := by
      intro v hv
      have hw : (v ᵥ* realEntries Cinv) ᵥ* realEntries C = v := by
        rw [Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one]
      have hmem : (v ᵥ* realEntries Cinv) ∈ chamber C := by
        show ∀ l, 0 < ((v ᵥ* realEntries Cinv) ᵥ* realEntries C) l
        rw [hw]
        exact hv
      have h7 : ∀ j, 0 < (((v ᵥ* realEntries Cinv) ∘ e) ᵥ* realEntries C') j := H _ hmem
      have h8 := h7 j
      rw [hkey, hw] at h8
      exact h8
    obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ l, |((A l j : ℤ) : ℝ)| := ⟨_, rfl⟩
    have hS0 : 0 ≤ S := by
      rw [hS]
      exact Finset.sum_nonneg (fun l _ => abs_nonneg _)
    have hle : ∑ l, ((A l j : ℤ) : ℝ) ≤ S := by
      rw [hS]
      exact Finset.sum_le_sum (fun l _ => le_abs_self _)
    have ha : ((A i j : ℤ) : ℝ) ≤ -1 := by
      have h : A i j ≤ -1 := by omega
      exact_mod_cast h
    have hv : ∀ l, 0 < 1 + S * (if l = i then (1 : ℝ) else 0) := by
      intro l
      split_ifs <;> linarith
    have hpos : 0 < ∑ l, (1 + S * (if l = i then (1 : ℝ) else 0)) * ((A l j : ℤ) : ℝ) :=
      hV (fun l => 1 + S * (if l = i then (1 : ℝ) else 0)) hv
    have hsum : ∑ l, (1 + S * (if l = i then (1 : ℝ) else 0)) * ((A l j : ℤ) : ℝ) =
        ∑ l, ((A l j : ℤ) : ℝ) + S * ((A i j : ℤ) : ℝ) := by
      calc ∑ l, (1 + S * (if l = i then (1 : ℝ) else 0)) * ((A l j : ℤ) : ℝ)
          = ∑ l, (((A l j : ℤ) : ℝ) + S * (if l = i then ((A l j : ℤ) : ℝ) else 0)) :=
            Finset.sum_congr rfl (fun l _ => by split_ifs <;> ring)
        _ = ∑ l, ((A l j : ℤ) : ℝ) + S * ∑ l, (if l = i then ((A l j : ℤ) : ℝ) else 0) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ = ∑ l, ((A l j : ℤ) : ℝ) + S * ((A i j : ℤ) : ℝ) := by
            rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
    rw [hsum] at hpos
    nlinarith [mul_le_mul_of_nonneg_left ha hS0]
  · intro hA w hw
    have hw' : ∀ l, 0 < (w ᵥ* realEntries C) l := hw
    have hcol : ∀ j, ∃ i, 0 < A i j := by
      intro j
      by_contra hne
      have hz : ∀ i, A i j = 0 := fun i =>
        le_antisymm (not_lt.1 (fun h => hne ⟨i, h⟩)) (hA i j)
      have hC' : ∀ k, C' k j = 0 := by
        intro k
        have h5 : (inclusion e * C') (e k) j = C' k j := by
          simp [Matrix.mul_apply, inclusion]
        rw [← h5, ← hp1, Matrix.mul_apply]
        exact Finset.sum_eq_zero (fun l _ => by rw [hz l, mul_zero])
      have h6 : (Cinv' * C') j j = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero (fun k _ => by rw [hC' k, mul_zero])
      rw [h3, Matrix.one_apply_eq] at h6
      exact one_ne_zero h6
    show ∀ j, 0 < ((w ∘ e) ᵥ* realEntries C') j
    intro j
    rw [hkey]
    show 0 < ∑ l, (w ᵥ* realEntries C) l * ((A l j : ℤ) : ℝ)
    obtain ⟨i, hi⟩ := hcol j
    exact Finset.sum_pos' (fun l _ => mul_nonneg (hw' l).le (by exact_mod_cast hA l j))
      ⟨i, Finset.mem_univ i, mul_pos (hw' i) (by exact_mod_cast hi)⟩
