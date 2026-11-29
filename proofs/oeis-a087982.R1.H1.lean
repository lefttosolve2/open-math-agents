import OMAReductions.R_oeis_a087982_R1
import Mathlib

/-!
The Kraüter matrix itself is the witness: its entries are `±1` by definition, and its determinant
is nonzero because its kernel is trivial. Indeed row `i` of `K v` is `s - 2 v i` for `i < n - 1`
and `s` for the last row, where `s` is the sum of the entries of `v`; so `K v = 0` forces `s = 0`,
then `v i = 0` for `i < n - 1`, and finally the last entry equals `s = 0`.
-/

open OMA.S_oeis_a087982

private theorem row (n : ℕ) (v : Fin n → ℤ) (i : Fin n) :
    (kraeuterMatrix n).mulVec v i = (∑ j, v j) - (if i.val + 1 < n then 2 * v i else 0) := by
  simp only [Matrix.mulVec, dotProduct, kraeuterMatrix, Matrix.of_apply]
  have h : ∀ j : Fin n, (if i = j ∧ i.val + 1 < n then (-1 : ℤ) else 1) * v j =
      v j - (if i = j then (if i.val + 1 < n then 2 * v j else 0) else 0) := by
    intro j
    by_cases hij : i = j
    · subst hij
      by_cases hl : i.val + 1 < n
      · rw [if_pos ⟨rfl, hl⟩, if_pos rfl, if_pos hl]; ring
      · rw [if_neg (fun h => hl h.2), if_pos rfl, if_neg hl]; ring
    · rw [if_neg (fun h => hij h.1), if_neg hij]; ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem det_ne (n : ℕ) (hn : 1 ≤ n) : (kraeuterMatrix n).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hv
  have hrow : ∀ i : Fin n, (∑ j, v j) - (if i.val + 1 < n then 2 * v i else 0) = 0 := by
    intro i
    rw [← row n v i, hmul]; rfl
  have hs : ∑ j, v j = 0 := by
    have := hrow ⟨n - 1, by omega⟩
    simpa [show ¬ (n - 1 + 1 < n) by omega] using this
  have hi : ∀ i : Fin n, i.val + 1 < n → v i = 0 := by
    intro i hl
    have := hrow i
    rw [hs, if_pos hl] at this
    omega
  have hlast : v ⟨n - 1, by omega⟩ = 0 := by
    rw [← hs]
    symm
    apply Finset.sum_eq_single_of_mem _ (Finset.mem_univ _)
    intro j _ hj
    apply hi
    have : j.val ≠ n - 1 := fun h => hj (Fin.ext h)
    omega
  funext i
  by_cases hl : i.val + 1 < n
  · exact hi i hl
  · have : i = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [this]; exact hlast

theorem OMA.solution : OMA.R_oeis_a087982_R1.H1 := by
  intro n hn
  refine ⟨kraeuterMatrix n, ?_, det_ne n (by omega), rfl⟩
  intro i j
  simp only [kraeuterMatrix, Matrix.of_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl
