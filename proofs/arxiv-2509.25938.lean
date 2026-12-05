import OMAStatements.S_arxiv_2509_25938
import Mathlib

/-!
Suppose some exponent of X lies outside C. Let a₀ be the largest such exponent (lex order) and b₀ the
largest exponent of P. In the coefficient of a₀ + b₀ only the term a = a₀ survives: any other term with
P (a₀ + b₀ - a) ≠ 0 forces a ∉ C and a₀ ≤ a, so a = a₀. Hence that coefficient is nonzero, so
a₀ + b₀ ∈ C and a₀ ∈ C, a contradiction.
-/

open Classical in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_25938.main := by
  intro n R _ _ Q₂ _ u C X P hP hPC hk a ha
  by_contra haC
  set S := X.support.filter (fun x => x ∉ C)
  have hSne : S.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, haC⟩⟩
  have hPne : P.support.Nonempty := Finsupp.support_nonempty_iff.mpr hP
  set a₀ := S.max' hSne
  set b₀ := P.support.max' hPne
  have ha₀S : a₀ ∈ S := S.max'_mem hSne
  have hb₀P : b₀ ∈ P.support := P.support.max'_mem hPne
  have ha₀X : a₀ ∈ X.support := (Finset.mem_filter.mp ha₀S).1
  have ha₀C : a₀ ∉ C := (Finset.mem_filter.mp ha₀S).2
  have hb₀C : b₀ ∈ C := hPC b₀ hb₀P
  have hne : OMA.S_arxiv_2509_25938.productCoeff Q₂ u X P (a₀ + b₀) ≠ 0 := by
    unfold OMA.S_arxiv_2509_25938.productCoeff
    rw [Finset.sum_eq_single a₀]
    · rw [add_sub_cancel_left]
      exact mul_ne_zero (mul_ne_zero (Finsupp.mem_support_iff.mp ha₀X)
        (Finsupp.mem_support_iff.mp hb₀P)) (Units.ne_zero _)
    · intro x hx hxa
      by_contra hPx
      have hP0 : P (a₀ + b₀ - x) ≠ 0 := fun h => hPx (by rw [h, mul_zero, zero_mul])
      have hmem : a₀ + b₀ - x ∈ P.support := Finsupp.mem_support_iff.mpr hP0
      have hle : a₀ + b₀ - x ≤ b₀ := P.support.le_max' _ hmem
      have hxC : x ∉ C := by
        intro hx'
        apply ha₀C
        have h3 : a₀ + b₀ - x ∈ C := hPC _ hmem
        have e : a₀ = (a₀ + b₀ - x) - b₀ + x := by abel
        rw [e]
        exact C.add_mem (C.sub_mem h3 hb₀C) hx'
      have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hx, hxC⟩
      have hxle : x ≤ a₀ := S.le_max' x hxS
      have h4 : a₀ + b₀ ≤ b₀ + x := sub_le_iff_le_add.mp hle
      rw [add_comm b₀ x] at h4
      exact hxa (le_antisymm hxle (le_of_add_le_add_right h4))
    · intro h
      exact absurd ha₀X h
  have hkC := hk _ hne
  apply ha₀C
  have e : a₀ = a₀ + b₀ - b₀ := by abel
  rw [e]
  exact C.sub_mem hkC hb₀C
