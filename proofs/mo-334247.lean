import OMAStatements.S_mo_334247
import Mathlib

open MvPolynomial OMA.S_mo_334247

theorem OMA.solution : type_of% @OMA.S_mo_334247.main := by
  classical
  intro k _ _
  let x : MvPolynomial (Fin 2) k := X 0
  let y : MvPolynomial (Fin 2) k := X 1
  have hx : x ≠ 0 := X_ne_zero _
  have hy : y ≠ 0 := X_ne_zero _
  have sx (s : Fin 2 →₀ ℕ) (h : s ∈ x.support) : wdeg s = 1 := by
    change s ∈ (X 0 : MvPolynomial (Fin 2) k).support at h
    rw [support_X, Finset.mem_singleton] at h
    subst s
    norm_num [wdeg, Finsupp.single_apply]
  have sy (s : Fin 2 →₀ ℕ) (h : s ∈ y.support) : wdeg s = -1 := by
    change s ∈ (X 1 : MvPolynomial (Fin 2) k).support at h
    rw [support_X, Finset.mem_singleton] at h
    subst s
    norm_num [wdeg, Finsupp.single_apply]
  have mx : IsMonomial x := ⟨Finsupp.single 0 1, 1, one_ne_zero, rfl⟩
  have my : IsMonomial y := ⟨Finsupp.single 1 1, 1, one_ne_zero, rfl⟩
  have mnx : IsMonomial (-x) := by
    refine ⟨Finsupp.single 0 1, -1, neg_ne_zero.mpr one_ne_zero, ?_⟩
    rw [map_neg]
    rfl
  have leadx : IsLead x x 1 := ⟨hx, sx, by simp⟩
  have leady : IsLead y y (-1) := ⟨hy, sy, by simp⟩
  have leadneg : IsLead (y-x) (-x) 1 := by
    refine ⟨neg_ne_zero.mpr hx, ?_, ?_⟩
    · simpa only [support_neg] using sx
    · intro s hs
      have e : y-x-(-x) = y := by ring
      rw [e] at hs
      rw [sy s hs]
      norm_num
  have leadadd : IsLead (x+1) x 1 := by
    refine ⟨hx, sx, ?_⟩
    intro s hs
    have e : x + 1 - x = 1 := by ring
    rw [e, ← C_1, support_C, if_neg one_ne_zero, Finset.mem_singleton] at hs
    subst s
    simp [wdeg]
  have e₀ : (0 : Fin 2) ≠ 1 := by decide
  have e₁ : (1 : Fin 2) ≠ 0 := by decide
  constructor
  · refine ⟨x, y-x, x, -x, 1, 1, ⟨1, one_ne_zero, ?_⟩, ?_,
      leadx, leadneg, mx, mnx, add_neg_cancel x⟩
    · simp [x, y, map_sub, pderiv_X_of_ne e₀, pderiv_X_of_ne e₁]
    · intro h
      have he : y-x=y := congrArg Prod.snd h
      exact hx (by linear_combination -he)
  · refine ⟨x+1, y, x, y, 1, -1, ⟨1, one_ne_zero, ?_⟩, ?_,
      leadadd, leady, mx, my, by norm_num⟩
    · simp [x, y, map_add, pderiv_X_of_ne e₀, pderiv_X_of_ne e₁]
    · intro h
      have he : x+1=x := congrArg Prod.fst h
      exact (one_ne_zero : (1 : MvPolynomial (Fin 2) k) ≠ 0) (by linear_combination he)
