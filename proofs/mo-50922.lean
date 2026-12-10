import OMAStatements.S_mo_50922
import Mathlib

open OMA.S_mo_50922 in
theorem memroots50922 (v x : ℚ) : x ∈ roots v ↔ x^2 = v := by
  unfold roots
  split_ifs with h
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl|rfl)
      · exact h
      · rw [neg_sq]; exact h
    · intro hx
      have hs : Rat.sqrt v = |x| := by rw [← hx, sq, Rat.sqrt_eq]
      rw [hs]
      rcases abs_choice x with h1 | h1
      · left; exact h1.symm
      · right; linarith
  · simp only [Finset.notMem_empty, false_iff]
    intro hx
    apply h
    have hs : Rat.sqrt (x^2) = |x| := by rw [sq, Rat.sqrt_eq]
    rw [← hx, hs, sq_abs]

open OMA.S_mo_50922 in
theorem memlifts50922 (b C D x y : ℚ) :
    (x,y) ∈ lifts b C D ↔ x^2 = b^2+D-b^2*C ∧ y^2 = b^2-D-b^2*C := by
  unfold lifts
  change (x,y) ∈ (roots (b^2+D-b^2*C)) ×ˢ (roots (b^2-D-b^2*C)) ↔ _
  rw [Finset.mem_product, memroots50922, memroots50922]

open OMA.S_mo_50922 in
theorem conicSurf50922 (b C D x y : ℚ) (hc : onConic b C D) (hx : x^2 = b^2+D-b^2*C)
    (hy : y^2 = b^2-D-b^2*C) : onSurface b x y := by
  unfold onConic at hc
  unfold onSurface
  linear_combination (y^2 - b^2)*hx + (b^2+D-b^2*C - b^2)*hy - hc

open OMA.S_mo_50922 in
theorem lineConic50922 (b t : ℚ) (hb : b ≠ 0) (ht : t ≠ 0) :
    onConic b (lineParam b t).1 (lineParam b t).2 := by
  unfold onConic lineParam
  simp only
  field_simp
  ring

open OMA.S_mo_50922 in
theorem OMA.solution : type_of% @OMA.S_mo_50922.main := by
  unfold classification
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y h
    unfold onSurface at h
    nlinarith [sq_nonneg (x*y)]
  · intro b x y hb
    unfold onSurface
    rw [hb, mul_one]
    constructor
    · intro h
      have : (x^2-1)*(y^2-1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h1 | h1
      · left; linarith
      · right; linarith
    · rintro (h|h) <;> rw [h] <;> ring
  · intro b C D hb hc x y
    rw [memlifts50922]
    constructor
    · rintro ⟨hx, hy⟩
      refine ⟨conicSurf50922 b C D x y hc hx hy, ?_⟩
      unfold projection
      rw [hx, hy]
      ext
      · simp only
        field_simp
        ring
      · simp only
        ring
    · rintro ⟨_, hp⟩
      unfold projection at hp
      rw [Prod.mk.injEq] at hp
      obtain ⟨h1, h2⟩ := hp
      have hb2 : (2*b^2) ≠ 0 := by positivity
      rw [div_eq_iff hb2] at h1
      constructor
      · linear_combination (-1/2:ℚ)*h1 + h2
      · linear_combination (-1/2:ℚ)*h1 - h2
  · intro b x y hb hb4
    constructor
    · intro hs
      have ht : x^2 - b^2 ≠ 0 := by
        intro h0
        apply hb4
        unfold onSurface at hs
        have : x^2 = b^2 := by linarith
        rw [this] at hs
        linear_combination -hs
      refine ⟨x^2 - b^2, ht, ?_⟩
      have key : (1 - b^4)/(x^2-b^2) = b^2 - y^2 := by
        rw [div_eq_iff ht]
        unfold onSurface at hs
        first | linear_combination hs | linear_combination -hs | linear_combination (2:ℚ)*hs
      rw [memlifts50922]
      unfold lineParam
      simp only
      rw [key]
      unfold onSurface at hs
      constructor
      · field_simp
        first | ring1 | linear_combination (2:ℚ)*hs | linear_combination (-2:ℚ)*hs
      · field_simp
        first | ring1 | linear_combination (2:ℚ)*hs | linear_combination (-2:ℚ)*hs
    · rintro ⟨t, ht, hm⟩
      rw [memlifts50922] at hm
      exact conicSurf50922 b _ _ x y (lineConic50922 b t hb ht) hm.1 hm.2
