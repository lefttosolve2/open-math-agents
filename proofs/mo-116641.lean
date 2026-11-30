import OMAStatements.S_mo_116641
import Mathlib

/-!
# MO 116641: the formal statement fails for the `1 × 2` rectangle

The only tilings of the `1 × 2` rectangle use two unit squares, so `T = {(0,0,1), (0,1,1)}` is a
minimal tiling. A subset `S ⊆ T` with at least two squares is `T` itself, and the only rectangle `T`
tiles is `[0,1) × [0,2)` (every cell of the rectangle must be covered, and every cell of a square
must lie in the rectangle). So no `S` tiles a rectangle of dimensions other than `(1, 2)`.
-/

open OMA.S_mo_116641 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_116641.main) := by
  intro h
  set T : Finset (ℕ × ℕ × ℕ) := {(0, 0, 1), (0, 1, 1)} with hT
  have hTc : T.card = 2 := by rw [hT]; rfl
  have hTiles : Tiles T 0 0 1 2 := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      simp only [hT, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> norm_num
    · intro t ht c hc
      simp only [hT, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> simp only [InSq] at hc <;> omega
    · rintro ⟨x, y⟩ - hx - hy
      have hx' : x < 1 := hx
      have hy' : y < 2 := hy
      have hx0 : x = 0 := by omega
      subst hx0
      rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl
      · refine ⟨(0, 0, 1), ⟨by simp [hT], by simp [InSq]⟩, ?_⟩
        rintro t ⟨ht, hin⟩
        simp only [hT, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · rfl
        · simp [InSq] at hin
      · refine ⟨(0, 1, 1), ⟨by simp [hT], by simp [InSq]⟩, ?_⟩
        rintro t ⟨ht, hin⟩
        simp only [hT, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · simp [InSq] at hin
        · rfl
  have hmin : ∀ T' : Finset (ℕ × ℕ × ℕ), Tiles T' 0 0 1 2 → T.card ≤ T'.card := by
    rintro T' ⟨-, h2, h3⟩
    obtain ⟨t0, ⟨ht0, hin0⟩, -⟩ := h3 (0, 0) le_rfl (by norm_num) le_rfl (by norm_num)
    obtain ⟨t1, ⟨ht1, hin1⟩, -⟩ := h3 (0, 1) le_rfl (by norm_num) (by norm_num) (by norm_num)
    have hne : t0 ≠ t1 := by
      rintro rfl
      rcases t0 with ⟨x, y, s⟩
      simp only [InSq] at hin0 hin1
      have h' := (h2 (x, y, s) ht0 (1, y) (by simp only [InSq]; omega)).2.1
      exact absurd h' (by norm_num)
    have := Finset.one_lt_card.mpr ⟨t0, ht0, t1, ht1, hne⟩
    omega
  obtain ⟨S, hST, hS2, a, b, p, q, hS, hpq⟩ :=
    h 1 2 T le_rfl (by norm_num) (by norm_num) hTiles hmin
  have hSeq : S = T := Finset.eq_of_subset_of_card_le hST (by omega)
  subst hSeq
  obtain ⟨-, h2, h3⟩ := hS
  have e1 := h2 (0, 0, 1) (by simp [hT]) (0, 0) (by simp [InSq])
  have e2 := h2 (0, 1, 1) (by simp [hT]) (0, 1) (by simp [InSq])
  simp only at e1 e2
  have hp : p ≤ 1 := by
    by_contra hp
    obtain ⟨t, ⟨ht, hin⟩, -⟩ :=
      h3 (1, b) (show a ≤ 1 by omega) (show 1 < a + p by omega) (show b ≤ b from le_rfl)
        (show b < b + q by omega)
    simp only [hT, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> simp [InSq] at hin
  have hq : q ≤ 2 := by
    by_contra hq
    obtain ⟨t, ⟨ht, hin⟩, -⟩ :=
      h3 (a, 2) (show a ≤ a from le_rfl) (show a < a + p by omega) (show b ≤ 2 by omega)
        (show 2 < b + q by omega)
    simp only [hT, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> simp [InSq] at hin
  apply hpq
  rw [Prod.mk.injEq]
  constructor <;> omega
