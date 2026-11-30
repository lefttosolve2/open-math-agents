import OMAStatements.S_wp_square_packing_in_a_square
import Mathlib

theorem OMA.solution : type_of% @OMA.S_wp_square_packing_in_a_square.main := by
  intro a
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨hb, hsep⟩ := hp
    by_contra ha
    rw [not_le] at ha
    have hx : ∀ i, (p i).1 < 3 := fun i => by linarith [(hb i).2.1]
    have hy : ∀ i, (p i).2 < 3 := fun i => by linarith [(hb i).2.2.2]
    let f : Fin 12 → Fin 3 × Fin 3 := fun i =>
      (⟨⌊(p i).1⌋₊, (Nat.floor_lt (hb i).1).2 (by exact_mod_cast hx i)⟩,
       ⟨⌊(p i).2⌋₊, (Nat.floor_lt (hb i).2.2.1).2 (by exact_mod_cast hy i)⟩)
    obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at hf
    obtain ⟨h1, h2⟩ := hf
    have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → ⌊u⌋₊ = ⌊v⌋₊ → |u - v| < 1 := by
      intro u v hu hv h
      have a1 := Nat.floor_le hu
      have a2 := Nat.lt_floor_add_one u
      have b1 := Nat.floor_le hv
      have b2 := Nat.lt_floor_add_one v
      rw [h] at a1 a2
      rw [abs_sub_lt_iff]
      constructor <;> linarith
    rcases hsep i j hij with h | h
    · linarith [key _ _ (hb i).1 (hb j).1 h1]
    · linarith [key _ _ (hb i).2.2.1 (hb j).2.2.1 h2]
  · intro ha
    refine ⟨fun i => ((((i : ℕ) % 4 : ℕ) : ℝ), (((i : ℕ) / 4 : ℕ) : ℝ)), ?_, ?_⟩
    · intro i
      have hi := i.isLt
      have e1 : ((((i : ℕ) % 4 : ℕ) : ℝ)) + 1 ≤ 4 := by
        exact_mod_cast (show (i : ℕ) % 4 + 1 ≤ 4 by omega)
      have e2 : ((((i : ℕ) / 4 : ℕ) : ℝ)) + 1 ≤ 4 := by
        exact_mod_cast (show (i : ℕ) / 4 + 1 ≤ 4 by omega)
      refine ⟨by positivity, by linarith, by positivity, by linarith⟩
    · intro i j hij
      have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      have key : ∀ m n : ℕ, m ≠ n → 1 ≤ |(m : ℝ) - n| := by
        intro m n h
        rcases Nat.lt_or_gt_of_ne h with h | h
        · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
          rw [abs_of_nonneg (by linarith)]
          linarith
      by_cases h : (i : ℕ) % 4 = (j : ℕ) % 4
      · right
        exact key _ _ (by omega)
      · left
        exact key _ _ h
