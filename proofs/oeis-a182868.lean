import OMAStatements.S_oeis_a182868
import Mathlib

open OMA.S_oeis_a182868

theorem OMA.a182868_cs (j : ℕ) : corner (j + 1) = ((corner j).1 + legLength j,
    ((corner j).2.1 + legLength j * (dir j).1, (corner j).2.2 + legLength j * (dir j).2)) := by
  rw [corner]

theorem OMA.a182868_leg (q i : ℕ) (hi : i < 4) : legLength (4 * q + i) = 2 * q + i / 2 + 1 := by
  unfold legLength
  omega

theorem OMA.a182868_dir (q i : ℕ) (hi : i < 4) :
    dir (4 * q + i) = (![(1, 0), (0, -1), (-1, 0), (0, 1)] : Fin 4 → ℤ × ℤ) ⟨i, hi⟩ := by
  unfold dir
  have h : (4 * q + i) % 4 = i := by omega
  rw [h]
  interval_cases i <;> rfl

theorem OMA.a182868_leg4 (q : ℕ) : legLength (4 * q) = 2 * q + 1 := by
  unfold legLength
  omega

theorem OMA.a182868_dir4 (q : ℕ) : dir (4 * q) = (1, 0) := by
  unfold dir
  rw [if_pos (by omega)]

theorem OMA.a182868_corner (q : ℕ) :
    corner (4 * q) = (4 * q ^ 2 + 2 * q, (-(q : ℤ), (q : ℤ))) ∧
    corner (4 * q + 1) = (4 * q ^ 2 + 4 * q + 1, ((q : ℤ) + 1, (q : ℤ))) ∧
    corner (4 * q + 2) = (4 * q ^ 2 + 6 * q + 2, ((q : ℤ) + 1, -((q : ℤ) + 1))) ∧
    corner (4 * q + 3) = (4 * q ^ 2 + 8 * q + 4, (-((q : ℤ) + 1), -((q : ℤ) + 1))) := by
  induction q with
  | zero =>
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> decide
  | succ q ih =>
    obtain ⟨-, -, -, h3⟩ := ih
    have c0 : corner (4 * (q + 1)) = (4 * (q + 1) ^ 2 + 2 * (q + 1), (-((q + 1 : ℕ) : ℤ), ((q + 1 : ℕ) : ℤ))) := by
      rw [show 4 * (q + 1) = (4 * q + 3) + 1 from by ring, OMA.a182868_cs, h3,
        show 4 * q + 3 = 4 * q + 3 from rfl, OMA.a182868_leg q 3 (by norm_num),
        OMA.a182868_dir q 3 (by norm_num)]
      simp only [Matrix.cons_val, Prod.mk.injEq]
      refine ⟨by ring, ?_, ?_⟩ <;> push_cast <;> ring
    have c1 : corner (4 * (q + 1) + 1) = (4 * (q + 1) ^ 2 + 4 * (q + 1) + 1,
        (((q + 1 : ℕ) : ℤ) + 1, ((q + 1 : ℕ) : ℤ))) := by
      rw [OMA.a182868_cs, c0, OMA.a182868_leg4, OMA.a182868_dir4]
      simp only [Prod.mk.injEq]
      refine ⟨by ring, ?_, ?_⟩ <;> push_cast <;> ring
    have c2 : corner (4 * (q + 1) + 2) = (4 * (q + 1) ^ 2 + 6 * (q + 1) + 2,
        (((q + 1 : ℕ) : ℤ) + 1, -(((q + 1 : ℕ) : ℤ) + 1))) := by
      rw [OMA.a182868_cs, c1, OMA.a182868_leg (q + 1) 1 (by norm_num),
        OMA.a182868_dir (q + 1) 1 (by norm_num)]
      simp only [Matrix.cons_val, Prod.mk.injEq]
      refine ⟨by ring, ?_, ?_⟩ <;> push_cast <;> ring
    have c3 : corner (4 * (q + 1) + 3) = (4 * (q + 1) ^ 2 + 8 * (q + 1) + 4,
        (-(((q + 1 : ℕ) : ℤ) + 1), -(((q + 1 : ℕ) : ℤ) + 1))) := by
      rw [OMA.a182868_cs, c2, OMA.a182868_leg (q + 1) 2 (by norm_num),
        OMA.a182868_dir (q + 1) 2 (by norm_num)]
      simp only [Matrix.cons_val, Prod.mk.injEq]
      refine ⟨by ring, ?_, ?_⟩ <;> push_cast <;> ring
    exact ⟨c0, c1, c2, c3⟩


theorem OMA.a182868_leg1 (q : ℕ) : legLength (4 * q + 1) = 2 * q + 1 := by unfold legLength; omega
theorem OMA.a182868_leg2 (q : ℕ) : legLength (4 * q + 2) = 2 * q + 2 := by unfold legLength; omega
theorem OMA.a182868_leg3 (q : ℕ) : legLength (4 * q + 3) = 2 * q + 2 := by unfold legLength; omega
theorem OMA.a182868_dir1 (q : ℕ) : dir (4 * q + 1) = (0, -1) := by
  unfold dir; rw [show (4 * q + 1) % 4 = 1 from by omega]; rfl
theorem OMA.a182868_dir2 (q : ℕ) : dir (4 * q + 2) = (-1, 0) := by
  unfold dir; rw [show (4 * q + 2) % 4 = 2 from by omega]; rfl
theorem OMA.a182868_dir3 (q : ℕ) : dir (4 * q + 3) = (0, 1) := by
  unfold dir; rw [show (4 * q + 3) % 4 = 3 from by omega]; rfl

theorem OMA.a182868_r00 (r : ℕ) : row 0 (4 * r + 0) = (4 * (r : ℤ) ^ 2 + 1 * (r : ℤ) + 0) := by
  have ht : (4 * r + 0) * (4 * r + 0 + 1) = 4 * (4 * r ^ 2 + 1 * r + 0) + 0 := by ring
  have hg : Nat.gcd ((4 * r + 0) * (4 * r + 0 + 1)) 4 = 4 := by
    rw [ht, Nat.gcd_comm, Nat.gcd_rec, Nat.mul_add_mod]
    all_goals decide
  show (((((4 * r + 0) * (4 * r + 0 + 1) : ℕ) : ℤ) - 0) / ((Nat.gcd ((4 * r + 0) * (4 * r + 0 + 1)) 4 : ℕ) : ℤ)) = _
  rw [hg]
  push_cast
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  ring

theorem OMA.a182868_A00 (r : ℕ) : At (center 0 0) (stride 0 0) (row 0 (4 * r + 0)) (site 0 0 r) := by
  cases r with
  | zero => exact ⟨0, 0, by decide, by decide, by decide⟩
  | succ s =>
    rw [OMA.a182868_r00]
    show At (0) (1) _ (-(((s : ℤ) + 1) + 0), 0)
    refine ⟨4 * s + 3, s + 1, ?_, ?_, ?_⟩
    · rw [OMA.a182868_leg3]; omega
    · rw [(OMA.a182868_corner s).2.2.2]
      push_cast; ring
    · rw [(OMA.a182868_corner s).2.2.2, OMA.a182868_dir3]
      simp only [Prod.mk.injEq]
      push_cast
      constructor <;> ring

theorem OMA.a182868_B00 (r : ℕ) : At (-1) (stride 0 0) (row 0 (4 * r + 0)) (fixedSite 0 0 r) := by
  cases r with
  | zero => exact ⟨0, 1, by decide, by decide, by decide⟩
  | succ s =>
    rw [OMA.a182868_r00]
    show At (-1) (1) _ (-(((s : ℤ) + 1)), 1)
    refine ⟨4 * s + 3, s + 1 + 1, ?_, ?_, ?_⟩
    · rw [OMA.a182868_leg3]; omega
    · rw [(OMA.a182868_corner s).2.2.2]
      push_cast; ring
    · rw [(OMA.a182868_corner s).2.2.2, OMA.a182868_dir3]
      simp only [Prod.mk.injEq]
      push_cast
      constructor <;> ring

theorem OMA.a182868_r01 (r : ℕ) : row 0 (4 * r + 1) = (8 * (r : ℤ) ^ 2 + 6 * (r : ℤ) + 1) := by
  have ht : (4 * r + 1) * (4 * r + 1 + 1) = 4 * (4 * r ^ 2 + 3 * r + 0) + 2 := by ring
  have hg : Nat.gcd ((4 * r + 1) * (4 * r + 1 + 1)) 4 = 2 := by
    rw [ht, Nat.gcd_comm, Nat.gcd_rec, Nat.mul_add_mod]
    all_goals decide
  show (((((4 * r + 1) * (4 * r + 1 + 1) : ℕ) : ℤ) - 0) / ((Nat.gcd ((4 * r + 1) * (4 * r + 1 + 1)) 4 : ℕ) : ℤ)) = _
  rw [hg]
  push_cast
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  ring

theorem OMA.a182868_A01 (r : ℕ) : At (center 0 1) (stride 0 1) (row 0 (4 * r + 1)) (site 0 1 r) := by
  rw [OMA.a182868_r01]
  show At (1) (2) _ (0, ((r : ℤ) + 0))
  refine ⟨4 * (r), r, ?_, ?_, ?_⟩
  · rw [OMA.a182868_leg4]; omega
  · rw [(OMA.a182868_corner (r)).1]
    push_cast; ring
  · rw [(OMA.a182868_corner (r)).1, OMA.a182868_dir4]
    simp only [Prod.mk.injEq]
    push_cast
    constructor <;> ring

theorem OMA.a182868_B01 (r : ℕ) : At (-1) (stride 0 1) (row 0 (4 * r + 1)) (fixedSite 0 1 r) := by
  rw [OMA.a182868_r01]
  show At (-1) (2) _ (1, ((r : ℤ)))
  refine ⟨4 * (r), r + 1, ?_, ?_, ?_⟩
  · rw [OMA.a182868_leg4]; omega
  · rw [(OMA.a182868_corner (r)).1]
    push_cast; ring
  · rw [(OMA.a182868_corner (r)).1, OMA.a182868_dir4]
    simp only [Prod.mk.injEq]
    push_cast
    constructor <;> ring

theorem OMA.a182868_r02 (r : ℕ) : row 0 (4 * r + 2) = (8 * (r : ℤ) ^ 2 + 10 * (r : ℤ) + 3) := by
  have ht : (4 * r + 2) * (4 * r + 2 + 1) = 4 * (4 * r ^ 2 + 5 * r + 1) + 2 := by ring
  have hg : Nat.gcd ((4 * r + 2) * (4 * r + 2 + 1)) 4 = 2 := by
    rw [ht, Nat.gcd_comm, Nat.gcd_rec, Nat.mul_add_mod]
    all_goals decide
  show (((((4 * r + 2) * (4 * r + 2 + 1) : ℕ) : ℤ) - 0) / ((Nat.gcd ((4 * r + 2) * (4 * r + 2 + 1)) 4 : ℕ) : ℤ)) = _
  rw [hg]
  push_cast
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  ring

theorem OMA.a182868_A02 (r : ℕ) : At (center 0 2) (stride 0 2) (row 0 (4 * r + 2)) (site 0 2 r) := by
  rw [OMA.a182868_r02]
  show At (1) (2) _ (((r : ℤ) + 1), 0)
  refine ⟨4 * (r) + 1, r, ?_, ?_, ?_⟩
  · rw [OMA.a182868_leg1]; omega
  · rw [(OMA.a182868_corner (r)).2.1]
    push_cast; ring
  · rw [(OMA.a182868_corner (r)).2.1, OMA.a182868_dir1]
    simp only [Prod.mk.injEq]
    push_cast
    constructor <;> ring

theorem OMA.a182868_B02 (r : ℕ) : At (-1) (stride 0 2) (row 0 (4 * r + 2)) (fixedSite 0 2 r) := by
  rw [OMA.a182868_r02]
  show At (-1) (2) _ (((r : ℤ) + 1), -1)
  refine ⟨4 * (r) + 1, r + 1, ?_, ?_, ?_⟩
  · rw [OMA.a182868_leg1]; omega
  · rw [(OMA.a182868_corner (r)).2.1]
    push_cast; ring
  · rw [(OMA.a182868_corner (r)).2.1, OMA.a182868_dir1]
    simp only [Prod.mk.injEq]
    push_cast
    constructor <;> ring

theorem OMA.a182868_r03 (r : ℕ) : row 0 (4 * r + 3) = (4 * (r : ℤ) ^ 2 + 7 * (r : ℤ) + 3) := by
  have ht : (4 * r + 3) * (4 * r + 3 + 1) = 4 * (4 * r ^ 2 + 7 * r + 3) + 0 := by ring
  have hg : Nat.gcd ((4 * r + 3) * (4 * r + 3 + 1)) 4 = 4 := by
    rw [ht, Nat.gcd_comm, Nat.gcd_rec, Nat.mul_add_mod]
    all_goals decide
  show (((((4 * r + 3) * (4 * r + 3 + 1) : ℕ) : ℤ) - 0) / ((Nat.gcd ((4 * r + 3) * (4 * r + 3 + 1)) 4 : ℕ) : ℤ)) = _
  rw [hg]
  push_cast
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  ring

theorem OMA.a182868_A03 (r : ℕ) : At (center 0 3) (stride 0 3) (row 0 (4 * r + 3)) (site 0 3 r) := by
  rw [OMA.a182868_r03]
  show At (0) (1) _ (0, -((r : ℤ) + 1))
  refine ⟨4 * (r) + 2, r + 1, ?_, ?_, ?_⟩
  · rw [OMA.a182868_leg2]; omega
  · rw [(OMA.a182868_corner (r)).2.2.1]
    push_cast; ring
  · rw [(OMA.a182868_corner (r)).2.2.1, OMA.a182868_dir2]
    simp only [Prod.mk.injEq]
    push_cast
    constructor <;> ring

theorem OMA.a182868_B03 (r : ℕ) : At (-1) (stride 0 3) (row 0 (4 * r + 3)) (fixedSite 0 3 r) := by
  rw [OMA.a182868_r03]
  show At (-1) (1) _ (-1, -((r : ℤ) + 1))
  refine ⟨4 * (r) + 2, r + 2, ?_, ?_, ?_⟩
  · rw [OMA.a182868_leg2]; omega
  · rw [(OMA.a182868_corner (r)).2.2.1]
    push_cast; ring
  · rw [(OMA.a182868_corner (r)).2.2.1, OMA.a182868_dir2]
    simp only [Prod.mk.injEq]
    push_cast
    constructor <;> ring

theorem OMA.a182868_r10 (r : ℕ) : row 1 (4 * r + 0) = (4 * (r : ℤ) ^ 2 + 3 * (r : ℤ) + 0) := by
  have ht : (4 * r + 0) * (4 * r + 0 + 3) = 4 * (4 * r ^ 2 + 3 * r + 0) + 0 := by ring
  have hg : Nat.gcd ((4 * r + 0) * (4 * r + 0 + 3)) 4 = 4 := by
    rw [ht, Nat.gcd_comm, Nat.gcd_rec, Nat.mul_add_mod]
    all_goals decide
  show (((((4 * r + 0) * (4 * r + 0 + 3) : ℕ) : ℤ) - 0) / ((Nat.gcd ((4 * r + 0) * (4 * r + 0 + 3)) 4 : ℕ) : ℤ)) = _
  rw [hg]
  push_cast
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  ring

theorem OMA.a182868_A10 (r : ℕ) : At (center 1 0) (stride 1 0) (row 1 (4 * r + 0)) (site 1 0 r) := by
  rw [OMA.a182868_r10]
  show At (0) (1) _ (0, ((r : ℤ) + 0))
  refine ⟨4 * (r), r, ?_, ?_, ?_⟩
  · rw [OMA.a182868_leg4]; omega
  · rw [(OMA.a182868_corner (r)).1]
    push_cast; ring
  · rw [(OMA.a182868_corner (r)).1, OMA.a182868_dir4]
    simp only [Prod.mk.injEq]
    push_cast
    constructor <;> ring

theorem OMA.a182868_B10 (r : ℕ) : At (-1) (stride 1 0) (row 1 (4 * r + 0)) (fixedSite 1 0 r) := by
  rw [OMA.a182868_r10]
  show At (-1) (1) _ (1, ((r : ℤ)))
  refine ⟨4 * (r), r + 1, ?_, ?_, ?_⟩
  · rw [OMA.a182868_leg4]; omega
  · rw [(OMA.a182868_corner (r)).1]
    push_cast; ring
  · rw [(OMA.a182868_corner (r)).1, OMA.a182868_dir4]
    simp only [Prod.mk.injEq]
    push_cast
    constructor <;> ring

theorem OMA.a182868_r11 (r : ℕ) : row 1 (4 * r + 1) = (4 * (r : ℤ) ^ 2 + 5 * (r : ℤ) + 1) := by
  have ht : (4 * r + 1) * (4 * r + 1 + 3) = 4 * (4 * r ^ 2 + 5 * r + 1) + 0 := by ring
  have hg : Nat.gcd ((4 * r + 1) * (4 * r + 1 + 3)) 4 = 4 := by
    rw [ht, Nat.gcd_comm, Nat.gcd_rec, Nat.mul_add_mod]
    all_goals decide
  show (((((4 * r + 1) * (4 * r + 1 + 3) : ℕ) : ℤ) - 0) / ((Nat.gcd ((4 * r + 1) * (4 * r + 1 + 3)) 4 : ℕ) : ℤ)) = _
  rw [hg]
  push_cast
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  ring

theorem OMA.a182868_A11 (r : ℕ) : At (center 1 1) (stride 1 1) (row 1 (4 * r + 1)) (site 1 1 r) := by
  rw [OMA.a182868_r11]
  show At (0) (1) _ (((r : ℤ) + 1), 0)
  refine ⟨4 * (r) + 1, r, ?_, ?_, ?_⟩
  · rw [OMA.a182868_leg1]; omega
  · rw [(OMA.a182868_corner (r)).2.1]
    push_cast; ring
  · rw [(OMA.a182868_corner (r)).2.1, OMA.a182868_dir1]
    simp only [Prod.mk.injEq]
    push_cast
    constructor <;> ring

theorem OMA.a182868_B11 (r : ℕ) : At (-1) (stride 1 1) (row 1 (4 * r + 1)) (fixedSite 1 1 r) := by
  rw [OMA.a182868_r11]
  show At (-1) (1) _ (((r : ℤ) + 1), -1)
  refine ⟨4 * (r) + 1, r + 1, ?_, ?_, ?_⟩
  · rw [OMA.a182868_leg1]; omega
  · rw [(OMA.a182868_corner (r)).2.1]
    push_cast; ring
  · rw [(OMA.a182868_corner (r)).2.1, OMA.a182868_dir1]
    simp only [Prod.mk.injEq]
    push_cast
    constructor <;> ring

theorem OMA.a182868_r12 (r : ℕ) : row 1 (4 * r + 2) = (8 * (r : ℤ) ^ 2 + 14 * (r : ℤ) + 5) := by
  have ht : (4 * r + 2) * (4 * r + 2 + 3) = 4 * (4 * r ^ 2 + 7 * r + 2) + 2 := by ring
  have hg : Nat.gcd ((4 * r + 2) * (4 * r + 2 + 3)) 4 = 2 := by
    rw [ht, Nat.gcd_comm, Nat.gcd_rec, Nat.mul_add_mod]
    all_goals decide
  show (((((4 * r + 2) * (4 * r + 2 + 3) : ℕ) : ℤ) - 0) / ((Nat.gcd ((4 * r + 2) * (4 * r + 2 + 3)) 4 : ℕ) : ℤ)) = _
  rw [hg]
  push_cast
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  ring

theorem OMA.a182868_A12 (r : ℕ) : At (center 1 2) (stride 1 2) (row 1 (4 * r + 2)) (site 1 2 r) := by
  rw [OMA.a182868_r12]
  show At (-1) (2) _ (0, -((r : ℤ) + 1))
  refine ⟨4 * (r) + 2, r + 1, ?_, ?_, ?_⟩
  · rw [OMA.a182868_leg2]; omega
  · rw [(OMA.a182868_corner (r)).2.2.1]
    push_cast; ring
  · rw [(OMA.a182868_corner (r)).2.2.1, OMA.a182868_dir2]
    simp only [Prod.mk.injEq]
    push_cast
    constructor <;> ring

theorem OMA.a182868_B12 (r : ℕ) : At (-1) (stride 1 2) (row 1 (4 * r + 2)) (fixedSite 1 2 r) := by
  rw [OMA.a182868_r12]
  show At (-1) (2) _ (0, -((r : ℤ) + 1))
  refine ⟨4 * (r) + 2, r + 1, ?_, ?_, ?_⟩
  · rw [OMA.a182868_leg2]; omega
  · rw [(OMA.a182868_corner (r)).2.2.1]
    push_cast; ring
  · rw [(OMA.a182868_corner (r)).2.2.1, OMA.a182868_dir2]
    simp only [Prod.mk.injEq]
    push_cast
    constructor <;> ring

theorem OMA.a182868_r13 (r : ℕ) : row 1 (4 * r + 3) = (8 * (r : ℤ) ^ 2 + 18 * (r : ℤ) + 9) := by
  have ht : (4 * r + 3) * (4 * r + 3 + 3) = 4 * (4 * r ^ 2 + 9 * r + 4) + 2 := by ring
  have hg : Nat.gcd ((4 * r + 3) * (4 * r + 3 + 3)) 4 = 2 := by
    rw [ht, Nat.gcd_comm, Nat.gcd_rec, Nat.mul_add_mod]
    all_goals decide
  show (((((4 * r + 3) * (4 * r + 3 + 3) : ℕ) : ℤ) - 0) / ((Nat.gcd ((4 * r + 3) * (4 * r + 3 + 3)) 4 : ℕ) : ℤ)) = _
  rw [hg]
  push_cast
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  ring

theorem OMA.a182868_A13 (r : ℕ) : At (center 1 3) (stride 1 3) (row 1 (4 * r + 3)) (site 1 3 r) := by
  rw [OMA.a182868_r13]
  show At (-1) (2) _ (-((r : ℤ) + 1), 0)
  refine ⟨4 * (r) + 3, r + 1, ?_, ?_, ?_⟩
  · rw [OMA.a182868_leg3]; omega
  · rw [(OMA.a182868_corner (r)).2.2.2]
    push_cast; ring
  · rw [(OMA.a182868_corner (r)).2.2.2, OMA.a182868_dir3]
    simp only [Prod.mk.injEq]
    push_cast
    constructor <;> ring

theorem OMA.a182868_B13 (r : ℕ) : At (-1) (stride 1 3) (row 1 (4 * r + 3)) (fixedSite 1 3 r) := by
  rw [OMA.a182868_r13]
  show At (-1) (2) _ (-((r : ℤ) + 1), 0)
  refine ⟨4 * (r) + 3, r + 1, ?_, ?_, ?_⟩
  · rw [OMA.a182868_leg3]; omega
  · rw [(OMA.a182868_corner (r)).2.2.2]
    push_cast; ring
  · rw [(OMA.a182868_corner (r)).2.2.2, OMA.a182868_dir3]
    simp only [Prod.mk.injEq]
    push_cast
    constructor <;> ring

theorem OMA.a182868_r20 (r : ℕ) : row 2 (4 * r + 0) = (4 * (r : ℤ) ^ 2 + 1 * (r : ℤ) + -1) := by
  have ht : (4 * r + 0) * (4 * r + 0 + 1) = 4 * (4 * r ^ 2 + 1 * r + 0) + 0 := by ring
  have hg : Nat.gcd ((4 * r + 0) * (4 * r + 0 + 1)) 4 = 4 := by
    rw [ht, Nat.gcd_comm, Nat.gcd_rec, Nat.mul_add_mod]
    all_goals decide
  show (((((4 * r + 0) * (4 * r + 0 + 1) : ℕ) : ℤ) - 4) / ((Nat.gcd ((4 * r + 0) * (4 * r + 0 + 1)) 4 : ℕ) : ℤ)) = _
  rw [hg]
  push_cast
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  ring

theorem OMA.a182868_A20 (r : ℕ) : At (center 2 0) (stride 2 0) (row 2 (4 * r + 0)) (site 2 0 r) := by
  cases r with
  | zero => exact ⟨0, 0, by decide, by decide, by decide⟩
  | succ s =>
    rw [OMA.a182868_r20]
    show At (-1) (1) _ (-(((s : ℤ) + 1) + 0), 0)
    refine ⟨4 * s + 3, s + 1, ?_, ?_, ?_⟩
    · rw [OMA.a182868_leg3]; omega
    · rw [(OMA.a182868_corner s).2.2.2]
      push_cast; ring
    · rw [(OMA.a182868_corner s).2.2.2, OMA.a182868_dir3]
      simp only [Prod.mk.injEq]
      push_cast
      constructor <;> ring

theorem OMA.a182868_B20 (r : ℕ) : At (-1) (stride 2 0) (row 2 (4 * r + 0)) (fixedSite 2 0 r) := by
  cases r with
  | zero => exact ⟨0, 0, by decide, by decide, by decide⟩
  | succ s =>
    rw [OMA.a182868_r20]
    show At (-1) (1) _ (-(((s : ℤ) + 1)), 0)
    refine ⟨4 * s + 3, s + 1, ?_, ?_, ?_⟩
    · rw [OMA.a182868_leg3]; omega
    · rw [(OMA.a182868_corner s).2.2.2]
      push_cast; ring
    · rw [(OMA.a182868_corner s).2.2.2, OMA.a182868_dir3]
      simp only [Prod.mk.injEq]
      push_cast
      constructor <;> ring

theorem OMA.a182868_r21 (r : ℕ) : row 2 (4 * r + 1) = (8 * (r : ℤ) ^ 2 + 6 * (r : ℤ) + -1) := by
  have ht : (4 * r + 1) * (4 * r + 1 + 1) = 4 * (4 * r ^ 2 + 3 * r + 0) + 2 := by ring
  have hg : Nat.gcd ((4 * r + 1) * (4 * r + 1 + 1)) 4 = 2 := by
    rw [ht, Nat.gcd_comm, Nat.gcd_rec, Nat.mul_add_mod]
    all_goals decide
  show (((((4 * r + 1) * (4 * r + 1 + 1) : ℕ) : ℤ) - 4) / ((Nat.gcd ((4 * r + 1) * (4 * r + 1 + 1)) 4 : ℕ) : ℤ)) = _
  rw [hg]
  push_cast
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  ring

theorem OMA.a182868_A21 (r : ℕ) : At (center 2 1) (stride 2 1) (row 2 (4 * r + 1)) (site 2 1 r) := by
  rw [OMA.a182868_r21]
  show At (-1) (2) _ (0, ((r : ℤ) + 0))
  refine ⟨4 * (r), r, ?_, ?_, ?_⟩
  · rw [OMA.a182868_leg4]; omega
  · rw [(OMA.a182868_corner (r)).1]
    push_cast; ring
  · rw [(OMA.a182868_corner (r)).1, OMA.a182868_dir4]
    simp only [Prod.mk.injEq]
    push_cast
    constructor <;> ring

theorem OMA.a182868_B21 (r : ℕ) : At (-1) (stride 2 1) (row 2 (4 * r + 1)) (fixedSite 2 1 r) := by
  rw [OMA.a182868_r21]
  show At (-1) (2) _ (0, ((r : ℤ)))
  refine ⟨4 * (r), r, ?_, ?_, ?_⟩
  · rw [OMA.a182868_leg4]; omega
  · rw [(OMA.a182868_corner (r)).1]
    push_cast; ring
  · rw [(OMA.a182868_corner (r)).1, OMA.a182868_dir4]
    simp only [Prod.mk.injEq]
    push_cast
    constructor <;> ring

theorem OMA.a182868_r22 (r : ℕ) : row 2 (4 * r + 2) = (8 * (r : ℤ) ^ 2 + 10 * (r : ℤ) + 1) := by
  have ht : (4 * r + 2) * (4 * r + 2 + 1) = 4 * (4 * r ^ 2 + 5 * r + 1) + 2 := by ring
  have hg : Nat.gcd ((4 * r + 2) * (4 * r + 2 + 1)) 4 = 2 := by
    rw [ht, Nat.gcd_comm, Nat.gcd_rec, Nat.mul_add_mod]
    all_goals decide
  show (((((4 * r + 2) * (4 * r + 2 + 1) : ℕ) : ℤ) - 4) / ((Nat.gcd ((4 * r + 2) * (4 * r + 2 + 1)) 4 : ℕ) : ℤ)) = _
  rw [hg]
  push_cast
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  ring

theorem OMA.a182868_A22 (r : ℕ) : At (center 2 2) (stride 2 2) (row 2 (4 * r + 2)) (site 2 2 r) := by
  rw [OMA.a182868_r22]
  show At (-1) (2) _ (((r : ℤ) + 1), 0)
  refine ⟨4 * (r) + 1, r, ?_, ?_, ?_⟩
  · rw [OMA.a182868_leg1]; omega
  · rw [(OMA.a182868_corner (r)).2.1]
    push_cast; ring
  · rw [(OMA.a182868_corner (r)).2.1, OMA.a182868_dir1]
    simp only [Prod.mk.injEq]
    push_cast
    constructor <;> ring

theorem OMA.a182868_B22 (r : ℕ) : At (-1) (stride 2 2) (row 2 (4 * r + 2)) (fixedSite 2 2 r) := by
  rw [OMA.a182868_r22]
  show At (-1) (2) _ (((r : ℤ) + 1), 0)
  refine ⟨4 * (r) + 1, r, ?_, ?_, ?_⟩
  · rw [OMA.a182868_leg1]; omega
  · rw [(OMA.a182868_corner (r)).2.1]
    push_cast; ring
  · rw [(OMA.a182868_corner (r)).2.1, OMA.a182868_dir1]
    simp only [Prod.mk.injEq]
    push_cast
    constructor <;> ring

theorem OMA.a182868_r23 (r : ℕ) : row 2 (4 * r + 3) = (4 * (r : ℤ) ^ 2 + 7 * (r : ℤ) + 2) := by
  have ht : (4 * r + 3) * (4 * r + 3 + 1) = 4 * (4 * r ^ 2 + 7 * r + 3) + 0 := by ring
  have hg : Nat.gcd ((4 * r + 3) * (4 * r + 3 + 1)) 4 = 4 := by
    rw [ht, Nat.gcd_comm, Nat.gcd_rec, Nat.mul_add_mod]
    all_goals decide
  show (((((4 * r + 3) * (4 * r + 3 + 1) : ℕ) : ℤ) - 4) / ((Nat.gcd ((4 * r + 3) * (4 * r + 3 + 1)) 4 : ℕ) : ℤ)) = _
  rw [hg]
  push_cast
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  ring

theorem OMA.a182868_A23 (r : ℕ) : At (center 2 3) (stride 2 3) (row 2 (4 * r + 3)) (site 2 3 r) := by
  rw [OMA.a182868_r23]
  show At (-1) (1) _ (0, -((r : ℤ) + 1))
  refine ⟨4 * (r) + 2, r + 1, ?_, ?_, ?_⟩
  · rw [OMA.a182868_leg2]; omega
  · rw [(OMA.a182868_corner (r)).2.2.1]
    push_cast; ring
  · rw [(OMA.a182868_corner (r)).2.2.1, OMA.a182868_dir2]
    simp only [Prod.mk.injEq]
    push_cast
    constructor <;> ring

theorem OMA.a182868_B23 (r : ℕ) : At (-1) (stride 2 3) (row 2 (4 * r + 3)) (fixedSite 2 3 r) := by
  rw [OMA.a182868_r23]
  show At (-1) (1) _ (0, -((r : ℤ) + 1))
  refine ⟨4 * (r) + 2, r + 1, ?_, ?_, ?_⟩
  · rw [OMA.a182868_leg2]; omega
  · rw [(OMA.a182868_corner (r)).2.2.1]
    push_cast; ring
  · rw [(OMA.a182868_corner (r)).2.2.1, OMA.a182868_dir2]
    simp only [Prod.mk.injEq]
    push_cast
    constructor <;> ring

theorem OMA.a182868_r30 (r : ℕ) : row 3 (4 * r + 0) = (4 * (r : ℤ) ^ 2 + 5 * (r : ℤ) + 0) := by
  have ht : (4 * r + 0) * (4 * r + 0 + 5) = 4 * (4 * r ^ 2 + 5 * r + 0) + 0 := by ring
  have hg : Nat.gcd ((4 * r + 0) * (4 * r + 0 + 5)) 4 = 4 := by
    rw [ht, Nat.gcd_comm, Nat.gcd_rec, Nat.mul_add_mod]
    all_goals decide
  show (((((4 * r + 0) * (4 * r + 0 + 5) : ℕ) : ℤ) - 0) / ((Nat.gcd ((4 * r + 0) * (4 * r + 0 + 5)) 4 : ℕ) : ℤ)) = _
  rw [hg]
  push_cast
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  ring

theorem OMA.a182868_A30 (r : ℕ) : At (center 3 0) (stride 3 0) (row 3 (4 * r + 0)) (site 3 0 r) := by
  rw [OMA.a182868_r30]
  show At (-1) (1) _ (((r : ℤ) + 1), 0)
  refine ⟨4 * (r) + 1, r, ?_, ?_, ?_⟩
  · rw [OMA.a182868_leg1]; omega
  · rw [(OMA.a182868_corner (r)).2.1]
    push_cast; ring
  · rw [(OMA.a182868_corner (r)).2.1, OMA.a182868_dir1]
    simp only [Prod.mk.injEq]
    push_cast
    constructor <;> ring

theorem OMA.a182868_B30 (r : ℕ) : At (-1) (stride 3 0) (row 3 (4 * r + 0)) (fixedSite 3 0 r) := by
  rw [OMA.a182868_r30]
  show At (-1) (1) _ (((r : ℤ) + 1), 0)
  refine ⟨4 * (r) + 1, r, ?_, ?_, ?_⟩
  · rw [OMA.a182868_leg1]; omega
  · rw [(OMA.a182868_corner (r)).2.1]
    push_cast; ring
  · rw [(OMA.a182868_corner (r)).2.1, OMA.a182868_dir1]
    simp only [Prod.mk.injEq]
    push_cast
    constructor <;> ring

theorem OMA.a182868_r31 (r : ℕ) : row 3 (4 * r + 1) = (8 * (r : ℤ) ^ 2 + 14 * (r : ℤ) + 3) := by
  have ht : (4 * r + 1) * (4 * r + 1 + 5) = 4 * (4 * r ^ 2 + 7 * r + 1) + 2 := by ring
  have hg : Nat.gcd ((4 * r + 1) * (4 * r + 1 + 5)) 4 = 2 := by
    rw [ht, Nat.gcd_comm, Nat.gcd_rec, Nat.mul_add_mod]
    all_goals decide
  show (((((4 * r + 1) * (4 * r + 1 + 5) : ℕ) : ℤ) - 0) / ((Nat.gcd ((4 * r + 1) * (4 * r + 1 + 5)) 4 : ℕ) : ℤ)) = _
  rw [hg]
  push_cast
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  ring

theorem OMA.a182868_A31 (r : ℕ) : At (center 3 1) (stride 3 1) (row 3 (4 * r + 1)) (site 3 1 r) := by
  rw [OMA.a182868_r31]
  show At (-3) (2) _ (0, -((r : ℤ) + 1))
  refine ⟨4 * (r) + 2, r + 1, ?_, ?_, ?_⟩
  · rw [OMA.a182868_leg2]; omega
  · rw [(OMA.a182868_corner (r)).2.2.1]
    push_cast; ring
  · rw [(OMA.a182868_corner (r)).2.2.1, OMA.a182868_dir2]
    simp only [Prod.mk.injEq]
    push_cast
    constructor <;> ring

theorem OMA.a182868_B31 (r : ℕ) : At (-1) (stride 3 1) (row 3 (4 * r + 1)) (fixedSite 3 1 r) := by
  rw [OMA.a182868_r31]
  show At (-1) (2) _ (1, -((r : ℤ) + 1))
  refine ⟨4 * (r) + 2, r, ?_, ?_, ?_⟩
  · rw [OMA.a182868_leg2]; omega
  · rw [(OMA.a182868_corner (r)).2.2.1]
    push_cast; ring
  · rw [(OMA.a182868_corner (r)).2.2.1, OMA.a182868_dir2]
    simp only [Prod.mk.injEq]
    push_cast
    constructor <;> ring

theorem OMA.a182868_r32 (r : ℕ) : row 3 (4 * r + 2) = (8 * (r : ℤ) ^ 2 + 18 * (r : ℤ) + 7) := by
  have ht : (4 * r + 2) * (4 * r + 2 + 5) = 4 * (4 * r ^ 2 + 9 * r + 3) + 2 := by ring
  have hg : Nat.gcd ((4 * r + 2) * (4 * r + 2 + 5)) 4 = 2 := by
    rw [ht, Nat.gcd_comm, Nat.gcd_rec, Nat.mul_add_mod]
    all_goals decide
  show (((((4 * r + 2) * (4 * r + 2 + 5) : ℕ) : ℤ) - 0) / ((Nat.gcd ((4 * r + 2) * (4 * r + 2 + 5)) 4 : ℕ) : ℤ)) = _
  rw [hg]
  push_cast
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  ring

theorem OMA.a182868_A32 (r : ℕ) : At (center 3 2) (stride 3 2) (row 3 (4 * r + 2)) (site 3 2 r) := by
  rw [OMA.a182868_r32]
  show At (-3) (2) _ (-((r : ℤ) + 1), 0)
  refine ⟨4 * (r) + 3, r + 1, ?_, ?_, ?_⟩
  · rw [OMA.a182868_leg3]; omega
  · rw [(OMA.a182868_corner (r)).2.2.2]
    push_cast; ring
  · rw [(OMA.a182868_corner (r)).2.2.2, OMA.a182868_dir3]
    simp only [Prod.mk.injEq]
    push_cast
    constructor <;> ring

theorem OMA.a182868_B32 (r : ℕ) : At (-1) (stride 3 2) (row 3 (4 * r + 2)) (fixedSite 3 2 r) := by
  rw [OMA.a182868_r32]
  show At (-1) (2) _ (-((r : ℤ) + 1), -1)
  refine ⟨4 * (r) + 3, r, ?_, ?_, ?_⟩
  · rw [OMA.a182868_leg3]; omega
  · rw [(OMA.a182868_corner (r)).2.2.2]
    push_cast; ring
  · rw [(OMA.a182868_corner (r)).2.2.2, OMA.a182868_dir3]
    simp only [Prod.mk.injEq]
    push_cast
    constructor <;> ring

theorem OMA.a182868_r33 (r : ℕ) : row 3 (4 * r + 3) = (4 * (r : ℤ) ^ 2 + 11 * (r : ℤ) + 6) := by
  have ht : (4 * r + 3) * (4 * r + 3 + 5) = 4 * (4 * r ^ 2 + 11 * r + 6) + 0 := by ring
  have hg : Nat.gcd ((4 * r + 3) * (4 * r + 3 + 5)) 4 = 4 := by
    rw [ht, Nat.gcd_comm, Nat.gcd_rec, Nat.mul_add_mod]
    all_goals decide
  show (((((4 * r + 3) * (4 * r + 3 + 5) : ℕ) : ℤ) - 0) / ((Nat.gcd ((4 * r + 3) * (4 * r + 3 + 5)) 4 : ℕ) : ℤ)) = _
  rw [hg]
  push_cast
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  ring

theorem OMA.a182868_A33 (r : ℕ) : At (center 3 3) (stride 3 3) (row 3 (4 * r + 3)) (site 3 3 r) := by
  rw [OMA.a182868_r33]
  show At (-1) (1) _ (0, ((r : ℤ) + 1))
  refine ⟨4 * (r + 1), r + 1, ?_, ?_, ?_⟩
  · rw [OMA.a182868_leg4]; omega
  · rw [(OMA.a182868_corner (r + 1)).1]
    push_cast; ring
  · rw [(OMA.a182868_corner (r + 1)).1, OMA.a182868_dir4]
    simp only [Prod.mk.injEq]
    push_cast
    constructor <;> ring

theorem OMA.a182868_B33 (r : ℕ) : At (-1) (stride 3 3) (row 3 (4 * r + 3)) (fixedSite 3 3 r) := by
  rw [OMA.a182868_r33]
  show At (-1) (1) _ (0, ((r : ℤ) + 1))
  refine ⟨4 * (r + 1), r + 1, ?_, ?_, ?_⟩
  · rw [OMA.a182868_leg4]; omega
  · rw [(OMA.a182868_corner (r + 1)).1]
    push_cast; ring
  · rw [(OMA.a182868_corner (r + 1)).1, OMA.a182868_dir4]
    simp only [Prod.mk.injEq]
    push_cast
    constructor <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a182868.main := by
  intro f j r
  match f, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact ⟨OMA.a182868_A00 r, OMA.a182868_B00 r⟩
  | ⟨0, _⟩, ⟨1, _⟩ => exact ⟨OMA.a182868_A01 r, OMA.a182868_B01 r⟩
  | ⟨0, _⟩, ⟨2, _⟩ => exact ⟨OMA.a182868_A02 r, OMA.a182868_B02 r⟩
  | ⟨0, _⟩, ⟨3, _⟩ => exact ⟨OMA.a182868_A03 r, OMA.a182868_B03 r⟩
  | ⟨1, _⟩, ⟨0, _⟩ => exact ⟨OMA.a182868_A10 r, OMA.a182868_B10 r⟩
  | ⟨1, _⟩, ⟨1, _⟩ => exact ⟨OMA.a182868_A11 r, OMA.a182868_B11 r⟩
  | ⟨1, _⟩, ⟨2, _⟩ => exact ⟨OMA.a182868_A12 r, OMA.a182868_B12 r⟩
  | ⟨1, _⟩, ⟨3, _⟩ => exact ⟨OMA.a182868_A13 r, OMA.a182868_B13 r⟩
  | ⟨2, _⟩, ⟨0, _⟩ => exact ⟨OMA.a182868_A20 r, OMA.a182868_B20 r⟩
  | ⟨2, _⟩, ⟨1, _⟩ => exact ⟨OMA.a182868_A21 r, OMA.a182868_B21 r⟩
  | ⟨2, _⟩, ⟨2, _⟩ => exact ⟨OMA.a182868_A22 r, OMA.a182868_B22 r⟩
  | ⟨2, _⟩, ⟨3, _⟩ => exact ⟨OMA.a182868_A23 r, OMA.a182868_B23 r⟩
  | ⟨3, _⟩, ⟨0, _⟩ => exact ⟨OMA.a182868_A30 r, OMA.a182868_B30 r⟩
  | ⟨3, _⟩, ⟨1, _⟩ => exact ⟨OMA.a182868_A31 r, OMA.a182868_B31 r⟩
  | ⟨3, _⟩, ⟨2, _⟩ => exact ⟨OMA.a182868_A32 r, OMA.a182868_B32 r⟩
  | ⟨3, _⟩, ⟨3, _⟩ => exact ⟨OMA.a182868_A33 r, OMA.a182868_B33 r⟩
