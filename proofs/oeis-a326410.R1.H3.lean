import OMAReductions.R_oeis_a326410_R1

-- Step oeis-a326410.R1.H3: hypothesis H3 of reduction oeis-a326410.R1
-- Credit: @zlutao663939-hub
-- H3 := ∀ n : ℕ, ¬ n.Prime → ∀ v : Fin 8 → ℕ,
--   Function.Injective v → (∀ i, 1 ≤ v i) → (∀ i, v i < 4 * n + 10) →
--   (∀ m : ℕ, adj m n ↔ ∃ i, v i = m) →
--   a n = ((Finset.univ.filter fun i => (v i).Prime).card : ℤ)

open OMA.S_oeis_a326410

theorem OMA.solution : OMA.R_oeis_a326410_R1.H3 := by
  intro n hnp v hv_inj hv_pos hv_lt hv_adj
  -- 非素数位置上，a n 等于范围 [0, 4*n+10) 内满足 1 ≤ m、m.Prime 且 adj m n 的整数个数
  unfold a
  rw [if_neg hnp]
  congr 1
  -- 将目标筛选集合刻画为 Fin 8 中满足 (v i).Prime 的下标集合在单射 v 下的像
  have hEq :
      (Finset.range (4 * n + 10)).filter (fun m => 1 ≤ m ∧ m.Prime ∧ adj m n) =
        (Finset.univ.filter fun i : Fin 8 => (v i).Prime).image v := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, _, hmp, hadj⟩
      obtain ⟨i, rfl⟩ := (hv_adj m).mp hadj
      exact ⟨i, hmp, rfl⟩
    · rintro ⟨i, hip, rfl⟩
      exact ⟨hv_lt i, hv_pos i, hip, (hv_adj (v i)).mpr ⟨i, rfl⟩⟩
  rw [hEq, Finset.card_image_of_injective _ hv_inj]
