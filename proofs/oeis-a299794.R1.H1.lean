import OMAReductions.R_oeis_a299794_R1

-- Step oeis-a299794.R1.H1: hypothesis H1 of reduction oeis-a299794.R1
-- Credit: @richardhazinski-create
-- Proof: explicit witness (x, y, z, w) for each 0 < n <= 100, checked by kernel decide; the representation set is finite (all coordinates <= n), so its ncard is positive.

namespace OMA.A299794H1

open OMA.S_oeis_a299794

/-- Witness `(x, y, z, w)` for `n = i + 1`. -/
def tbl : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1, 0, 0, 0), (1, 1, 1, 1), (1, 0, 2, 2), (4, 0, 0, 0), (4, 0, 0, 3), (1, 1, 3, 5), (4, 4, 1, 4), (4, 4, 4, 4), (1, 0, 4, 8), (1, 1, 7, 7), (4, 4, 5, 8), (4, 0, 8, 8), (4, 0, 3, 12), (1, 1, 5, 13), (4, 4, 7, 12), (16, 0, 0, 0), (1, 0, 12, 12), (4, 4, 6, 16), (1, 0, 6, 18), (16, 0, 0, 12), (4, 0, 5, 20), (1, 1, 11, 19), (16, 16, 1, 4), (4, 4, 12, 20), (4, 4, 8, 23), (1, 1, 7, 25), (4, 4, 11, 24), (16, 16, 4, 16), (4, 4, 5, 28), (1, 1, 13, 27), (4, 4, 20, 23), (16, 16, 16, 16), (1, 0, 8, 32), (1, 1, 23, 25), (1, 0, 18, 30), (4, 0, 16, 32), (16, 16, 4, 29), (4, 4, 16, 34), (4, 4, 20, 33), (4, 4, 28, 28), (4, 0, 12, 39), (1, 1, 9, 41), (34, 2, 8, 25), (16, 16, 20, 32), (4, 0, 28, 35), (4, 4, 22, 40), (16, 16, 4, 41), (16, 0, 32, 32), (4, 0, 9, 48), (1, 1, 17, 47), (1, 0, 10, 50), (16, 0, 12, 48), (4, 4, 29, 44), (4, 0, 14, 52), (4, 4, 17, 52), (4, 4, 20, 52), (4, 0, 23, 52), (1, 1, 31, 49), (4, 4, 40, 43), (16, 16, 28, 48), (16, 16, 20, 53), (1, 1, 11, 61), (16, 16, 39, 44), (64, 0, 0, 0), (16, 0, 0, 63), (16, 0, 2, 64), (4, 4, 19, 64), (4, 0, 48, 48), (4, 0, 11, 68), (4, 4, 32, 62), (4, 4, 28, 65), (16, 16, 24, 64), (1, 0, 12, 72), (4, 4, 40, 62), (16, 16, 48, 53), (4, 0, 24, 72), (4, 0, 27, 72), (1, 1, 51, 59), (16, 16, 20, 73), (64, 0, 0, 48), (1, 0, 28, 76), (1, 1, 41, 71), (4, 4, 56, 61), (16, 0, 20, 80), (4, 0, 45, 72), (1, 1, 13, 85), (4, 4, 36, 79), (4, 4, 44, 76), (34, 2, 19, 80), (1, 1, 23, 87), (4, 4, 32, 85), (64, 64, 4, 16), (4, 0, 13, 92), (4, 0, 42, 84), (4, 4, 23, 92), (16, 16, 48, 80), (4, 4, 56, 79), (1, 1, 41, 89), (1, 0, 14, 98), (16, 16, 32, 92)]

def good (n : ℕ) (t : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = n ^ 2) && decide (t.2.1 ≤ t.1) &&
    decide (t.2.2.1 ≤ t.2.2.2) &&
    ((List.range 8).any (fun k => decide (t.1 = 4 ^ k)) ||
      (List.range 8).any (fun k => decide (2 * t.2.1 = 4 ^ k))) &&
    (List.range 8).any (fun k => decide (t.1 + 15 * t.2.1 = 4 ^ k))

theorem all_good : ∀ n, n < 101 → 0 < n → good n (tbl.getD (n - 1) (0, 0, 0, 0)) = true := by
  decide +kernel

theorem le_of_sq {u n : ℕ} (h : u ^ 2 ≤ n ^ 2) : u ≤ n := by
  by_contra hc
  have : n + 1 ≤ u := by omega
  nlinarith

end OMA.A299794H1

open OMA.A299794H1 in
theorem OMA.solution : OMA.R_oeis_a299794_R1.H1 := by
  intro n h0 hn
  have hg := all_good n (by omega) h0
  set t := tbl.getD (n - 1) (0, 0, 0, 0)
  simp only [good, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range] at hg
  obtain ⟨⟨⟨⟨hsum, hyx⟩, hzw⟩, h4⟩, ⟨k, -, hk⟩⟩ := hg
  have hfin : {s : ℕ × ℕ × ℕ × ℕ | OMA.S_oeis_a299794.P n s.1 s.2.1 s.2.2.1 s.2.2.2}.Finite := by
    apply ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
      ((Set.finite_Iic n).prod (Set.finite_Iic n)))).subset
    rintro ⟨x, y, z, w⟩ ⟨hs, -⟩
    dsimp only at hs
    simp only [Set.mem_prod, Set.mem_Iic]
    refine ⟨le_of_sq ?_, le_of_sq ?_, le_of_sq ?_, le_of_sq ?_⟩ <;> omega
  unfold OMA.S_oeis_a299794.a
  rw [Set.ncard_pos hfin]
  refine ⟨t, hsum, hyx, hzw, ?_, k, hk⟩
  rcases h4 with ⟨j, -, hj⟩ | ⟨j, -, hj⟩
  · exact Or.inl ⟨j, hj⟩
  · exact Or.inr ⟨j, hj⟩
