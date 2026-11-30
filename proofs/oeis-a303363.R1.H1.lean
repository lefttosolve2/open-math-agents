import OMAReductions.R_oeis_a303363_R1

namespace A303363Finite

private abbrev Rep := ℕ × ℕ × ℕ × ℕ

/-- One representation for each index in the finite range. -/
private def witness : ℕ → Rep
  | 2 => (0, 0, 0, 0)
  | 3 => (0, 0, 0, 1)
  | 4 => (0, 1, 0, 1)
  | 5 => (0, 0, 0, 2)
  | 6 => (0, 1, 0, 2)
  | 7 => (1, 1, 0, 2)
  | 8 => (0, 0, 2, 2)
  | 9 => (0, 0, 0, 3)
  | 10 => (0, 1, 0, 3)
  | 11 => (0, 2, 2, 2)
  | 12 => (0, 0, 2, 3)
  | 13 => (0, 1, 2, 3)
  | 14 => (0, 3, 2, 2)
  | 15 => (0, 2, 2, 3)
  | 16 => (1, 2, 2, 3)
  | 17 => (0, 0, 0, 4)
  | 18 => (0, 1, 0, 4)
  | 19 => (0, 4, 0, 3)
  | 20 => (0, 0, 2, 4)
  | 21 => (0, 1, 2, 4)
  | 22 => (0, 4, 2, 3)
  | 23 => (0, 2, 2, 4)
  | 24 => (0, 5, 0, 3)
  | 25 => (1, 5, 0, 3)
  | 26 => (0, 3, 2, 4)
  | 27 => (0, 4, 0, 4)
  | 28 => (1, 4, 0, 4)
  | 29 => (0, 6, 2, 2)
  | 30 => (0, 4, 2, 4)
  | 31 => (0, 7, 0, 1)
  | 32 => (0, 0, 4, 4)
  | 33 => (0, 0, 0, 5)
  | 34 => (0, 1, 0, 5)
  | 35 => (0, 2, 4, 4)
  | 36 => (0, 0, 2, 5)
  | 37 => (0, 1, 2, 5)
  | 38 => (0, 3, 4, 4)
  | 39 => (0, 2, 2, 5)
  | 40 => (0, 7, 2, 3)
  | 41 => (0, 6, 2, 4)
  | _ => (0, 0, 0, 0)

private abbrev Valid (n : ℕ) (w : Rep) : Prop :=
  let x := w.1
  let y := w.2.1
  let c := w.2.2.1
  let d := w.2.2.2
  x ≤ y ∧ c ≤ d ∧ 2 ∣ c ∧
    x * (x + 1) / 2 + y * (y + 1) / 2 + 2 ^ c + 2 ^ d = n ∧
    y * y ≤ 2 * n ∧ 2 ^ d ≤ n

private theorem witness_valid : ∀ j : Fin 40,
    Valid (j.val + 2) (witness (j.val + 2)) := by
  decide +kernel

private theorem positive_of_valid {n : ℕ} (w : Rep) (h : Valid n w) :
    0 < OMA.S_oeis_a303363.a n := by
  rcases w with ⟨x, y, c, d⟩
  rcases h with ⟨hxy, hcd, heven, hsum, hy, hd⟩
  have hy_bound : y ≤ (2 * n).sqrt := Nat.le_sqrt.mpr hy
  have hd_bound : d ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hd
  unfold OMA.S_oeis_a303363.a
  apply Finset.card_pos.mpr
  refine ⟨(x, y, c, d), Finset.mem_filter.mpr ⟨?_, ⟨hxy, hcd, heven, hsum⟩⟩⟩
  exact Finset.mk_mem_product (Finset.mem_range_succ_iff.mpr (hxy.trans hy_bound)) <|
    Finset.mk_mem_product (Finset.mem_range_succ_iff.mpr hy_bound) <|
      Finset.mk_mem_product (Finset.mem_range_succ_iff.mpr (hcd.trans hd_bound))
        (Finset.mem_range_succ_iff.mpr hd_bound)

end A303363Finite

theorem OMA.solution : OMA.R_oeis_a303363_R1.H1 := by
  intro n hn41 hn1
  let j : Fin 40 := ⟨n - 2, by omega⟩
  have hj : j.val + 2 = n := by dsimp [j]; omega
  have h := A303363Finite.witness_valid j
  rw [hj] at h
  exact A303363Finite.positive_of_valid _ h
