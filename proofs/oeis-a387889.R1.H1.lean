import OMAReductions.R_oeis_a387889_R1

open OMA.S_oeis_a387889

private def candidates : Finset ℕ :=
  {1331, 1369, 1444, 1521, 1600, 1681, 1728, 1764, 1849, 1936, 2025, 2048, 2116, 2187, 2197}

private theorem in_candidates {n : ℕ} (lo : 1331 ≤ n) (hi : n ≤ 2197)
    (power : PerfectPower n) : n ∈ candidates := by
  obtain ⟨b, e, hb, he, rfl⟩ := power
  have bsmall : b < 47 := by
    by_contra! large
    have l := Nat.pow_le_pow_left large 2
    have h := Nat.pow_le_pow_right (by omega : 0 < b) he
    omega
  have esmall : e < 12 := by
    by_contra! large
    have l := Nat.pow_le_pow_right (by decide : 0 < 2) large
    have h := Nat.pow_le_pow_left hb e
    omega
  have tab : ∀ b : Fin 47, ∀ e : Fin 12, 2 ≤ b.val → 2 ≤ e.val →
      1331 ≤ b.val ^ e.val → b.val ^ e.val ≤ 2197 → b.val ^ e.val ∈ candidates := by
    decide +kernel
  exact tab ⟨b, bsmall⟩ ⟨e, esmall⟩ hb he lo hi

theorem OMA.solution : OMA.R_oeis_a387889_R1.H1 := by
  refine ⟨1331, 2187, 38, by decide, by decide, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide,
      ⟨11, 3, by decide, by decide, by decide⟩,
      ⟨37, 2, by decide, by decide, by decide⟩, ?_⟩
    intro n lo hi power
    have hn := in_candidates (by omega) (by omega) power
    have tab : ∀ t ∈ candidates, ¬ (1331 < t ∧ t < 1369) := by decide +kernel
    exact tab n hn ⟨lo, hi⟩
  · refine ⟨by decide, by decide, by decide,
      ⟨3, 7, by decide, by decide, by decide⟩,
      ⟨13, 3, by decide, by decide, by decide⟩, ?_⟩
    intro n lo hi power
    have hn := in_candidates (by omega) (by omega) power
    have tab : ∀ t ∈ candidates, ¬ (2187 < t ∧ t < 2197) := by decide +kernel
    exact tab n hn ⟨lo, hi⟩
  · intro s lo hi g gap
    obtain ⟨sodd, todd, pos, sp, tp, nogap⟩ := gap
    have hs := in_candidates (by omega) (by omega) sp
    -- Each possible intermediate odd start has a square before the next odd endpoint.
    have tab : ∀ s ∈ candidates, 1331 < s → s < 2187 → Odd s →
        ∃ b : Fin 47, 2 ≤ b.val ∧ s < b.val ^ 2 ∧ b.val ^ 2 < 2197 ∧
          ∀ t ∈ candidates, s < t → Odd t → b.val ^ 2 < t := by decide +kernel
    obtain ⟨b, hb, lower, upper, next⟩ := tab s hs lo hi sodd
    have middle : b.val ^ 2 < s + g := by
      by_cases bound : s + g ≤ 2197
      · exact next _ (in_candidates (by omega) bound tp) (by omega) todd
      · omega
    exact nogap _ lower middle ⟨b.val, 2, hb, by decide, rfl⟩
