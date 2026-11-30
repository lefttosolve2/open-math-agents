import OMAStatements.S_mo_417185

/-!
Proof for mo-417185. A compact space has finite `r`-nets (finite subcover by balls), so a net
of least cardinality exists for each `r = 1/(n+1)`. The sampling map fixes net points and sends
every other point to a net point within `r`. Then
`|d(x,σy) - d(σy,b) - (d(x,y) - d(y,b))| ≤ 2 d(y,σy) < 2/(n+1)`.
-/

open OMA.S_mo_417185

theorem OMA.solution : type_of% @OMA.S_mo_417185.main := by
  intro X _ _ base
  classical
  have hr : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1 : ℝ) := fun n => by positivity
  have hnet : ∀ n : ℕ, ∃ s : Finset X, IsNet (1 / (n + 1 : ℝ)) s := by
    intro n
    obtain ⟨t, -, htf, hcov⟩ := (isCompact_univ (X := X)).finite_cover_balls (hr n)
    refine ⟨htf.toFinset, fun y => ?_⟩
    have := hcov (Set.mem_univ y)
    simp only [Set.mem_iUnion, Metric.mem_ball] at this
    obtain ⟨z, hz, hd⟩ := this
    exact ⟨z, htf.mem_toFinset.2 hz, hd⟩
  have hmin : ∀ n : ℕ, ∃ s : Finset X, IsNet (1 / (n + 1 : ℝ)) s ∧
      ∀ t : Finset X, IsNet (1 / (n + 1 : ℝ)) t → s.card ≤ t.card := by
    intro n
    have hex : ∃ k, ∃ s : Finset X, IsNet (1 / (n + 1 : ℝ)) s ∧ s.card = k := by
      obtain ⟨s, hs⟩ := hnet n
      exact ⟨_, s, hs, rfl⟩
    obtain ⟨s, hs, hk⟩ := Nat.find_spec hex
    refine ⟨s, hs, fun t ht => ?_⟩
    rw [hk]
    exact Nat.find_min' hex ⟨t, ht, rfl⟩
  choose s hs1 hs2 using hmin
  have hpick : ∀ (n : ℕ) (y : X), ∃ z ∈ s n, dist y z < 1 / (n + 1 : ℝ) ∧ (y ∈ s n → z = y) := by
    intro n y
    by_cases hy : y ∈ s n
    · exact ⟨y, hy, by rw [dist_self]; exact hr n, fun _ => rfl⟩
    · obtain ⟨z, hz, hd⟩ := hs1 n y
      exact ⟨z, hz, hd, fun h => absurd h hy⟩
  choose z hz1 hz2 hz3 using hpick
  refine ⟨s, fun n y => ⟨z n y, hz1 n y⟩, hs1, hs2, ?_, fun n y => hz2 n y, ?_⟩
  · intro n w
    apply Subtype.ext
    exact hz3 n w w.2
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨N, fun n hn x y => ?_⟩
    have hd := hz2 n y
    have h1 : |dist x (z n y) - dist x y| ≤ dist y (z n y) := by
      have := abs_dist_sub_le (z n y) y x
      rwa [dist_comm (z n y) x, dist_comm y x, dist_comm (z n y) y] at this
    have h2 : |dist (z n y) base - dist y base| ≤ dist y (z n y) := by
      have := abs_dist_sub_le (z n y) y base
      rwa [dist_comm (z n y) y] at this
    have hsmall : 2 / (n + 1 : ℝ) ≤ ε := by
      have : (2 / ε : ℝ) < n + 1 := by
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at this
      linarith
    unfold distanceCoordinate
    calc |dist x (z n y) - dist (z n y) base - (dist x y - dist y base)|
        ≤ |dist x (z n y) - dist x y| + |dist (z n y) base - dist y base| := by
          rw [show dist x (z n y) - dist (z n y) base - (dist x y - dist y base) =
            (dist x (z n y) - dist x y) - (dist (z n y) base - dist y base) by ring]
          exact abs_sub _ _
      _ < 2 / (n + 1 : ℝ) := by
          have : 2 / (n + 1 : ℝ) = 1 / (n + 1 : ℝ) + 1 / (n + 1 : ℝ) := by ring
          rw [this]; linarith
      _ ≤ ε := hsmall
