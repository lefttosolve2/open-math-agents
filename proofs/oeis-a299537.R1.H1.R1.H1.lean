-- Credit: @Qwer2077
import OMAReductions.R_oeis_a299537_R1_H1_R1

open OMA.S_oeis_a299537

private lemma pair_ok {x y : ℕ}
    (hp : (x, y) ∈ ({(1, 0), (1, 1), (4, 0), (1, 5), (4, 4), (13, 1), (16, 0), (4, 20), (16, 16)} :
      Finset (ℕ × ℕ))) :
    (IsPow4 x ∨ IsPow4 y) ∧ IsPow4 (x + 3 * y) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨Or.inl ⟨0, rfl⟩, ⟨0, rfl⟩⟩
  · exact ⟨Or.inl ⟨0, rfl⟩, ⟨1, rfl⟩⟩
  · exact ⟨Or.inl ⟨1, rfl⟩, ⟨1, rfl⟩⟩
  · exact ⟨Or.inl ⟨0, rfl⟩, ⟨2, rfl⟩⟩
  · exact ⟨Or.inl ⟨1, rfl⟩, ⟨2, rfl⟩⟩
  · exact ⟨Or.inr ⟨0, rfl⟩, ⟨2, rfl⟩⟩
  · exact ⟨Or.inl ⟨2, rfl⟩, ⟨2, rfl⟩⟩
  · exact ⟨Or.inl ⟨1, rfl⟩, ⟨3, rfl⟩⟩
  · exact ⟨Or.inl ⟨2, rfl⟩, ⟨3, rfl⟩⟩

theorem OMA.solution : OMA.R_oeis_a299537_R1_H1_R1.H1 := by
  classical
  intro n _hn _h4 h
  rcases h with ⟨⟨x, y⟩, hmem, hle, hcond⟩
  dsimp only at hle hcond
  obtain ⟨u, v, huv⟩ := Nat.eq_sq_add_sq_iff.mpr hcond
  let z := min u v
  let w := max u v
  have hzw : z ≤ w := min_le_max
  have hzw_sq : z ^ 2 + w ^ 2 = n ^ 2 - (x ^ 2 + y ^ 2) := by
    rw [huv]
    by_cases h : u ≤ v
    · simp [z, w, min_eq_left h, max_eq_right h]
    · have hvu : v ≤ u := by omega
      simp [z, w, min_eq_right hvu, max_eq_left hvu, add_comm]
  have hsum : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ^ 2 := by omega
  have hx : x ≤ n := by nlinarith
  have hy : y ≤ n := by nlinarith
  have hz : z ≤ n := by nlinarith
  have hw : w ≤ n := by nlinarith
  have hpow := pair_ok hmem
  unfold a
  apply Finset.card_pos.mpr
  refine ⟨(x, y, z, w), ?_⟩
  refine Finset.mem_filter.mpr ⟨?_, hsum, hzw, hpow.1, hpow.2⟩
  simp only [Finset.mem_product, Finset.mem_range]
  omega
