import OMAStatements.S_arxiv_2111_01770
import Mathlib

open OMA.S_arxiv_2111_01770

theorem aux_2111_01770_rightSquare_even (j : ℕ) (hj : Even j) :
    rightSquare (2 * j + 1) j = 1 := by
  unfold rightSquare
  have h1 : 2 * j + 1 - j = j + 1 := by omega
  have hc : j ≤ 2 * j + 1 ∧ Odd (j + 1) := ⟨by omega, hj.add_one⟩
  rw [h1, if_pos hc, Nat.choose_succ_self_right]
  have h0 : ((j : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff_even).2 hj
  push_cast
  rw [h0, zero_add]

theorem aux_2111_01770_td_even (j : ℕ) (hj : Even j) (x : ZMod 2) :
    towerDifferential j x = (0, x) := by
  unfold towerDifferential
  rw [if_pos hj, aux_2111_01770_rightSquare_even j hj, one_mul]

theorem aux_2111_01770_td_odd (j : ℕ) (hj : ¬ Even j) (x : ZMod 2) :
    towerDifferential j x = 0 := by
  unfold towerDifferential
  rw [if_neg hj]
  rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_01770.main := by
  refine ⟨?_, ?_⟩
  · intro j
    unfold OMA.S_arxiv_2111_01770.rightSquare
    rw [if_neg]
    rintro ⟨-, h⟩
    rw [Nat.add_sub_cancel] at h
    exact (Nat.not_odd_iff_even.2 (even_two_mul j)) h
  · intro j _
    by_cases hj : Even j
    · refine ⟨?_, ?_⟩
      · intro c hc
        refine ⟨fun _ => rfl, ?_⟩
        rw [hc hj, aux_2111_01770_td_even j hj]
        rfl
      · intro z hz hd
        rw [aux_2111_01770_td_even j hj] at hd
        have hz1 : z.1 = 0 := congrArg Prod.snd hd
        refine ⟨0, ⟨fun _ => rfl, z.2, ?_⟩, ?_⟩
        · rw [aux_2111_01770_td_even j hj]
          ext
          · simp [hz1]
          · simp
        · rintro c' ⟨h1, -⟩
          exact h1 hj
    · refine ⟨?_, ?_⟩
      · intro c hc
        exact ⟨fun _ => rfl, aux_2111_01770_td_odd j hj c⟩
      · intro z hz hd
        have hz2 : z.2 = 0 := hz hj
        refine ⟨z.1, ⟨fun h => absurd h hj, 0, ?_⟩, ?_⟩
        · rw [aux_2111_01770_td_odd j hj]
          ext
          · simp
          · simp [hz2]
        · rintro c' ⟨-, x', h2⟩
          rw [aux_2111_01770_td_odd j hj] at h2
          have h3 := congrArg Prod.fst h2
          simpa using h3.symm
