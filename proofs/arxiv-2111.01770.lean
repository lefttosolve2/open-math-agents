import OMAStatements.S_arxiv_2111_01770
import Mathlib

/-!
For even j, rightSquare (2j+1) j = (j+1).choose j = j+1 = 1 in ZMod 2, so the differential is
x ↦ (0, x); for odd j it is zero. Also 2j+1-1 = 2j is never odd, so rightSquare (2j+1) 1 = 0.
The normal form is then read off coordinatewise in each parity case.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_01770.main := by
  have hrs : ∀ j, Even j → OMA.S_arxiv_2111_01770.rightSquare (2 * j + 1) j = 1 := by
    intro j hj
    unfold OMA.S_arxiv_2111_01770.rightSquare
    have e : 2 * j + 1 - j = j + 1 := by omega
    have hcnd : j ≤ 2 * j + 1 ∧ Odd (2 * j + 1 - j) := ⟨by omega, by rw [e]; exact hj.add_one⟩
    rw [if_pos hcnd, e, Nat.choose_succ_self_right, ZMod.natCast_eq_one_iff_odd]
    exact hj.add_one
  refine ⟨fun j => ?_, fun j _ => ⟨fun c hc => ?_, fun z hz hd => ?_⟩⟩
  · unfold OMA.S_arxiv_2111_01770.rightSquare
    rw [if_neg]
    rintro ⟨-, k, hk⟩
    omega
  · refine ⟨fun _ => rfl, ?_⟩
    unfold OMA.S_arxiv_2111_01770.towerDifferential
    by_cases hj : Even j
    · rw [if_pos hj, hc hj, mul_zero]
      rfl
    · rw [if_neg hj]
      rfl
  · by_cases hj : Even j
    · have hT : ∀ x, OMA.S_arxiv_2111_01770.towerDifferential j x = (0, x) := by
        intro x
        unfold OMA.S_arxiv_2111_01770.towerDifferential
        rw [if_pos hj, hrs j hj, one_mul]
      rw [hT] at hd
      have h1 : z.1 = 0 := congrArg Prod.snd hd
      refine ⟨0, ⟨fun _ => rfl, z.2, ?_⟩, ?_⟩
      · rw [hT]
        exact Prod.ext (by simp [h1]) (by simp)
      · rintro c' ⟨hc', -⟩
        exact hc' hj
    · have hT : ∀ x, OMA.S_arxiv_2111_01770.towerDifferential j x = 0 := by
        intro x
        unfold OMA.S_arxiv_2111_01770.towerDifferential
        rw [if_neg hj]
        rfl
      have h2 : z.2 = 0 := hz hj
      refine ⟨z.1, ⟨fun h => absurd h hj, 0, ?_⟩, ?_⟩
      · rw [hT, add_zero]
        exact Prod.ext rfl h2
      · rintro c' ⟨-, x', hx'⟩
        rw [hT, add_zero] at hx'
        rw [hx']
