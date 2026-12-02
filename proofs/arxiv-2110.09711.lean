import OMAStatements.S_arxiv_2110_09711
import Mathlib

/-!
Mapping `0` and `1` into the cube gives `t_j ≥ 0` and `a_j + t_j ≤ 1`. Then an interior coordinate
of `z0` stays interior under `g`, and a coordinate of `g z0` equal to `0` or `1` comes from the same
value of `z0`. Both parts follow coordinatewise.
-/

open OMA.S_arxiv_2110_09711

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_09711.main := by
  intro d a t z ha hmaps hfr
  have hz : z ∈ Set.Icc (0 : Fin d → ℝ) 1 := isClosed_Icc.frontier_subset hfr
  have h0 : (0 : Fin d → ℝ) ∈ Set.Icc (0 : Fin d → ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : Fin d → ℝ) ∈ Set.Icc (0 : Fin d → ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ht : ∀ j, 0 ≤ t j := by
    intro j
    have := (hmaps h0).1 j
    simpa [diagMap] using this
  have hat : ∀ j, a j + t j ≤ 1 := by
    intro j
    have := (hmaps h1).2 j
    simpa [diagMap] using this
  have hw : diagMap a t z ∈ Set.Icc (0 : Fin d → ℝ) 1 := hmaps hz
  have hz0 : ∀ j, 0 ≤ z j := fun j => hz.1 j
  have hz1 : ∀ j, z j ≤ 1 := fun j => hz.2 j
  have hw0 : ∀ j, 0 ≤ diagMap a t z j := fun j => hw.1 j
  have hw1 : ∀ j, diagMap a t z j ≤ 1 := fun j => hw.2 j
  have P1 : ∀ j, 0 < z j → z j < 1 → 0 < diagMap a t z j ∧ diagMap a t z j < 1 := by
    intro j h0 h1
    have haj := ha j
    have e1 : 0 < a j * z j := mul_pos haj.1 h0
    have e2 : a j * z j < a j := mul_lt_of_lt_one_right haj.1 h1
    simp only [diagMap]
    constructor <;> linarith [ht j, hat j]
  have P2 : ∀ j, (diagMap a t z j = 0 ∨ diagMap a t z j = 1) → diagMap a t z j = z j := by
    intro j hj
    have haj := ha j
    rcases eq_or_lt_of_le (hz0 j) with h | h
    · -- z j = 0
      have hwz : diagMap a t z j = t j := by simp [diagMap, ← h]
      rcases hj with hj | hj
      · rw [hj, ← h]
      · have := hat j; have := haj.1; linarith
    · rcases eq_or_lt_of_le (hz1 j) with h' | h'
      · have hwz : diagMap a t z j = a j + t j := by simp [diagMap, h']
        rcases hj with hj | hj
        · have := ht j; have := haj.1; linarith
        · rw [hj, h']
      · have := P1 j h h'
        rcases hj with hj | hj <;> linarith [this.1, this.2]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, ⟨hx, hfix⟩, rfl⟩
    refine ⟨hmaps hx, fun j hj => ?_⟩
    have hwz := P2 j hj
    have hzfix : z j = 0 ∨ z j = 1 := by rw [← hwz]; exact hj
    have hxj := hfix j hzfix
    simp only [diagMap] at hwz ⊢
    rw [hxj, hwz]
  · by_cases hsub : ∀ j, (0 < diagMap a t z j ∧ diagMap a t z j < 1) → (0 < z j ∧ z j < 1)
    · left
      have hiff : ∀ j, (diagMap a t z j = 0 ∨ diagMap a t z j = 1) ↔ (z j = 0 ∨ z j = 1) := by
        intro j
        constructor
        · intro hj; rw [← P2 j hj]; exact hj
        · intro hj
          by_contra hn
          push Not at hn
          have hint : 0 < diagMap a t z j ∧ diagMap a t z j < 1 :=
            ⟨lt_of_le_of_ne (hw0 j) (Ne.symm hn.1), lt_of_le_of_ne (hw1 j) hn.2⟩
          have := hsub j hint
          rcases hj with hj | hj <;> linarith [this.1, this.2]
      ext x
      simp only [containingFace, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hx, hf⟩
        refine ⟨hx, fun j hj => ?_⟩
        have hj' := (hiff j).2 hj
        rw [hf j hj', P2 j hj']
      · rintro ⟨hx, hf⟩
        refine ⟨hx, fun j hj => ?_⟩
        rw [hf j ((hiff j).1 hj), P2 j hj]
    · right
      push Not at hsub
      obtain ⟨j, hjw, hjz⟩ := hsub
      unfold faceDim
      have hss : (Finset.univ.filter (fun j => 0 < z j ∧ z j < 1)) ⊂
          (Finset.univ.filter (fun j => 0 < diagMap a t z j ∧ diagMap a t z j < 1)) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨j, by simp [hjw], ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro h
          exact absurd (hjz h.1) (not_le.2 h.2)
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact P1 i hi.1 hi.2
      exact Finset.card_lt_card hss
