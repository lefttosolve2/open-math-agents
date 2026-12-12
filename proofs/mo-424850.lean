-- Upstream: statements/mo-424850.lean (declaration OMA.S_mo_424850.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_424850
import Mathlib

namespace OMA.S_mo_424850

theorem sb_symm (u v : Fin 6 → ℤ) : e6Pair u v = e6Pair v u := by
  unfold e6Pair; ring

theorem sb_pos (v : Fin 6 → ℤ) (hv : ∃ i : Fin 6, v i ≠ 0) : 0 < e6Pair v v := by
  obtain ⟨i, hi⟩ := hv
  have key : 6 * e6Pair v v = 3 * (2 * v 0 - v 2) ^ 2 + (3 * v 2 - 2 * v 3) ^ 2
      + 3 * (2 * v 5 - v 4) ^ 2 + (3 * v 4 - 2 * v 3) ^ 2 + 3 * (2 * v 1 - v 3) ^ 2
      + v 3 ^ 2 := by
    unfold e6Pair; ring
  by_contra h
  push_neg at h
  have a := sq_nonneg (2 * v 0 - v 2)
  have b := sq_nonneg (3 * v 2 - 2 * v 3)
  have c := sq_nonneg (2 * v 5 - v 4)
  have d := sq_nonneg (3 * v 4 - 2 * v 3)
  have e := sq_nonneg (2 * v 1 - v 3)
  have f := sq_nonneg (v 3)
  have za : (2 * v 0 - v 2) ^ 2 = 0 := by nlinarith
  have zb : (3 * v 2 - 2 * v 3) ^ 2 = 0 := by nlinarith
  have zc : (2 * v 5 - v 4) ^ 2 = 0 := by nlinarith
  have zd : (3 * v 4 - 2 * v 3) ^ 2 = 0 := by nlinarith
  have ze : (2 * v 1 - v 3) ^ 2 = 0 := by nlinarith
  have zf : v 3 ^ 2 = 0 := by nlinarith
  rw [pow_eq_zero_iff two_ne_zero] at za zb zc zd ze zf
  fin_cases i <;> simp at hi <;> omega

theorem sb_invol (k : Fin 6) (u : Fin 6 → ℤ) : e6Refl k (e6Refl k u) = u := by
  funext i
  fin_cases k <;> fin_cases i <;> simp [e6Refl, e6Pair, simpleRoot] <;> ring

theorem sb_refl (k : Fin 6) (u v : Fin 6 → ℤ) :
    e6Pair (e6Refl k u) (e6Refl k v) = e6Pair u v := by
  fin_cases k <;> simp [e6Refl, e6Pair, simpleRoot] <;> ring

theorem sb_word : ∀ (w : List (Fin 6)) (u v : Fin 6 → ℤ),
    e6Pair (applyWeylWord w u) (applyWeylWord w v) = e6Pair u v
  | [], _, _ => rfl
  | k :: ks, u, v => by
    simp only [applyWeylWord]
    rw [sb_word ks]
    exact sb_refl k u v

theorem sb_div3 : ∀ v : Fin 6 → ℤ, inIntSpan6 basisA2x3 v → 3 ∣ v 3 := by
  rintro v ⟨c, rfl⟩
  have h : ∀ j : Fin 6, basisA2x3 j 3 = if j = 5 then -3 else 0 := by decide
  exact ⟨-c 5, by simp [intComb6, h] <;> omega⟩

theorem sb_div2 : ∀ v : Fin 6 → ℤ, inIntSpan6 basisA5xA1Del2 v → 2 ∣ v 1 := by
  rintro v ⟨c, rfl⟩
  have h : ∀ j : Fin 6, basisA5xA1Del2 j 1 = if j = 5 then -2 else 0 := by decide
  exact ⟨-c 5, by simp [intComb6, h] <;> omega⟩

theorem sb_w3 : ∃ w : List (Fin 6),
    (∀ u v : Fin 6 → ℤ, e6Pair (applyWeylWord w u) (applyWeylWord w v) = e6Pair u v) ∧
    (∀ i : Fin 6, inIntSpan6 basisA5xA1Del3 (applyWeylWord w (basisA5xA1Del2 i))) ∧
    (∀ i : Fin 6, inIntSpan6 basisA5xA1Del2 (applyWeylWord w.reverse (basisA5xA1Del3 i))) := by
  refine ⟨[1, 3, 2, 4, 3, 1, 5, 4, 3, 2], sb_word _, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨![-1, -1, -1, -1, -1, 0], by funext j; fin_cases j <;> decide⟩
    · exact ⟨![0, 0, 0, 0, 1, 0], by funext j; fin_cases j <;> decide⟩
    · exact ⟨![0, 0, 0, 1, 0, 0], by funext j; fin_cases j <;> decide⟩
    · exact ⟨![0, 0, 1, 0, 0, 0], by funext j; fin_cases j <;> decide⟩
    · exact ⟨![0, 1, 0, 0, 0, 0], by funext j; fin_cases j <;> decide⟩
    · exact ⟨![0, 0, 0, 0, 0, -1], by funext j; fin_cases j <;> decide⟩
  · intro i
    fin_cases i
    · exact ⟨![-1, -1, -1, -1, -1, 0], by funext j; fin_cases j <;> decide⟩
    · exact ⟨![0, 0, 0, 0, 1, 0], by funext j; fin_cases j <;> decide⟩
    · exact ⟨![0, 0, 0, 1, 0, 0], by funext j; fin_cases j <;> decide⟩
    · exact ⟨![0, 0, 1, 0, 0, 0], by funext j; fin_cases j <;> decide⟩
    · exact ⟨![0, 1, 0, 0, 0, 0], by funext j; fin_cases j <;> decide⟩
    · exact ⟨![0, 0, 0, 0, 0, -1], by funext j; fin_cases j <;> decide⟩

theorem sb_main :
    ((∀ u v : Fin 6 → ℤ, e6Pair u v = e6Pair v u) ∧
     (∀ i j : Fin 6, e6Pair (simpleRoot i) (simpleRoot j) = e6Cartan i j) ∧
     (∀ v : Fin 6 → ℤ, (∃ i : Fin 6, v i ≠ 0) → 0 < e6Pair v v) ∧
     (∀ k : Fin 6, ∀ u v : Fin 6 → ℤ,
        e6Refl k (e6Refl k u) = u ∧ e6Pair (e6Refl k u) (e6Refl k v) = e6Pair u v) ∧
     (e6Pair e6HighestRoot e6HighestRoot = 2 ∧
      (∃ w : List (Fin 6), applyWeylWord w (simpleRoot 0) = e6HighestRoot) ∧
      (∀ k : Fin 6, e6Pair e6Alpha0 (simpleRoot k) = if k = 1 then -1 else 0))) ∧
    ((∀ i j : Fin 6, e6Pair (basisA2x3 i) (basisA2x3 j) = cartanA2x3 i j) ∧
     (∀ v : Fin 6 → ℤ, inIntSpan6 basisA2x3 v → 3 ∣ v 3) ∧
     ¬ inIntSpan6 basisA2x3 (simpleRoot 3) ∧
     (∀ i j : Fin 6, e6Pair (basisA5xA1Del2 i) (basisA5xA1Del2 j) = cartanA5xA1 i j) ∧
     (∀ v : Fin 6 → ℤ, inIntSpan6 basisA5xA1Del2 v → 2 ∣ v 1) ∧
     ¬ inIntSpan6 basisA5xA1Del2 (simpleRoot 1)) ∧
    ((∀ i j : Fin 6, e6Pair (basisA5xA1Del3 i) (basisA5xA1Del3 j) = cartanA5xA1 i j) ∧
     ∃ w : List (Fin 6),
       (∀ u v : Fin 6 → ℤ, e6Pair (applyWeylWord w u) (applyWeylWord w v) = e6Pair u v) ∧
       (∀ i : Fin 6, inIntSpan6 basisA5xA1Del3 (applyWeylWord w (basisA5xA1Del2 i))) ∧
       (∀ i : Fin 6, inIntSpan6 basisA5xA1Del2 (applyWeylWord w.reverse (basisA5xA1Del3 i)))) ∧
    ((∀ i j : Fin 5, e6Pair (basisD5 i) (basisD5 j) = cartanD5 i j) ∧
     (∀ i j : Fin 5, e6Pair (basisA5 i) (basisA5 j) = cartanA5 i j) ∧
     (∀ i j : Fin 5, e6Pair (basisA2xA2xA1 i) (basisA2xA2xA1 j) = cartanA2xA2xA1 i j)) :=
  ⟨⟨sb_symm, by decide, sb_pos, fun k u v => ⟨sb_invol k u, sb_refl k u v⟩,
      by decide, ⟨[2, 3, 1, 4, 3, 2, 5, 4, 3, 1], by funext j; fin_cases j <;> decide⟩,
      by decide⟩,
    ⟨by decide, sb_div3, fun hs => absurd (sb_div3 _ hs) (by decide), by decide, sb_div2,
      fun hs => absurd (sb_div2 _ hs) (by decide)⟩,
    ⟨by decide, sb_w3⟩, by decide, by decide, by decide⟩

end OMA.S_mo_424850

theorem OMA.solution : type_of% @OMA.S_mo_424850.main := OMA.S_mo_424850.sb_main
