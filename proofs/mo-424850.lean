import OMAStatements.S_mo_424850
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/- Crux, with the statement definitions in scope:
   ∃ w : List (Fin 6),
     (∀ u v : Fin 6 → ℤ, e6Pair (applyWeylWord w u) (applyWeylWord w v) = e6Pair u v) ∧
     (∀ i : Fin 6, inIntSpan6 basisA5xA1Del3 (applyWeylWord w (basisA5xA1Del2 i))) ∧
     (∀ i : Fin 6, inIntSpan6 basisA5xA1Del2 (applyWeylWord w.reverse (basisA5xA1Del3 i)))
-/

open OMA.S_mo_424850

private theorem pair_symm (u v : Fin 6 → ℤ) : e6Pair u v = e6Pair v u := by
  unfold e6Pair
  ring

private theorem simple_root_pair (i j : Fin 6) :
    e6Pair (simpleRoot i) (simpleRoot j) = e6Cartan i j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem refl_pair_left (k : Fin 6) (u v : Fin 6 → ℤ) :
    e6Pair (e6Refl k u) v =
      e6Pair u v - e6Pair u (simpleRoot k) * e6Pair (simpleRoot k) v := by
  unfold e6Refl
  generalize e6Pair u (simpleRoot k) = a
  unfold e6Pair
  ring

private theorem reflections (k : Fin 6) (u v : Fin 6 → ℤ) :
    e6Refl k (e6Refl k u) = u ∧ e6Pair (e6Refl k u) (e6Refl k v) = e6Pair u v := by
  have hkk : e6Pair (simpleRoot k) (simpleRoot k) = 2 := by
    rw [simple_root_pair]
    fin_cases k <;> decide
  have hr (x : Fin 6 → ℤ) :
      e6Pair (e6Refl k x) (simpleRoot k) = -e6Pair x (simpleRoot k) := by
    rw [refl_pair_left, hkk]
    ring
  constructor
  · funext i
    change u i - e6Pair u (simpleRoot k) * simpleRoot k i -
      e6Pair (e6Refl k u) (simpleRoot k) * simpleRoot k i = u i
    rw [hr]
    ring
  · rw [refl_pair_left, pair_symm u (e6Refl k v),
      pair_symm (simpleRoot k) (e6Refl k v), refl_pair_left, hr,
      pair_symm v u, pair_symm (simpleRoot k) u]
    ring

private theorem word_isometry (w : List (Fin 6)) (u v : Fin 6 → ℤ) :
    e6Pair (applyWeylWord w u) (applyWeylWord w v) = e6Pair u v := by
  induction w generalizing u v with
  | nil => rfl
  | cons k w ih =>
    change e6Pair (applyWeylWord w (e6Refl k u)) (applyWeylWord w (e6Refl k v)) = _
    rw [ih, (reflections k u v).2]

private def highestWord : List (Fin 6) := [2, 3, 1, 4, 3, 2, 5, 4, 3, 1]

private def conjugacyCoeffs : Fin 6 → Fin 6 → ℤ
  | 0 => ![-1, -1, -1, -1, -1, 0]
  | 1 => ![0, 0, 0, 0, 1, 0]
  | 2 => ![0, 0, 0, 1, 0, 0]
  | 3 => ![0, 0, 1, 0, 0, 0]
  | 4 => ![0, 1, 0, 0, 0, 0]
  | 5 => ![0, 0, 0, 0, 0, -1]

private theorem conjugacy :
    ∃ w : List (Fin 6),
      (∀ u v : Fin 6 → ℤ, e6Pair (applyWeylWord w u) (applyWeylWord w v) = e6Pair u v) ∧
      (∀ i : Fin 6, inIntSpan6 basisA5xA1Del3 (applyWeylWord w (basisA5xA1Del2 i))) ∧
      (∀ i : Fin 6, inIntSpan6 basisA5xA1Del2 (applyWeylWord w.reverse (basisA5xA1Del3 i))) := by
  refine ⟨highestWord.reverse, word_isometry _, ?_, ?_⟩
  · intro i
    refine ⟨conjugacyCoeffs i, ?_⟩
    funext j
    fin_cases i <;> fin_cases j <;> decide
  · intro i
    refine ⟨conjugacyCoeffs i, ?_⟩
    funext j
    fin_cases i <;> fin_cases j <;> decide

private theorem positive_norm (v : Fin 6 → ℤ) (hv : ∃ i : Fin 6, v i ≠ 0) :
    0 < e6Pair v v := by
  let a := 2 * v 0 - v 2
  let b := 2 * v 1 - v 3
  let c := 3 * v 2 - 2 * v 3
  let d := v 3
  let e := 3 * v 4 - 2 * v 3
  let f := 2 * v 5 - v 4
  have hnorm :
      6 * e6Pair v v = 3 * a ^ 2 + 3 * b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + 3 * f ^ 2 := by
    dsimp [e6Pair, a, b, c, d, e, f]
    ring
  by_contra! hn
  have ha := sq_nonneg a
  have hb := sq_nonneg b
  have hc := sq_nonneg c
  have hd := sq_nonneg d
  have he := sq_nonneg e
  have hf := sq_nonneg f
  have zero_of_square_nonpos (x : ℤ) (hx : x ^ 2 ≤ 0) : x = 0 := by
    by_contra h
    exact (not_lt_of_ge hx) (sq_pos_of_ne_zero h)
  have az : a = 0 := zero_of_square_nonpos a (by linarith only [hn, hnorm, hb, hc, hd, he, hf])
  have bz : b = 0 := zero_of_square_nonpos b (by linarith only [hn, hnorm, ha, hc, hd, he, hf])
  have cz : c = 0 := zero_of_square_nonpos c (by linarith only [hn, hnorm, ha, hb, hd, he, hf])
  have dz : d = 0 := zero_of_square_nonpos d (by linarith only [hn, hnorm, ha, hb, hc, he, hf])
  have ez : e = 0 := zero_of_square_nonpos e (by linarith only [hn, hnorm, ha, hb, hc, hd, hf])
  have fz : f = 0 := zero_of_square_nonpos f (by linarith only [hn, hnorm, ha, hb, hc, hd, he])
  dsimp [a, b, c, d, e, f] at az bz cz dz ez fz
  have v0 : v 0 = 0 := by omega
  have v1 : v 1 = 0 := by omega
  have v2 : v 2 = 0 := by omega
  have v3 : v 3 = 0 := dz
  have v4 : v 4 = 0 := by omega
  have v5 : v 5 = 0 := by omega
  obtain ⟨i, hi⟩ := hv
  apply hi
  fin_cases i <;> assumption

private theorem a2_coordinate (v : Fin 6 → ℤ) (h : inIntSpan6 basisA2x3 v) :
    3 ∣ v 3 := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨-c 5, ?_⟩
  change c 0 * 0 + c 1 * 0 + c 2 * 0 + c 3 * 0 + c 4 * 0 + c 5 * (-3) = 3 * (-c 5)
  ring

private theorem a5_coordinate (v : Fin 6 → ℤ) (h : inIntSpan6 basisA5xA1Del2 v) :
    2 ∣ v 1 := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨-c 5, ?_⟩
  change c 0 * 0 + c 1 * 0 + c 2 * 0 + c 3 * 0 + c 4 * 0 + c 5 * (-2) = 2 * (-c 5)
  ring

theorem OMA.solution : type_of% @OMA.S_mo_424850.main := by
  refine ⟨⟨pair_symm, simple_root_pair, positive_norm, reflections, ?_, ?_, ?_⟩,
    ⟨?_, a2_coordinate, ?_, ?_, a5_coordinate, ?_⟩, ⟨?_, conjugacy⟩, ⟨?_, ?_, ?_⟩⟩
  · decide
  · refine ⟨highestWord, ?_⟩
    funext i
    fin_cases i <;> decide
  · intro k
    fin_cases k <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro h
    have hdiv : (3 : ℤ) ∣ 1 := a2_coordinate _ h
    exact (by decide : ¬ (3 : ℤ) ∣ 1) hdiv
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro h
    have hdiv : (2 : ℤ) ∣ 1 := a5_coordinate _ h
    exact (by decide : ¬ (2 : ℤ) ∣ 1) hdiv
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
