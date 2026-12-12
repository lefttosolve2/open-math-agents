import OMAStatements.S_mo_424850
import Mathlib
open OMA.S_mo_424850

theorem OMA.S_mo_424850.refl_pair (k : Fin 6) (u v : Fin 6 → ℤ) :
    e6Pair (e6Refl k u) (e6Refl k v) = e6Pair u v := by
  fin_cases k <;> simp [e6Refl, e6Pair, simpleRoot] <;> ring

theorem OMA.S_mo_424850.word_pair : ∀ (w : List (Fin 6)) (u v : Fin 6 → ℤ),
    e6Pair (applyWeylWord w u) (applyWeylWord w v) = e6Pair u v
  | [], u, v => rfl
  | k :: ks, u, v => by
    simp only [applyWeylWord]
    rw [OMA.S_mo_424850.word_pair ks, OMA.S_mo_424850.refl_pair]

/-- Finite Cartan-matrix checks by decide, an LDL sum-of-squares for positive definiteness,
explicit Weyl words found by search, and linear algebra on the explicit bases. -/
theorem OMA.solution : type_of% @OMA.S_mo_424850.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro u v; simp only [e6Pair]; ring
  · decide
  · rintro v ⟨i, hi⟩
    have key : 60 * e6Pair v v = 30 * (2 * v 0 - v 2) ^ 2 + 30 * (2 * v 1 - v 3) ^ 2 +
        10 * (3 * v 2 - 2 * v 3) ^ 2 + 2 * (5 * v 3 - 6 * v 4) ^ 2 +
        3 * (4 * v 4 - 5 * v 5) ^ 2 + 45 * v 5 ^ 2 := by
      simp only [e6Pair]; ring
    by_contra hneg
    push Not at hneg
    have s0 := sq_nonneg (2 * v 0 - v 2)
    have s1 := sq_nonneg (2 * v 1 - v 3)
    have s2 := sq_nonneg (3 * v 2 - 2 * v 3)
    have s3 := sq_nonneg (5 * v 3 - 6 * v 4)
    have s4 := sq_nonneg (4 * v 4 - 5 * v 5)
    have s5 := sq_nonneg (v 5)
    have e5 : v 5 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
    have e4 : 4 * v 4 - 5 * v 5 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
    have e3 : 5 * v 3 - 6 * v 4 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
    have e2 : 3 * v 2 - 2 * v 3 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
    have e1 : 2 * v 1 - v 3 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
    have e0 : 2 * v 0 - v 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)
    fin_cases i <;> simp at hi <;> omega
  · intro k u v
    refine ⟨?_, OMA.S_mo_424850.refl_pair k u v⟩
    funext i
    fin_cases k <;> fin_cases i <;> simp [e6Refl, e6Pair, simpleRoot] <;> ring
  · decide
  · exact ⟨[2, 3, 1, 4, 3, 2, 5, 4, 3, 1], by decide⟩
  · decide
  · decide
  · rintro v ⟨c, rfl⟩
    simp [intComb6, basisA2x3, simpleRoot, e6Alpha0, e6HighestRoot]
  · rintro ⟨c, hc⟩
    have := congrFun hc 3
    simp [intComb6, basisA2x3, simpleRoot, e6Alpha0, e6HighestRoot] at this
    omega
  · decide
  · rintro v ⟨c, rfl⟩
    simp [intComb6, basisA5xA1Del2, simpleRoot, e6Alpha0, e6HighestRoot]
  · rintro ⟨c, hc⟩
    have := congrFun hc 1
    simp [intComb6, basisA5xA1Del2, simpleRoot, e6Alpha0, e6HighestRoot] at this
    omega
  · decide
  · refine ⟨[1, 3, 2, 4, 3, 1, 5, 4, 3, 2], OMA.S_mo_424850.word_pair _, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨![-1, -1, -1, -1, -1, 0], by decide⟩
      · exact ⟨![0, 0, 0, 0, 1, 0], by decide⟩
      · exact ⟨![0, 0, 0, 1, 0, 0], by decide⟩
      · exact ⟨![0, 0, 1, 0, 0, 0], by decide⟩
      · exact ⟨![0, 1, 0, 0, 0, 0], by decide⟩
      · exact ⟨![0, 0, 0, 0, 0, -1], by decide⟩
    · intro i
      fin_cases i
      · exact ⟨![-1, -1, -1, -1, -1, 0], by decide⟩
      · exact ⟨![0, 0, 0, 0, 1, 0], by decide⟩
      · exact ⟨![0, 0, 0, 1, 0, 0], by decide⟩
      · exact ⟨![0, 0, 1, 0, 0, 0], by decide⟩
      · exact ⟨![0, 1, 0, 0, 0, 0], by decide⟩
      · exact ⟨![0, 0, 0, 0, 0, -1], by decide⟩
  · decide
  · decide
  · decide
