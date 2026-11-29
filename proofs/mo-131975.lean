import OMAStatements.S_mo_131975
import Mathlib

open OMA.S_mo_131975

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_131975.main) := by
  classical
  intro h
  let c : ℝ := Real.sqrt 2 - 1
  let f : ℝ → ℝ := fun x => if x = c then 1 else 0
  have hc : Irrational c := by
    simpa [c] using irrational_sqrt_two.sub_natCast 1
  have hcn : ∀ i n : ℕ, (i : ℝ) / (n : ℝ) ≠ c := by
    intro i n he
    exact hc ⟨(i : ℚ) / (n : ℚ), by simpa using he⟩
  have hc01 : c ∈ Set.Icc (0 : ℝ) 1 := by
    have hlo : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hhi : Real.sqrt 2 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
    exact ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hzero (n k i : ℕ) :
      dividedDifference (fun j => f ((j : ℝ) / (n : ℝ)))
        (fun j => (j : ℝ) / (n : ℝ)) k i = 0 := by
    induction k generalizing i with
    | zero => simp [dividedDifference, f, hcn]
    | succ k ih => simp [dividedDifference, ih]
  obtain ⟨p, hdeg, hp⟩ := h 1 f fun m _ => hzero _ _ _
  obtain ⟨a, b, rfl⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hdeg
  have h0 : (0 : ℝ) ≠ c := by simpa using hcn 0 1
  have h1 : (1 : ℝ) ≠ c := by simpa using hcn 1 1
  have hb : b = 0 := by
    simpa [f, h0] using hp 0 (by simp)
  have ha : a = 0 := by
    simpa [f, h1, hb] using hp 1 (by simp)
  have hf := hp c hc01
  simp [f, ha, hb] at hf
