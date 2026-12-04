import OMAStatements.S_arxiv_1807_05121
import Mathlib

open OMA.S_arxiv_1807_05121

namespace OMA.P_arxiv_1807_05121

lemma choose_four (m j : ℕ) :
    ((Nat.choose (m + 4) (j + 2) : ℕ) : ℚ) * ((j : ℚ) + 2) * ((j : ℚ) + 1) =
      ((m : ℚ) + 4) * ((m : ℚ) + 3) * (Nat.choose (m + 2) j : ℚ) := by
  have h1 := Nat.add_one_mul_choose_eq (m + 3) (j + 1)
  have h2 := Nat.add_one_mul_choose_eq (m + 2) j
  have h1' : ((m : ℚ) + 4) * (Nat.choose (m + 3) (j + 1) : ℚ) =
      (Nat.choose (m + 4) (j + 2) : ℚ) * ((j : ℚ) + 2) := by
    exact_mod_cast h1
  have h2' : ((m : ℚ) + 3) * (Nat.choose (m + 2) j : ℚ) =
      (Nat.choose (m + 3) (j + 1) : ℚ) * ((j : ℚ) + 1) := by
    exact_mod_cast h2
  linear_combination (-((j : ℚ) + 1)) * h1' - ((m : ℚ) + 4) * h2'

lemma choose_two (m j : ℕ) (hj : j ≤ m) :
    (Nat.choose (m + 2) j : ℚ) * ((m : ℚ) + 2 - j) * ((m : ℚ) + 1 - j) =
      ((m : ℚ) + 2) * ((m : ℚ) + 1) * (Nat.choose m j : ℚ) := by
  have h1 := Nat.choose_mul_succ_eq (m + 1) j
  have h2 := Nat.choose_mul_succ_eq m j
  have e1 : ((m + 1 + 1 - j : ℕ) : ℚ) = (m : ℚ) + 2 - j := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e2 : ((m + 1 - j : ℕ) : ℚ) = (m : ℚ) + 1 - j := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h1' : (Nat.choose (m + 1) j : ℚ) * ((m : ℚ) + 2) =
      (Nat.choose (m + 2) j : ℚ) * ((m : ℚ) + 2 - j) := by
    rw [← e1]; exact_mod_cast h1
  have h2' : (Nat.choose m j : ℚ) * ((m : ℚ) + 1) =
      (Nat.choose (m + 1) j : ℚ) * ((m : ℚ) + 1 - j) := by
    rw [← e2]; exact_mod_cast h2
  linear_combination (-((m : ℚ) + 1 - j)) * h1' - ((m : ℚ) + 2) * h2'

end OMA.P_arxiv_1807_05121

open OMA.P_arxiv_1807_05121 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_05121.main := by
  intro k i hi hk
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
  have hjm : j ≤ m := by omega
  have e1 : m + 4 - 2 = m + 2 := by omega
  have e2 : m + 4 - 4 = m := by omega
  have e3 : j + 1 - 1 = j := by omega
  have e4 : j + 1 + 1 = j + 2 := by omega
  have c4 := choose_four m j
  have c2 := choose_two m j hjm
  have hjm' : (j : ℚ) ≤ m := by exact_mod_cast hjm
  have p1 : (m : ℚ) + 2 - j ≠ 0 := by linarith
  have p2 : (m : ℚ) + 1 - j ≠ 0 := by linarith
  have p3 : (j : ℚ) + 2 ≠ 0 := by positivity
  have p4 : (j : ℚ) + 1 ≠ 0 := by positivity
  have p5 : (m : ℚ) + 3 ≠ 0 := by positivity
  have p6 : (m : ℚ) + 4 ≠ 0 := by positivity
  unfold betaSchreyer rankN coeffA
  rw [e1, e2, e3, e4]
  push_cast
  rw [show (m : ℚ) + 4 - 2 - ((j : ℚ) + 1) = (m : ℚ) + 1 - j by ring,
    show (m : ℚ) + 4 - 1 = (m : ℚ) + 3 by ring,
    show (j : ℚ) + 1 + 1 = (j : ℚ) + 2 by ring,
    show (m : ℚ) + 4 - ((j : ℚ) + 1) - 1 = (m : ℚ) + 2 - j by ring,
    show (m : ℚ) + 4 - 2 = (m : ℚ) + 2 by ring,
    show (m : ℚ) + 4 - 3 = (m : ℚ) + 1 by ring]
  have hE : (Nat.choose (m + 4) (j + 2) : ℚ) = ((m : ℚ) + 4) * ((m : ℚ) + 3) *
      (Nat.choose (m + 2) j : ℚ) / (((j : ℚ) + 2) * ((j : ℚ) + 1)) := by
    rw [eq_div_iff (mul_ne_zero p3 p4)]; linear_combination c4
  have hD : (Nat.choose (m + 2) j : ℚ) = ((m : ℚ) + 2) * ((m : ℚ) + 1) *
      (Nat.choose m j : ℚ) / (((m : ℚ) + 2 - j) * ((m : ℚ) + 1 - j)) := by
    rw [eq_div_iff (mul_ne_zero p1 p2)]; linear_combination c2
  constructor
  · rw [hE]
    field_simp
  · rw [hD]
    field_simp
