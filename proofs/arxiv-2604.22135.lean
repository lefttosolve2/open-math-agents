import OMAStatements.S_arxiv_2604_22135
import Mathlib

open OMA.S_arxiv_2604_22135

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_22135.main := by
  intro m n π hav hadj i hi
  refine or_iff_not_imp_right.2 fun h2 => ?_
  have hlt : (i : ℕ) + 1 < n := by omega
  let k : Fin n := ⟨i + 1, hlt⟩
  have := (π k).isLt
  have hk : (π k : ℕ) < π i := by
    have := Fin.val_ne_of_ne (π.injective.ne (show k ≠ i by simp [Fin.ext_iff, k]))
    omega
  have hbig (j : Fin n) (hj : j ≤ i) : π k < π j := by
    rcases hj.lt_or_eq with hj | rfl
    · refine lt_of_not_ge fun h => hav ⟨j, i, k, hj, by simp [Fin.lt_def, k], lt_of_le_of_ne h
        (π.injective.ne fun e => by have := Fin.lt_def.1 hj; simp [Fin.ext_iff, k] at e; omega), Fin.lt_def.2 hk⟩
    · exact Fin.lt_def.2 hk
  have := Finset.card_le_card_of_injOn (s := .Iic i) (t := .Ioi (π k)) π (fun j hj => by simpa using hbig j (by simpa using hj)) π.injective.injOn
  rw [Fin.card_Iic, Fin.card_Ioi] at this
  have h3 : |((π k : ℕ) : ℤ) - ((π i : ℕ) : ℤ)| ≤ m := hadj i hlt
  have := (abs_le.mp h3).1
  omega
