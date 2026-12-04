import OMAStatements.S_mo_176222
import Mathlib

theorem OMA.rowCount_eq_one_aux (n : ℕ) : OMA.S_mo_176222.rowCount n = 1 := by
  unfold OMA.S_mo_176222.rowCount
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨id, strictMono_id⟩, ?_⟩
  rintro ⟨f, hf⟩
  apply Subtype.ext
  funext i
  exact le_antisymm hf.apply_le hf.le_apply

theorem OMA.solution : type_of% @OMA.S_mo_176222.main := by
  have h1 : ∀ n, OMA.S_mo_176222.rowCount n = 1 := OMA.rowCount_eq_one_aux
  refine ⟨h1, ?_⟩
  intro q hq
  simp only [h1, Nat.cast_one, one_mul]
  rw [tsum_geometric_of_norm_lt_one hq, one_div]
