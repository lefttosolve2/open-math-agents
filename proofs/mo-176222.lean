import OMAStatements.S_mo_176222
import Mathlib

-- The only strictly monotone self-map of Fin n is the identity (x <= f x and f x <= x
-- by well-foundedness in both directions), so every count is 1 and the generating
-- function is the geometric series.

open OMA.S_mo_176222 in
theorem OMA.solution : type_of% @OMA.S_mo_176222.main := by
  have h1 : ∀ n, rowCount n = 1 := by
    intro n
    unfold rowCount
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨id, strictMono_id⟩, ?_⟩
    rintro ⟨f, hf⟩
    apply Subtype.ext
    funext x
    exact le_antisymm hf.apply_le hf.le_apply
  refine ⟨h1, fun q hq => ?_⟩
  simp only [h1, Nat.cast_one, one_mul]
  rw [tsum_geometric_of_norm_lt_one hq, one_div]
