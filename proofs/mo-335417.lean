import OMAStatements.S_mo_335417

namespace OMA.P_mo_335417
open OMA.S_mo_335417

theorem solution : ∀ (n : ℕ) (x y : Fin n → ℤ) (next : Fin n → Fin n),
    let D : ℤ := ∑ i, (x i * y (next i) - y i * x (next i))
    (∃ k : ℤ, (|(D)| : ℚ) / 2 = (k : ℚ) / 2) ∧
    (|(D)| : ℚ) / 2 ≠ 1 / 3 := by
  intro n x y next
  dsimp only
  refine ⟨⟨|∑ i, (x i * y (next i) - y i * x (next i))|, by push_cast; rfl⟩, ?_⟩
  intro h
  set D : ℤ := ∑ i, (x i * y (next i) - y i * x (next i))
  have hcast : (|D| : ℚ) / 2 = 1 / 3 := by simpa [D] using h
  have h2 : (3 : ℚ) * (|D| : ℚ) = 2 := by linarith
  have h3 : (3 : ℤ) * |D| = 2 := by exact_mod_cast h2
  omega

end OMA.P_mo_335417

theorem OMA.solution : type_of% @OMA.S_mo_335417.main := OMA.P_mo_335417.solution
